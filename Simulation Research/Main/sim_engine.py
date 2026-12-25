#!/usr/bin/env python3
"""
Pure-Python Todd-Coxeter coset enumerator for finitely presented groups
with pluggable coset-definition policies (HLT, Felsch, Hybrid, RL-weighted).
"""
from __future__ import annotations

import math
import random
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple


@dataclass
class TCResult:
    group_name: str
    policy_name: str
    converged: bool
    index: Optional[int]
    live_cosets: int
    total_defined: int
    max_live: int
    coincidences: int
    steps: int
    elapsed_s: float
    relator_count: int
    subgroup_gen_count: int
    notes: str = ""

    def to_summary_str(self) -> str:
        return (
            f"group={self.group_name} policy={self.policy_name} "
            f"converged={self.converged} index={self.index} "
            f"live={self.live_cosets} total_def={self.total_defined} "
            f"max_live={self.max_live} coinc={self.coincidences} "
            f"steps={self.steps} time={self.elapsed_s:.4f}s "
            f"relators={self.relator_count} subgens={self.subgroup_gen_count}"
        )


@dataclass
class PolicyWeights:
    """Parameterized heuristic/RL policy for choosing the next (coset, gen) definition."""
    name: str = "hlt_default"
    # Probability of performing a relator scan vs defining a new coset (hybrid).
    felsch_mode: bool = False
    # Priority weight for smaller coset index (breadth-first / low-index bias).
    w_coset_id: float = -1.0
    # Priority weight for generators with fewer defined entries on the coset.
    w_undef_count: float = 0.0
    # Priority weight for generator index preference.
    w_gen_bias: Tuple[float, ...] = field(default_factory=lambda: (0.0, 0.0, 0.0, 0.0))
    # Softmax temperature / randomness for exploration (0 = greedy).
    epsilon: float = 0.0
    seed: int = 0


class ToddCoxeter:
    """
    Standard HLT/Felsch Todd-Coxeter enumerator on generators 0..k-1
    with inverses automatically paired as (2*i, 2*i+1).
    """

    def __init__(
        self,
        num_gens: int,
        relators: Sequence[Sequence[int]],
        subgroup_gens: Sequence[Sequence[int]] = (),
        max_cosets: int = 2000,
    ):
        self.num_gens = num_gens
        self.num_cols = 2 * num_gens
        self.relators = [list(r) for r in relators if r]
        self.subgroup_gens = [list(g) for g in subgroup_gens if g]
        self.max_cosets = max_cosets

        # Coset table: table[c][col] = next_coset or -1
        self.table: List[List[int]] = [[-1] * self.num_cols]
        # Union-find parent for coincidences
        self.parent: List[int] = [0]
        self.alive: List[bool] = [True]
        self.live_count = 1
        self.total_defined = 1
        self.max_live = 1
        self.coincidences = 0
        self.steps = 0
        self.coinc_queue: List[Tuple[int, int]] = []

    @staticmethod
    def inv_col(col: int) -> int:
        return col ^ 1

    def rep(self, c: int) -> int:
        r = c
        while self.parent[r] != r:
            r = self.parent[r]
        while self.parent[c] != r:
            nxt = self.parent[c]
            self.parent[c] = r
            c = nxt
        return r

    def define(self, c: int, col: int) -> Optional[int]:
        c = self.rep(c)
        if self.table[c][col] != -1:
            return self.rep(self.table[c][col])
        if self.total_defined >= self.max_cosets:
            return None
        new_c = len(self.table)
        self.table.append([-1] * self.num_cols)
        self.parent.append(new_c)
        self.alive.append(True)
        self.table[c][col] = new_c
        self.table[new_c][self.inv_col(col)] = c
        self.total_defined += 1
        self.live_count += 1
        if self.live_count > self.max_live:
            self.max_live = self.live_count
        return new_c

    def register_coincidence(self, a: int, b: int) -> None:
        a = self.rep(a)
        b = self.rep(b)
        if a != b:
            self.coinc_queue.append((a, b))

    def process_coincidences(self) -> None:
        while self.coinc_queue:
            a, b = self.coinc_queue.pop()
            a = self.rep(a)
            b = self.rep(b)
            if a == b:
                continue
            if a > b:
                a, b = b, a
            # Merge b into a
            self.parent[b] = a
            self.alive[b] = False
            self.live_count -= 1
            self.coincidences += 1
            for col in range(self.num_cols):
                v = self.table[b][col]
                if v == -1:
                    continue
                v = self.rep(v)
                ic = self.inv_col(col)
                if self.table[v][ic] == b:
                    self.table[v][ic] = -1
                existing = self.table[a][col]
                if existing == -1:
                    self.table[a][col] = v
                    if self.table[v][ic] == -1:
                        self.table[v][ic] = a
                    elif self.rep(self.table[v][ic]) != a:
                        self.register_coincidence(self.table[v][ic], a)
                else:
                    existing = self.rep(existing)
                    if existing != v:
                        self.register_coincidence(existing, v)
                    if self.table[v][ic] == -1:
                        self.table[v][ic] = a
                    elif self.rep(self.table[v][ic]) != a:
                        self.register_coincidence(self.table[v][ic], a)

    def scan_and_fill(self, start: int, word: Sequence[int], allow_define: bool) -> bool:
        """
        Scan word starting at coset `start` from both ends.
        If allow_define=True, defines missing entries from the left.
        Returns False if max_cosets is exceeded.
        """
        s = self.rep(start)
        if not self.alive[s]:
            return True
        f = s
        b = s
        n = len(word)
        i = 0
        j = n - 1
        while i <= j:
            col = word[i]
            nxt = self.table[f][col]
            if nxt != -1:
                f = self.rep(nxt)
                i += 1
                continue
            # Try scanning backward
            rcol = self.inv_col(word[j])
            prv = self.table[b][rcol]
            if prv != -1:
                b = self.rep(prv)
                j -= 1
                continue
            if i == j:
                # Deduction!
                self.table[f][col] = b
                ic = self.inv_col(col)
                if self.table[b][ic] == -1:
                    self.table[b][ic] = f
                elif self.rep(self.table[b][ic]) != f:
                    self.register_coincidence(self.table[b][ic], f)
                    self.process_coincidences()
                return True
            if not allow_define:
                return True
            new_c = self.define(f, col)
            if new_c is None:
                return False
            f = new_c
            i += 1
        if f != b:
            self.register_coincidence(f, b)
            self.process_coincidences()
        return True

    def pick_next_undefined(self, policy: PolicyWeights, rng: random.Random) -> Optional[Tuple[int, int]]:
        candidates: List[Tuple[float, int, int]] = []
        for c in range(len(self.table)):
            if not self.alive[c]:
                continue
            row = self.table[c]
            undef_count = sum(1 for x in row if x == -1)
            if undef_count == 0:
                continue
            for col in range(self.num_cols):
                if row[col] == -1:
                    gb = policy.w_gen_bias[col] if col < len(policy.w_gen_bias) else 0.0
                    score = policy.w_coset_id * c + policy.w_undef_count * undef_count + gb
                    candidates.append((score, c, col))
        if not candidates:
            return None
        if policy.epsilon > 0.0 and rng.random() < policy.epsilon:
            _, c, col = rng.choice(candidates)
            return c, col
        candidates.sort(key=lambda t: (-t[0], t[1], t[2]))
        _, c, col = candidates[0]
        return c, col

    def run(self, group_name: str, policy: PolicyWeights, max_steps: int = 50000) -> TCResult:
        t0 = time.monotonic()
        rng = random.Random(policy.seed)

        # Apply subgroup generators at coset 0
        for g in self.subgroup_gens:
            if not self.scan_and_fill(0, g, allow_define=True):
                return TCResult(
                    group_name, policy.name, False, None,
                    self.live_count, self.total_defined, self.max_live,
                    self.coincidences, self.steps, time.monotonic() - t0,
                    len(self.relators), len(self.subgroup_gens),
                    notes="Exceeded max_cosets during subgroup generator scan",
                )

        if policy.felsch_mode:
            while self.steps < max_steps:
                self.steps += 1
                # Scan all live cosets with all relators (deductions only)
                for c in range(len(self.table)):
                    if not self.alive[c]:
                        continue
                    for r in self.relators:
                        self.scan_and_fill(c, r, allow_define=False)
                nxt = self.pick_next_undefined(policy, rng)
                if nxt is None:
                    return TCResult(
                        group_name, policy.name, True, self.live_count,
                        self.live_count, self.total_defined, self.max_live,
                        self.coincidences, self.steps, time.monotonic() - t0,
                        len(self.relators), len(self.subgroup_gens),
                    )
                if self.define(nxt[0], nxt[1]) is None:
                    return TCResult(
                        group_name, policy.name, False, None,
                        self.live_count, self.total_defined, self.max_live,
                        self.coincidences, self.steps, time.monotonic() - t0,
                        len(self.relators), len(self.subgroup_gens),
                        notes="Exceeded max_cosets during Felsch definition",
                    )
        else:
            # HLT-style: scan relators with fill on live cosets
            while self.steps < max_steps:
                self.steps += 1
                any_undef = False
                for c in range(len(self.table)):
                    if not self.alive[c]:
                        continue
                    for r in self.relators:
                        if not self.scan_and_fill(c, r, allow_define=True):
                            return TCResult(
                                group_name, policy.name, False, None,
                                self.live_count, self.total_defined, self.max_live,
                                self.coincidences, self.steps, time.monotonic() - t0,
                                len(self.relators), len(self.subgroup_gens),
                                notes="Exceeded max_cosets during HLT scan",
                            )
                nxt = self.pick_next_undefined(policy, rng)
                if nxt is None:
                    return TCResult(
                        group_name, policy.name, True, self.live_count,
                        self.live_count, self.total_defined, self.max_live,
                        self.coincidences, self.steps, time.monotonic() - t0,
                        len(self.relators), len(self.subgroup_gens),
                    )
                any_undef = True
                if any_undef and self.define(nxt[0], nxt[1]) is None:
                    return TCResult(
                        group_name, policy.name, False, None,
                        self.live_count, self.total_defined, self.max_live,
                        self.coincidences, self.steps, time.monotonic() - t0,
                        len(self.relators), len(self.subgroup_gens),
                        notes="Exceeded max_cosets during HLT gap fill",
                    )

        return TCResult(
            group_name, policy.name, False, None,
            self.live_count, self.total_defined, self.max_live,
            self.coincidences, self.steps, time.monotonic() - t0,
            len(self.relators), len(self.subgroup_gens),
            notes=f"Reached max_steps={max_steps}",
        )

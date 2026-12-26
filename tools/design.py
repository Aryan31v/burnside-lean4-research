#!/usr/bin/env python3
"""
Group presentations for Burnside B(2,5) quotients & RL-style policy search.
Generators: a -> 0, a^-1 -> 1, b -> 2, b^-1 -> 3.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from typing import List, Sequence, Tuple

A, AI, B, BI = 0, 1, 2, 3


def word_pow(w: Sequence[int], e: int) -> List[int]:
    return list(w) * e


def word_inv(w: Sequence[int]) -> List[int]:
    return [x ^ 1 for x in reversed(w)]


def comm(x: Sequence[int], y: Sequence[int]) -> List[int]:
    return list(x) + list(y) + word_inv(x) + word_inv(y)


def free_reduced_words(max_len: int) -> List[List[int]]:
    """Generate distinct non-empty freely reduced words over {a, a^-1, b, b^-1} up to max_len."""
    out: List[List[int]] = []
    alphabet = [A, AI, B, BI]
    for length in range(1, max_len + 1):
        for tup in product(alphabet, repeat=length):
            ok = True
            for i in range(length - 1):
                if tup[i] == (tup[i + 1] ^ 1):
                    ok = False
                    break
            if ok:
                out.append(list(tup))
    return out


def presentation_c5() -> Tuple[str, int, List[List[int]], List[List[int]]]:
    """Cyclic group C_5 = <a | a^5 = 1>."""
    return "C5", 1, [word_pow([A], 5)], []


def presentation_c5xc5() -> Tuple[str, int, List[List[int]], List[List[int]]]:
    """Elementary abelian group C_5 x C_5 (order 25) = <a, b | a^5, b^5, [a,b]>."""
    return "C5xC5", 2, [word_pow([A], 5), word_pow([B], 5), comm([A], [B])], []


def presentation_heisenberg_f5() -> Tuple[str, int, List[List[int]], List[List[int]]]:
    """Heisenberg group over F_5 (order 125 = 5^3, exponent 5)."""
    c = comm([A], [B])
    return (
        "Heisenberg_F5",
        2,
        [
            word_pow([A], 5),
            word_pow([B], 5),
            comm(c, [A]),
            comm(c, [B]),
        ],
        [],
    )


def presentation_b25_truncated(max_word_len: int = 2, extra_relators: Sequence[Sequence[int]] = ()) -> Tuple[str, int, List[List[int]], List[List[int]]]:
    """
    Approximation of B(2,5) obtained by imposing w^5 = 1 for all freely reduced
    words up to `max_word_len` (plus optional extra relators).
    """
    rels = [word_pow(w, 5) for w in free_reduced_words(max_word_len)]
    rels.extend(list(r) for r in extra_relators)
    return f"B25_trunc_L{max_word_len}", 2, rels, []


def presentation_b25_class3_quotient() -> Tuple[str, int, List[List[int]], List[List[int]]]:
    """
    Largest 2-generator nilpotent class-3 group of exponent 5 (order 5^5 = 3125).
    Relators: a^5, b^5, (ab)^5, (ab^-1)^5, and all weight-4 commutators = 1.
    """
    c = comm([A], [B])
    c_a = comm(c, [A])
    c_b = comm(c, [B])
    rels = [
        word_pow([A], 5),
        word_pow([B], 5),
        word_pow([A, B], 5),
        word_pow([A, BI], 5),
        comm(c_a, [A]),
        comm(c_a, [B]),
        comm(c_b, [A]),
        comm(c_b, [B]),
    ]
    return "B25_nilp_class3", 2, rels, []

#!/usr/bin/env python3
"""CLI runner for a single Todd-Coxeter simulation experiment."""
from __future__ import annotations

import argparse
import sys

from design import (
    presentation_b25_class3_quotient,
    presentation_b25_truncated,
    presentation_c5,
    presentation_c5xc5,
    presentation_heisenberg_f5,
)
from sim_engine import PolicyWeights, ToddCoxeter


def get_presentation(name: str):
    if name == "C5":
        return presentation_c5()
    if name == "C5xC5":
        return presentation_c5xc5()
    if name == "Heisenberg_F5":
        return presentation_heisenberg_f5()
    if name == "B25_trunc_L1":
        return presentation_b25_truncated(1)
    if name == "B25_trunc_L2":
        return presentation_b25_truncated(2)
    if name == "B25_nilp_class3":
        return presentation_b25_class3_quotient()
    raise ValueError(f"Unknown presentation: {name}")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--group", required=True)
    parser.add_argument("--mode", choices=["hlt", "felsch"], default="hlt")
    parser.add_argument("--max-cosets", type=int, default=2000)
    parser.add_argument("--max-steps", type=int, default=10000)
    parser.add_argument("--w-coset", type=float, default=-1.0)
    parser.add_argument("--w-undef", type=float, default=0.0)
    parser.add_argument("--epsilon", type=float, default=0.0)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--expected-index", type=int, default=0)
    args = parser.parse_args()

    gname, ngens, rels, subgens = get_presentation(args.group)
    policy = PolicyWeights(
        name=f"{args.mode}_wc{args.w_coset}_wu{args.w_undef}_eps{args.epsilon}_s{args.seed}",
        felsch_mode=(args.mode == "felsch"),
        w_coset_id=args.w_coset,
        w_undef_count=args.w_undef,
        epsilon=args.epsilon,
        seed=args.seed,
    )
    tc = ToddCoxeter(ngens, rels, subgens, max_cosets=args.max_cosets)
    res = tc.run(gname, policy, max_steps=args.max_steps)
    print(res.to_summary_str())
    if res.notes:
        print(f"notes={res.notes}")
    if args.expected_index > 0:
        if not res.converged or res.index != args.expected_index:
            print(f"MISMATCH: expected index={args.expected_index}, got converged={res.converged} index={res.index}", file=sys.stderr)
            return 1
        print(f"VERIFIED: index == {args.expected_index}")
    return 0 if res.converged else 1


if __name__ == "__main__":
    raise SystemExit(main())

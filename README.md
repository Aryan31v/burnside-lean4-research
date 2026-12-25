# Burnside Lean 4 Research (`B(m, 4)` & Computational Tools)

> I have tried to solve the Burnside problem (specifically bounds on `B(m, 4)` and `B(2, 5)`) and with the help of my AI, I have reached here. I'm open to other contributions.

Pure **Lean 4.37.0** formalization of Burnside exponent-4 group theory (no Mathlib, zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms), alongside fast **Rust** Todd-Coxeter coset enumeration (`tc_rust`) and Knuth-Bendix rewriting (`kb_rust`) tools and sequential test logs (`test1.txt`–`test634.txt`).

## Headline Lean 4 Results (`Lean research/Main/BurnsideFiniteness/`)

28 pure kernel-verified Lean 4.37.0 modules audited with `#print axioms` (only standard axioms `propext`, `Classical.choice`, `Quot.sound`):

- **`Exp4R24.lean`**:
  - `R_2_4_order_le_4096`: For every 2-generator exponent-4 group `G` and every `k : Nat`, the quotient `G / lcs G k` is covered by a list of length `4096` (`2^12`).
  - `B_2_4_finite_of_nilpotent`: Any nilpotent 2-generator exponent-4 group of any class has order `<= 4096`.
  - `exp4_2gen_lcs_stabilizes`: `∀ k ≥ 5, γ_{k+1} = γ_6`.
- **`Exp2.lean`**: Complete proof that exponent-2 groups are abelian and `B(m, 2)` has size `<= 2^m`.
- **`SanovQuotient.lean`, `SanovD8.lean`, `SanovIndex2.lean`, `SanovIndex3.lean`**: Quotient `G / G^2` bound `<= 2^m`, `D_8` involution bound `<= 8`, and unconditional `SanovExtPrinciple` bounds for index `<= 2` and `<= 3`.
- **`SanovLCS.lean`, `SanovLCSGen.lean`**: Hall–Witt identity, Three-Subgroup Lemma, lower central series factors, and `sanov_exp4_fgen_nilpotent_finite`.
- **`Exp4Engel.lean`, `Exp4Class3.lean`, `Exp4Class4.lean`, `Exp4Class5Rels.lean`, `Exp4Class5HW.lean`, `Exp4Class5R2R3.lean`, `Exp4Class6.lean`**: Complete weight-5 relations `R1..R4` and weight-6 collapse `γ_6 = γ_7`.

## Computational Tools (`Simulation Research/Main/`)

- **`tc_rust/`**: Release-mode Rust Todd-Coxeter coset enumerator (with `--export-lean` certificate generation; verified `C5`, `C5xC5`, `Heisenberg_F5`, `B25_nilp_class3_collapse_c`, and chunked `B25_nilp_class3` of order `5^5 = 3125` in Lean 4).
- **`kb_rust/`**: Release-mode Rust Knuth-Bendix string rewriting engine (verified `C5`, `C5xC5`, `B25_trunc_L1`, and `B27_trunc_L1` certificates in Lean 4).

## Repository Layout

- `00 - Untouched/` — Problem framing notes.
- `Lean research/Main/BurnsideFiniteness/` — 28 pure Lean 4.37.0 modules + `ROADMAP.md` + axiom audits.
- `Lean research/Logs/` — Sequential read-only test logs (`test1.txt`–`test634.txt`).
- `Lean research/reflections.md` — Per-run analysis and iteration notes.
- `Simulation Research/Main/` — Rust engines (`tc_rust`, `kb_rust`) and Python runners.

## Honest Scope Note

This repository proves the Restricted Burnside bound `R_2_4_order_le_4096` and `B_2_4_finite_of_nilpotent` unconditionally in Lean 4.37.0 with zero shortcuts. It does **not** yet prove unconditional `B(2,4)` finiteness (dropping the nilpotency hypothesis by proving `γ_6 = {1}` directly in `G`), full Sanov `B(m,4)` for arbitrary `m`, or any new result on `B(2,5)`.

## Contributing

Contributions are welcome! See [CONTRIBUTING.md](CONTRIBUTING.md) for guidelines on submitting Lean 4 proofs or computational tool improvements.

## License

This project is licensed under the [MIT License](LICENSE).

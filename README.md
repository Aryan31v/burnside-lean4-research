# Burnside Lean 4 Research (`B(2,4)` Unconditional Finiteness & Computational Tools)

Pure **Lean 4.37.0** formalization of Burnside exponent-4 group theory (no Mathlib, zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms), alongside fast **Rust** Todd-Coxeter coset enumeration (`tc_rust`) and Knuth-Bendix rewriting (`kb_rust`) tools and immutable sequential test logs (`test1.txt`–`test651.txt`).

**New to Lean?** Read the human-readable mathematical write-up in [PROOF_OVERVIEW.md](PROOF_OVERVIEW.md).

## Headline Result: Unconditional `B_2_4_finite` (`Exp4B24.lean`)

**Burnside's Theorem (1902) for `B(2,4)` is 100% unconditionally kernel-verified in pure Lean 4.37.0:**

```lean
theorem B_2_4_finite :
  ∀ {G : Type u} [Exp4Group G] (a b : G),
    ∃ (xs : List G), xs.length = 4096 ∧ ∀ g : G, InGen2 a b g → g ∈ xs
```

- Audited in `Lean research/Main/BurnsideFiniteness/AxiomAudit25.lean` (`test651.txt`, EXIT=0):
  - `B_2_4_finite`, `b24List_length`, `one_mem_b24List`, and `b24List_closed` depend **only on `[propext]`** (no `sorryAx`, no `native_decide`, no `Classical.choice`, no `Quot.sound`, no custom axioms).
  - `tc_gen2_covered_of_closed` depends on **no axioms at all**.
- Built via a backward-sliced proof-carrying Todd-Coxeter DAG (`Exp4TCCore.lean` + `B24Cert/`).

## Complete Module Summary (`Lean research/Main/BurnsideFiniteness/`)

31 core modules + 42 certificate modules = **73 pure kernel-verified Lean 4.37.0 modules**:

- **`Exp4B24.lean`, `Exp4TCCore.lean`, `B24Cert/`**: Unconditional `B_2_4_finite` (`|B(2,4)| ≤ 4096`, `[propext]` only).
- **`Exp4B24Exact.lean`**: Exact non-modular identities directly in `G` (`[propext]` only), including `exp4_cca_comm_a_iff`.
- **`Exp4R24.lean`**: Pure algebraic proof of `R_2_4_order_le_4096` (`∀ k : Nat`, `G / lcs G k` covered by length `4096`) and `B_2_4_finite_of_nilpotent`.
- **`Exp2.lean`**: Complete proof that exponent-2 groups are abelian and `B(m, 2)` has size `<= 2^m`.
- **`SanovQuotient.lean`, `SanovD8.lean`, `SanovIndex2.lean`, `SanovIndex3.lean`**: Quotient `G / G^2` bound `<= 2^m`, `D_8` involution bound `<= 8`, and unconditional `SanovExtPrinciple` bounds for index `<= 2` and `<= 3`.
- **`SanovLCS.lean`, `SanovLCSGen.lean`**: Hall–Witt identity, Three-Subgroup Lemma, lower central series factors, and `sanov_exp4_fgen_nilpotent_finite`.
- **`Exp4Engel.lean`, `Exp4Class3.lean`, `Exp4Class4.lean`, `Exp4Class5Rels.lean`, `Exp4Class5HW.lean`, `Exp4Class5R2R3.lean`, `Exp4Class6.lean`**: Complete weight-5 relations `R1..R4` and weight-6 collapse `γ_6 = γ_7`.

## Computational Tools (`Simulation Research/Main/`)

- **`tc_rust/`**: Release-mode Rust Todd-Coxeter coset enumerator (with `--export-lean` certificate generation; verified `C5`, `C5xC5`, `Heisenberg_F5`, `B25_nilp_class3_collapse_c`, and chunked `B25_nilp_class3` of order `5^5 = 3125` in Lean 4).
- **`kb_rust/`**: Release-mode Rust Knuth-Bendix string rewriting engine (verified `C5`, `C5xC5`, `B25_trunc_L1`, and `B27_trunc_L1` certificates in Lean 4).

## Repository Layout

- `00 - Untouched/` — Problem framing notes.
- `Lean research/Main/BurnsideFiniteness/` — 31 core + 42 certificate pure Lean 4.37.0 modules + `ROADMAP.md` + axiom audits.
- `Lean research/Logs/` — Sequential read-only test logs (`test1.txt`–`test651.txt`).
- `Lean research/reflections.md` — Per-run analysis and iteration notes.
- `Simulation Research/Main/` — Rust engines (`tc_rust`, `kb_rust`) and Python runners.

## Honest Scope Note

This repository proves **unconditional finiteness of `B(2,4)` (`|B(2,4)| ≤ 4096`, `[propext]` only)** and the pure algebraic Restricted Burnside bound **`R_2_4_order_le_4096`** in Lean 4.37.0 with zero shortcuts. It does **not** yet prove Sanov's theorem `B(m,4)` for arbitrary `m >= 3` or any new result on `B(2,5)`.

## Contributing

Contributions are welcome! See [CONTRIBUTING.md](CONTRIBUTING.md) for guidelines on submitting Lean 4 proofs or computational tool improvements.

## License

This project is licensed under the [MIT License](LICENSE).

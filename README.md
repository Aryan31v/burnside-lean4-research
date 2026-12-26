# Burnside Pure-Axiom Lean 4 Research (`B(m,2)`, `B(2,4)`, `B(m,3)` & Tools)

Pure **Lean 4.37.0** formalization of classical Burnside finiteness theorems (no Mathlib, zero `sorry`, zero `sorryAx`, zero `native_decide`, zero compiler-trust axioms, zero custom axioms), alongside fast **Rust** Todd-Coxeter coset enumeration (`tc_rust`) and Knuth-Bendix rewriting (`kb_rust`) tools and sequential test logs (`test1.txt`–`test683.txt`).

**New to Lean?** Read the human-readable mathematical write-up in [PROOF_OVERVIEW.md](PROOF_OVERVIEW.md).

## Finished Pure-Axiom Results

| Result | Plain-language statement | Key modules | Verified axioms |
| --- | --- | --- | --- |
| **`B(m,2)`** | Exponent-2 groups are abelian; any `m`-generated one has at most `2^m` elements. | `Main/BurnsideFiniteness/Exp2.lean` | `exp2_mul_comm`: none; `exp2_B_m_2_list_card`: `[propext]` |
| **`B(2,4)`** (Burnside 1902) | Any 2-generated group where `x^4 = 1` has at most `4096` elements (proof-carrying Todd-Coxeter DAG, zero compiler trust). | `Main/BurnsideFiniteness/Exp4B24.lean`, `Exp4TCCore.lean`, `B24Cert/` | `tc_gen2_covered_of_closed`: none; `B_2_4_finite`: **`[propext]` only** |
| **`R(2,4)`** (algebraic bound) | Lower central series stabilizes at `γ_6 = γ_7`, and every quotient `G / γ_k` is covered by length `4096`. | `Main/BurnsideFiniteness/Exp4R24.lean` | `[propext, Classical.choice, Quot.sound]` |
| **`B(m,3)`** (Levi–van der Waerden 1933) | Full class-3 theorem (`γ_4(G) = 1`), `B(2,3) ≤ 27`, and exact cover length `3^(m + C(m,2) + C(m,3))` for any `m`-generated exponent-3 group. | `Main/BurnsideExp6/Exp3.lean`, `Exp3Class3.lean`, `Exp3Bm3.lean` | Class-3 core: **`[propext]` only**; `B_2_3_finite`, `B_m_3_finite_bound`: `[propext, Classical.choice, Quot.sound]` |

### Note on `feixukeji/burnside-r-4-order`

This repository is not the only Lean 4 formalization of `B(2,4)`. [`feixukeji/burnside-r-4-order`](https://github.com/feixukeji/burnside-r-4-order) proves exact `B(r,4)` orders using compiler-trust axioms. What distinguishes this package is **pure-kernel verification**: zero `native_decide`, zero compiler-trust axioms, and zero Mathlib dependency.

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
- `Lean research/Main/BurnsideFiniteness/` — 31 core + 42 certificate pure Lean 4.37.0 modules (`B(m,2)`, `B(2,4)`, `R(2,4)`) + `ROADMAP.md` + axiom audits.
- `Lean research/Main/BurnsideExp6/` — Finished `B(m,3)` modules (`Exp3.lean`, `Exp3Class3.lean`, `Exp3Bm3.lean`) plus paused/archived `B(m,6)` groundwork (`PAUSED_ARCHIVE.md`).
- `Lean research/Logs/` — Sequential read-only test logs (`test1.txt`–`test683.txt`).
- `Lean research/reflections.md` — Per-run analysis and iteration notes.
- `Simulation Research/Main/` — Rust engines (`tc_rust`, `kb_rust`) and Python runners.

## Honest Scope Note

This repository proves **unconditional finiteness of `B(m,2)` (`≤ 2^m`), `B(2,4)` (`|B(2,4)| ≤ 4096`, `[propext]` only), and `B(m,3)` (`≤ 3^(m + C(m,2) + C(m,3))`)**, plus the pure algebraic Restricted Burnside bound **`R_2_4_order_le_4096`**, all in Lean 4.37.0 with zero shortcuts. It does **not** prove `B(m,6)` (paused partial groundwork only; see [`Lean research/Main/BurnsideExp6/PAUSED_ARCHIVE.md`](Lean%20research/Main/BurnsideExp6/PAUSED_ARCHIVE.md)), Sanov's theorem `B(m,4)` for arbitrary `m >= 3`, the lower bound `|B(2,4)| ≥ 4096`, or any new result on `B(2,5)`.

## Contributing

Contributions are welcome! See [CONTRIBUTING.md](CONTRIBUTING.md) for guidelines on submitting Lean 4 proofs or computational tool improvements.

## License

This project is licensed under the [MIT License](LICENSE).

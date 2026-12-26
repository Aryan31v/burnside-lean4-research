# Burnside Pure-Axiom Lean 4 Research Package

A self-contained, zero-Mathlib **Lean 4.37.0** formalization of three classical Burnside finiteness theorems using **only Lean's standard kernel axioms** (zero `sorry`, zero `sorryAx`, zero `native_decide`, zero compiler-trust axioms, and zero custom axioms).

This repository has two clearly separated parts:

1. **Finished pure-axiom release (`B(m,2)`, `B(2,4) / R(2,4)`, `B(m,3)`)** — verified below.
2. **Paused partial groundwork (`BurnsideExp6`, Phases 24–29)** — kept intact and archived honestly in [`Main/BurnsideExp6/PAUSED_ARCHIVE.md`](Main/BurnsideExp6/PAUSED_ARCHIVE.md). It does **not** prove finiteness of `B(m,6)`.

---

## Finished Results (Pure-Axiom Release)

| Result | Plain-language statement | Key files | Verified axioms |
| --- | --- | --- | --- |
| **B(m,2)** | Every group where `x^2 = 1` is commutative, and any `m`-generated one has at most `2^m` elements. | `Main/BurnsideFiniteness/CoreGroup.lean`, `Exp2.lean` | `exp2_mul_comm`: none; `exp2_B_m_2_list_card`: `[propext]`; `exp2_B_m_2_finite_bound`: `[propext, Classical.choice, Quot.sound]` |
| **B(2,4)** (unconditional, Burnside 1902) | Any 2-generated group where `x^4 = 1` has at most `4096` elements (explicit proof-carrying Todd–Coxeter certificate over 35 canonical relators, `58,746` kernel-replayed steps). | `Main/BurnsideFiniteness/Exp4TCCore.lean`, `Exp4B24.lean`, `B24Cert/` | `tc_gen2_covered_of_closed`: none; `B_2_4_finite`, `b24List_length`, `one_mem_b24List`, `b24List_closed`: **`[propext]` only** |
| **R(2,4)** (algebraic bound) | For any 2-generated exponent-4 group, the lower central series stabilizes at `γ_6 = γ_7 = …`, and every quotient `G / γ_k` is covered by a list of length `4096`. Any nilpotent 2-generated exponent-4 group has order at most `4096`. | `Main/BurnsideFiniteness/Exp4R24.lean` (plus `Exp4Engel.lean`, `Exp4Class3..6.lean`, `SanovLCS*.lean`) | `[propext, Classical.choice, Quot.sound]` |
| **B(m,3)** (Levi–van der Waerden 1933) | Full class-3 theorem (`γ_4(G) = 1`, triple commutator skew-symmetry, cyclic identity, centrality, multilinearity), `B(2,3) ≤ 27`, and exact cover length `3^(m + C(m,2) + C(m,3))` for any `m`-generated exponent-3 group. | `Main/BurnsideExp6/Exp3.lean`, `Exp3Class3.lean`, `Exp3Bm3.lean` | Class-3 core (`exp3_Q4_eq_one`, `exp3_triple_central`, `exp3_comm_comm_comm_eq_one`, etc.): **`[propext]` only**; `B_2_3_finite`, `B_m_3_finite_bound`: `[propext, Classical.choice, Quot.sound]` |

### Honest comparison to `feixukeji/burnside-r-4-order`

This repository is **not** the only Lean 4 formalization of `B(2,4)`. A GitHub check found [`feixukeji/burnside-r-4-order`](https://github.com/feixukeji/burnside-r-4-order), which proves exact `B(r,4)` orders using compiler-trust axioms.

What distinguishes this package:
- **Zero compiler trust:** Every proof step (including all `58,746` steps of the `B(2,4)` Todd–Coxeter certificate) is replayed directly inside Lean 4's kernel without `native_decide` or compiler-trust axioms.
- **Zero external dependencies:** Pure Lean `4.37.0` with no Mathlib.
- **Scope limit:** `B_2_4_finite` proves the **upper bound** `|B(2,4)| ≤ 4096` (it does not formalize the matching lower bound `|B(2,4)| ≥ 4096` or general `B(m,4)` for `m ≥ 3`).

---

## Reproducing the Verification Checks

All checks run under **Lean 4.37.0** (matching `lean-toolchain`) using the prebuilt `.olean` directories in `Main/BurnsideFiniteness/.build`, `Main/BurnsideFiniteness/.build_b24`, and `Main/BurnsideExp6/.build`:

```bash
# B(m,2) and CoreGroup
LEAN_PATH="Main/BurnsideFiniteness/.build:Main/BurnsideFiniteness/.build_b24" \
  lean Main/BurnsideFiniteness/AxiomAudit.lean

# R(2,4) <= 4096
LEAN_PATH="Main/BurnsideFiniteness/.build:Main/BurnsideFiniteness/.build_b24" \
  lean Main/BurnsideFiniteness/AxiomAudit23.lean

# Unconditional B(2,4) <= 4096 ([propext] only)
LEAN_PATH="Main/BurnsideFiniteness/.build:Main/BurnsideFiniteness/.build_b24" \
  lean Main/BurnsideFiniteness/AxiomAudit25.lean

# B(2,3) <= 27
LEAN_PATH="Main/BurnsideExp6/.build:Main/BurnsideFiniteness/.build" \
  lean Main/BurnsideExp6/AxiomAuditExp6.lean

# Class-3 Levi-van der Waerden and B(m,3) <= 3^(m + C(m,2) + C(m,3))
LEAN_PATH="Main/BurnsideExp6/.build:Main/BurnsideFiniteness/.build" \
  lean Main/BurnsideExp6/AxiomAuditExp6_2.lean
```

*(Note: A single-file check confirms zero `sorry`, zero `sorryAx`, zero `native_decide`, zero `admit`, zero `axiom` declarations, and zero `unsafe`/`implemented_by`/`extern` usages across the finished source files.)*

---

## Paused / Archived Work (`BurnsideExp6`, Phases 24–29)

The exponent-6 (`B(m,6)`) track in `Main/BurnsideExp6/` is **paused and archived as partial groundwork**:

- Reusable foundations (`Exp6.lean`, `Schreier.lean`, `ExtFinite.lean`, `Quotient.lean`, `SchreierTree.lean`, `O2`, `O3`) and conditional wrapper modules (`Exp6HallRed.lean`, `Exp6HallLemmas.lean`, `O3AndSeries.lean`) remain untouched.
- Phase 29 (`Main/BurnsideExp6/Exp6HallCore.lean`) is **incomplete**: it failed in `Logs/test682.txt` and stopped mid-compile in `Logs/test683.txt`. It is intentionally left unfixed.
- The core Hall (1958) step — proving existence of the `(N₂, N₃)` subgroup pair — is **not** formalized here.

See [`Main/BurnsideExp6/PAUSED_ARCHIVE.md`](Main/BurnsideExp6/PAUSED_ARCHIVE.md) and [`Main/BurnsideExp6/ROADMAP.md`](Main/BurnsideExp6/ROADMAP.md) for the exact breakdown.

---

## More Documentation

- [`Main/BurnsideFiniteness/PROOF_OVERVIEW.md`](Main/BurnsideFiniteness/PROOF_OVERVIEW.md) — plain-language walkthrough of both `B(2,4)` and `R(2,4)` proofs.
- [`Main/BurnsideFiniteness/ROADMAP.md`](Main/BurnsideFiniteness/ROADMAP.md) — module-by-module list for `B(m,2)` and `B(2,4) / R(2,4)`.
- [`Main/BurnsideExp6/PAUSED_ARCHIVE.md`](Main/BurnsideExp6/PAUSED_ARCHIVE.md) — archive status for `BurnsideExp6` Phases 24–29.
- `Main/BurnsideFiniteness/` and `Logs/` also retain earlier B(2,5) / Todd–Coxeter prototype files and immutable build logs (`test1.txt`–`test683.txt`).

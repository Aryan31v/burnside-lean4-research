# `BurnsideExp6` Status: Split Between Finished `B(m,3)` and Paused `B(m,6)` Groundwork

This folder contains **two** distinct things. Keep them separate when reading or publishing:

## 1. Finished & Included in the Pure-Axiom Release (`B(m,3)`)

These three files are **complete, pure-axiom verified**, and included in the top-level release [`../../README.md`](../../README.md):

- `Exp3.lean` — `Exp3Group G`, conjugation commutativity, and unconditional `B_2_3_finite` (`|⟨a, b⟩| ≤ 27`).
- `Exp3Class3.lean` — full class-3 Levi–van der Waerden theorem (`exp3_Q4_eq_one`, `exp3_triple_skew`, `exp3_triple_cyclic`, `exp3_triple_central`, `exp3_comm_comm_comm_eq_one`, multilinearity), verified with **`[propext]` only**.
- `Exp3Bm3.lean` — general `B(m,3)` cover construction and bound `B_m_3_finite_bound` (`|b3Cover gens| = 3 ^ (m + C(m,2) + C(m,3))`).
- Audits: `AxiomAuditExp6.lean` (note: covers both `Exp3.lean` and `Exp6.lean`) and `AxiomAuditExp6_2.lean`.

## 2. Paused & Archived Partial Groundwork (`B(m,6)`, Phases 24–29)

Everything below is **intentionally paused** and kept intact for reference only. Do not cite it as a proof of `B(m,6)`.

- **Reusable foundations (verified, zero `sorry` / `native_decide`):**
  - `Exp6.lean` — `Exp6Group G`, Bézout/CRT decomposition `x = x^3 * x^4`.
  - `Schreier.lean` — finitely generated subgroups via right transversals and Schreier rank bound.
  - `ExtFinite.lean` — normal subgroups, finite extensions, abelian exponent-6 bound `≤ 6^m`.
  - `Quotient.lean` — quotient groups and homomorphisms.
  - `SchreierTree.lean` — Schreier tree construction, unconditional metabelian exponent-6 bound, and `O2(G)`.
- **Conditional wrappers around the missing Hall (1958) core (honest, but do not prove `B(m,6)`):**
  - `Exp6HallRed.lean` — reductions to `G2`, `G3`, and `G2 ∩ G3` assuming missing exponent hypotheses.
  - `Exp6HallLemmas.lean` — subdirect-cover and order-bound wrappers assuming a `(N₂, N₃)` pair exists.
  - `O3AndSeries.lean` — `O3(G)` and `HasExp23Series` wrappers assuming quotients satisfy the missing condition.
  - Audits: `AxiomAuditExp6_3.lean` through `AxiomAuditExp6_7.lean`.
- **Paused incomplete draft (Phase 29 — do not treat as verified):**
  - `Exp6HallCore.lean` and `AxiomAuditExp6_8.lean` — small two-generator cases plus two more conditional wrappers. **Failed** in `../../Logs/test682.txt` and **stopped mid-compile** in `../../Logs/test683.txt`. Left untouched on purpose.

### Why this track is paused

The hard core of Hall (1958) — proving existence of the matching `(N₂, N₃)` normal subgroup pair for every `m`-generated exponent-6 group — is **not** solved here. Continuing to add conditional wrappers does not advance that core. Any future restart should begin on paper by finding the shortest proof of the `(N₂, N₃)` existence theorem rather than resuming `Exp6HallCore.lean`.

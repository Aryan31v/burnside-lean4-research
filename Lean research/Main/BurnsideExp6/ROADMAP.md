# Burnside `B(m, 6)` Formalization Roadmap (Hall 1958, Lean 4.37.0)

> **Status: PAUSED / ARCHIVED (Phases 24–29)**
>
> - **Finished and packaged:** `B(m,3)` (`Exp3.lean`, `Exp3Class3.lean`, `Exp3Bm3.lean`) is complete and included in the pure-axiom release [`../../README.md`](../../README.md).
> - **Paused partial groundwork:** Phases 24–29 (`Exp6.lean` through `O3AndSeries.lean`, plus incomplete `Exp6HallCore.lean` from `test682.txt` / `test683.txt`) are archived untouched. See [`PAUSED_ARCHIVE.md`](PAUSED_ARCHIVE.md). Do **not** resume conditional wrapper lemmas; the missing core is the Hall (1958) `(N₂, N₃)` existence proof.

Verification status for finished modules: Pure Lean 4.37.0 kernel verification — **no Mathlib, zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms**.
Reuses `CoreGroup.lean` and `Exp2.lean` from `../BurnsideFiniteness/` without modifying any verified `B_2_4_finite` / `Exp4R24` / `B24Cert` files.

## Dependency Path to Marshall Hall Jr. (1958): `B(m, 6)` is Finite

1. **`B(m, 2)` finite (`≤ 2^m`)** — *Already 100% proved* in `../BurnsideFiniteness/Exp2.lean` (`exp2_B_m_2_finite_bound`, `exp2_B_m_2_list_card`).
2. **`B(m, 3)` finite (Burnside 1902 / Levi–van der Waerden 1933)** — *100% proved* in `Exp3.lean`, `Exp3Class3.lean`, and `Exp3Bm3.lean`!
   - `Exp3Group G` (`x^3 = 1`), `x⁻¹ = x^2`, `x * y * x = y⁻¹ * x⁻¹ * y⁻¹`.
   - Every element commutes with all its conjugates (`exp3_conj_comm`), and all conjugates of `x` pairwise commute (`exp3_conj_pairwise_comm`).
   - **Unconditional `B_2_3_finite`**: explicit 27-element cover list `b23List a b` (`|⟨a, b⟩| ≤ 27 = 3^3`).
   - **Full class-3 Levi–van der Waerden theorem (`Exp3Class3.lean`)**: `exp3_triple_skew`, `exp3_triple_cyclic`, **`exp3_Q4_eq_one`** (`[[[x, y], z], w] = 1`, `γ_4(G) = {1}`), **`exp3_triple_central`**, **`exp3_comm_comm_comm_eq_one`**, and full multilinearity (`exp3_triple_mul_left/mid/right`) — **all `[propext]` only**!
   - **General `B(m, 3)` sharp order bound (`Exp3Bm3.lean`)**: **`B_m_3_finite_bound`** and **`b3Cover_length`** (`|b3Cover gens| = 3 ^ (m + C(m, 2) + C(m, 3))`)!
3. **`Exp6Group G` foundations** — `Exp6.lean`:
   - `Exp6Group G` (`x^6 = 1`), `x⁻¹ = x^5`, `gpow_mod6`.
   - Order-3 squares (`exp6_sq_cube`) and order-2 cubes (`exp6_cube_sq`).
   - Unique CRT/Bézout decomposition `x = x^3 * x^4` (`u^2 = 1`, `v^3 = 1`, `u * v = v * u`).
   - Parity homomorphism / normal subgroups `sqSubgrp` / `cubeSubgrp` foundations.
4. **Hall (1958) structural reduction for `B(m, 6)`** *(in progress)*:
   - **`Schreier.lean`** — *100% proved*: `InGen`, `RightTransversal`, `schreierGen`, `schreierGens_length` (`|T| * |gens|`), `schreier_subgrp_fgen`, `schreier_subgrp_fgen_all`, and **`schreier_rank_bound`** (`≤ 1 + (m - 1) * n` for a Schreier transversal).
   - **`ExtFinite.lean`** — *100% proved*: `NormalSubgrp`, `extCover` (`extCover_length`, `extCover_mem`, `ext_finite_card_bound`, `ext_cover_subgrp`), `GroupHom` / `ext_of_hom_kernel_image`, abelian exponent-6 bound **`exp6_abelian_finite_bound`** (`≤ 6^m`), subgroup bridges **`subgrpExp2Group`** / **`subgrpExp3Group`**, and Hall (1958) order arithmetic **`hallExp6Order_m2`** (`|B(2, 6)| = 2^{28} * 3^{25}`).
   - **`Quotient.lean`** — *100% proved*: `quotSetoid`, `QuotGroup N`, `quotMyGroup`, `quotHom`, `quotHom_surj`, `quotHom_ker_iff`, `quot_gpow_eq`, `InGen_map`, `rightTransversalOfQuotCover`, and `quotCoverOfRightTransversal`.
   - **`Exp6HallRed.lean`** — *100% proved*: `normalClosure`, `G2`, `G3`, `G2_inter_G3`, `quotG2_exp2Group`, `quotG3_exp3Group`, **`G_mod_G2_finite_bound`** (`≤ 2^m`), **`G_mod_G3_finite_bound`** (`≤ 3^{m + C(m,2) + C(m,3)}`), **`G2_fgen_of_fgen`**, **`G3_fgen_of_fgen`**, **`hall_reduce_to_G2`**, **`hall_reduce_to_G3`**, **`G2_inter_G3_coset_bound`**, **`hall_reduce_to_G2_inter_G3`**, **`hall_finite_if_G2_exp3`**, and **`hall_finite_if_G3_exp2`**.
   - **`Exp6HallLemmas.lean`** — *100% proved*: **`exp6_torsion_inter_trivial`**, **`exp6_involution_comm_order3`**, **`exp6_part2_comm_order3`**, `torsion2Subgrp`/`torsion3Subgrp`, **`subdirect_cover_bound`**, **`exp6_hall_finite_of_23_subdirect`**, **`hallExp6Order_m1`** (`|B(1,6)| = 6`), closed-form **`two_mul_choose2`/`six_mul_choose3`**, **`hallA_eq_schreier`**, **`hallExp3_eq_choose`**, **`exp6_hall_order_of_G2_exp3_tree`** (`≤ 3^{hallExp3 m} * 2^m`), **`exp6_hall_order_of_G3_exp2_tree`** (`≤ 2^{hallA m} * 3^{m+C(m,2)+C(m,3)}`), `derivedSubgrp`, and **`exp6_metabelian_finite_of_comm_fgen`** (`6^r * 6^m`).
   - **`SchreierTree.lean`** — *100% proved*: **`exists_closed_tree`**, **`schreier_tree_of_finite_cover`**, **`schreier_rank_bound_unconditional`** (`≤ 1 + (m - 1) * N`), unconditional **`exp6_metabelian_finite`** (`≤ 6^(1+(m-1)*6^m) * 6^m`), unconditional **`exp6_hall_order_of_G2_exp3_uncond`** (`≤ 3^{hallExp3 m} * 2^m`), unconditional **`exp6_hall_order_of_G3_exp2_uncond`** (`≤ 2^{hallA m} * 3^{m+C(m,2)+C(m,3)}`), **`exp6_normal2_comm_eq_one`**, **`O2`**, **`O2_exp2`**, **`O2_abelian`**, and **`O2_inter_normal3_trivial`** (all `O2` theorems `[propext]` only!).
   - **`O3AndSeries.lean`** — *100% proved*: **`exp6_sq_eq_one_of_normal2`**, **`exp6_cube_eq_one_of_normal3`**, **`exp6_normal3_mul_exp3`**, **`O3`**, **`O3_exp3`**, **`O2_le_of_normal2`**, **`O3_le_of_normal3`**, **`O3_class3`** (`γ_4(O3(G)) = {1}`), **`O2_inter_O3_trivial`**, **`O2_O3_comm_eq_one`**, **`O2_quot_O2_trivial`** (`O2(G/O2) = {1}`), **`O3_quot_O3_trivial`** (`O3(G/O3) = {1}`), **`O2_maps_to_O2_quot_O3`**, **`O3_maps_to_O3_quot_O2`**, **`exp6_finite_of_quot_O2_O3_finite`**, **`exp6_finite_of_normal_exp2_quot_finite`**, **`exp6_finite_of_normal_exp3_quot_finite`**, **`exp6_finite_of_normal_metabelian_quot_finite`**, **`HasExp23Series`**, **`exp6_finite_of_exp23_series`**, **`hasExp23Series_of_quot_O2`**, **`hasExp23Series_of_quot_O3`**!
   - *Next milestone (honest gap to unconditional `B_m_6_finite`)*:
     - Prove the existence of the Hall (1958) subdirect pair `(N₂, N₃)` (showing every `m`-generated exponent-6 group `G` has a normal `2`-subgroup `N₂` with `(G/N₂)^2` of exponent 3 and a normal `3`-subgroup `N₃` with `(G/N₃)^3` of exponent 2) — equivalently, that `G / O2(G)` has `(G/O2)^2` of exp 3 and `G / O3(G)` has `(G/O3)^3` of exp 2, which also immediately gives `HasExp23Series` and discharges `exp6_finite_of_quot_O2_O3_finite` / `exp6_hall_finite_of_23_subdirect`!

## Module Status

| Module | Status | Key Theorems |
| --- | --- | --- |
| `../BurnsideFiniteness/CoreGroup.lean` | ✓ Verified | `MyGroup`, `gpow`, `conj`, `comm`, `Subgrp` |
| `../BurnsideFiniteness/Exp2.lean` | ✓ Verified | `Exp2Group`, `exp2_B_m_2_finite_bound` (`≤ 2^m`) |
| `Exp3.lean` | ✓ Verified | `Exp3Group`, `exp3_conj_comm`, `exp3_comm_comm_left/right`, `B_2_3_finite` (`≤ 27`) |
| `Exp3Class3.lean` | ✓ Verified | `exp3_Q4_eq_one` (`γ_4 = 1`), `exp3_triple_central`, `exp3_comm_comm_comm_eq_one` (`[propext]` only) |
| `Exp3Bm3.lean` | ✓ Verified | `b3Cover_length`, `b3Cover_closed_mul`, `B_m_3_finite_bound` (`≤ 3^{m + C(m,2) + C(m,3)}`) |
| `Exp6.lean` | ✓ Verified | `Exp6Group`, `exp6_inv_eq_pow5`, `exp6_sq_cube`, `exp6_cube_sq`, `exp6_crt_decomp` |
| `Schreier.lean` | ✓ Verified | `InGen`, `RightTransversal`, `schreier_subgrp_fgen`, `schreier_subgrp_fgen_all`, `schreier_rank_bound` |
| `ExtFinite.lean` | ✓ Verified | `NormalSubgrp`, `ext_finite_card_bound`, `ext_of_hom_kernel_image`, `exp6_abelian_finite_bound`, `subgrpExp2Group`, `subgrpExp3Group`, `hallExp6Order_m2` |
| `Quotient.lean` | ✓ Verified | `QuotGroup`, `quotMyGroup`, `quotHom`, `rightTransversalOfQuotCover`, `quotCoverOfRightTransversal` |
| `Exp6HallRed.lean` | ✓ Verified | `G2`, `G3`, `G2_inter_G3`, `G_mod_G2/G3_finite_bound`, `G2/G3_fgen_of_fgen`, `hall_reduce_to_G2/G3/G2_inter_G3`, `hall_finite_if_G2_exp3`, `hall_finite_if_G3_exp2` |
| `Exp6HallLemmas.lean` | ✓ Verified | `exp6_torsion_inter_trivial`, `exp6_involution_comm_order3`, `exp6_part2_comm_order3`, `subdirect_cover_bound`, `exp6_hall_finite_of_23_subdirect`, `exp6_hall_order_of_G2_exp3_tree`, `exp6_hall_order_of_G3_exp2_tree`, `exp6_metabelian_finite_of_comm_fgen` |
| `SchreierTree.lean` | ✓ Verified | `schreier_tree_of_finite_cover`, `schreier_rank_bound_unconditional`, `exp6_metabelian_finite`, `exp6_hall_order_of_G2_exp3_uncond`, `exp6_hall_order_of_G3_exp2_uncond`, `O2`, `O2_abelian`, `O2_inter_normal3_trivial` |
| `O3AndSeries.lean` | ✓ Verified | `O3`, `O3_exp3`, `O3_class3`, `O2_inter_O3_trivial`, `O2_O3_comm_eq_one`, `O2_quot_O2_trivial`, `O3_quot_O3_trivial`, `exp6_finite_of_quot_O2_O3_finite`, `exp6_finite_of_normal_exp2/exp3/metabelian_quot_finite`, `HasExp23Series`, `exp6_finite_of_exp23_series` |
| `AxiomAuditExp6.lean` | ✓ Verified | `#print axioms` audit of `Exp3.lean` and `Exp6.lean` |
| `AxiomAuditExp6_2.lean` | ✓ Verified | `#print axioms` audit of `Exp3Class3.lean` and `Exp3Bm3.lean` |
| `AxiomAuditExp6_3.lean` | ✓ Verified | `#print axioms` audit of `Schreier.lean` and `ExtFinite.lean` |
| `AxiomAuditExp6_4.lean` | ✓ Verified | `#print axioms` audit of `Quotient.lean` and `Exp6HallRed.lean` |
| `AxiomAuditExp6_5.lean` | ✓ Verified | `#print axioms` audit of `Exp6HallLemmas.lean` |
| `AxiomAuditExp6_6.lean` | ✓ Verified | `#print axioms` audit of `SchreierTree.lean` |
| `AxiomAuditExp6_7.lean` | ✓ Verified | `#print axioms` audit of `O3AndSeries.lean` |

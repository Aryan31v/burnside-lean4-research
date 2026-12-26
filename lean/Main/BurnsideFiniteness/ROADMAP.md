# Burnside Finiteness Formalization Roadmap (Lean 4.37.0)

Status: Pure Lean 4.37.0 kernel verification — **no Mathlib, zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms**.

## 100% Proved (Kernel-Verified Modules)

1. `CoreGroup.lean` — `MyGroup`, cancellation, inverses, `gpow`, `conj`, `comm`, `Subgrp`.
2. `Exp2.lean` — Complete proof that every exponent-2 group is abelian and `B(m,2)` is finite (`≤ 2^m`).
3. `Exp4.lean` — Core exponent-4 identities (`x⁻¹ = x³`, `(x²)² = 1`, `sanov_aba`, `sanov_abab`, `sanov_two_involutions_center_a/b`, `exp4_gpow_mod4`).
4. `SanovStep.lean` — Alternating words `evalAlt`, `sanovExtSubgroup H a ha2` bundled as `Subgrp G`, `sanov_collapse_one`, `sanov_step_middle`.
5. `SanovNormalForm.lean` — Normalized Sanov doubling bound (`|⟨H, a⟩| ≤ 2|H|` whenever `a` normalizes `H` and `a² ∈ H`).
6. `SanovQuotient.lean` — Normal subgroup `sqSubgrp G` (`G²`), quotient group `GModSq G` (`G / G²`) with `Exp2Group` instance, abelianness, and `|G / G²| ≤ 2^m`.
7. `SanovD8.lean` — Any two involutions in an exponent-4 group generate a subgroup of order `≤ 8`.
8. `SanovAlternation.lean` — Involution-commutator laws (`[u, v] = (u*v)²`, nilpotency class ≤ 2 for any two involutions, `[[u, v], u] = 1`).
9. `SanovExtension.lean` — Finite-index product cover (`G²` finite ⇒ `G` finite) and complete `≤ 4^m` bound for abelian exponent-4 groups.
10. `SanovCentral.lean` — Nilpotent class-2 exponent-4 finite cover (`4^m * |Z(G)|`).
11. `SanovAltWords.lean` — Sanov 3-to-1 collapses (`a*h*a*h*a = h⁻¹*a⁻¹*h⁻¹` and `a*h*a*(h*a²)*a = h⁻¹*a⁻¹*h⁻¹*a²`), `sanov_reduce_to_reduced`, unified `|⟨H, a⟩| ≤ 8` for `|H| ≤ 2` (`D_8` and `Q_8`).
12. `SanovSubgrpChain.lean` — Complete `2m`-step generator-chain reduction: `SanovExtPrinciple G` alone implies `sanov_B_m_4_finite_of_ext` and `sanov_B_m_4_subgrp_finite_of_ext`.
13. `SanovIndex2.lean` — Unconditional `sanov_ext_normalizer_index_le_2`: arbitrary finite `|H|` with `[H : H ∩ a⁻¹ H a] ≤ 2` ⇒ `|⟨H, a⟩| ≤ 3|H| + |H|²`.
14. `SanovCosetPush.lean` — `normInter H a = H ∩ a⁻¹ H a`, unconditional `sanov_ext_normInter_finite` (`|⟨N, a⟩| ≤ 2|N|`), concrete `sanov_ext_C4_finite` (`|⟨C_4, a⟩| ≤ 28` when `c² ∈ N`), and general `sanov_coset_rep_reduce`.
15. `SanovCosetCollapse.lean` — General left-coset 3-to-1 collapse `a*b*a*c*a = (b⁻¹*a²)*a*(b⁻¹*(a²*conj a (b⁻¹*c)*a²))` (`sanov_same_left_coset_collapse`, `sanov_evalAlt_left_coset_collapse`) and strong-induction reduction `sanov_reduce_to_coset_reduced` (no middle element in `N`, no adjacent pair in the same left coset of `N`).

16. `SanovSquareFree.lean` — General Block-Square Collapse Law (`a * U * a * U * a = U⁻¹ * a⁻¹ * U⁻¹`, dropping `a`-count by `-2` for **any** block length `d ≥ 1`), length-preserving `evalAlt` inversion (`evalAlt_inv_same_len`), `evalAlt_block_square_collapse`, and binary pigeonhole (`binary_has_square_at_head` + `sanov_binary_word_step_down`: every word of length `≥ 5` over `{r1, r2}` drops by `-2`).
17. `SanovIndex3.lean` — Unconditional `sanov_ext_index_le_3`: for ANY finite subgroup `H` of an exponent-4 group with `a² ∈ H` and `[H : normInter H a] ≤ 3`, `⟨H, a⟩` is finite with explicit covering list `index3Cover` of size `|H| + 15 * |H|²`.
18. `SanovNilpotent.lean` — Independent Wright (1961) nilpotent-chain reduction: genuine `Exp4Group` quotient `QuotG N`, `finite_of_normal_and_quot`, `HasFiniteCoverChain`, `sanov_exp4_finite_of_cover_chain`, `exp4_abelian_coset_cover`, `exp4_abelian_has_cover_chain`, and exponent-4 involution-commutator identities (`exp4_comm_sq_eq_mul_involutions`, `exp4_conj_sq_involution`).
19. `SanovLCS.lean` — Left-commutator algebra (`comm_inv_swap`, `conj_comm`, `comm_mul_left/right`, `comm_inv_left/right`), exact **Hall–Witt identity** (`hall_witt`), lower central series `lcs G k`, `lcs_normal`, `lcs_antitone`, `lcs_factor_abelian`, `lcs_factor_cover_step` (`4^{gens.length}`), and `sanov_lcs_nilpotent_finite`.
20. `SanovLCSGen.lean` — **Three-Subgroup Lemma** (`three_subgroup_lemma`), centrality of `γ_k` mod `γ_{k+1}`, full bilinearity of `comm` mod `γ_{k+2}`, inductive finite generation of **every** lower central factor (`lcs_factor_gen_step`, `lcs_all_factors_fgen`), and **`sanov_exp4_fgen_nilpotent_finite`**: ANY `m`-generated exponent-4 group with `lcs G c = {1}` for ANY finite `c` is unconditionally finite!
21. `Exp4Engel.lean` — Universal **Associated Lie Ring** theorem for exponent-4 groups: `[x, y]^2 = 1` in class 2 (`exp4_comm_sq_eq_one_of_central`), `[x, y]^2 ∈ γ_3` (`exp4_comm_sq_mem_lcs2`), **`exp4_lcs_sq_mem_next`** (`∀ k ≥ 1, ∀ x ∈ lcs G k, x * x ∈ lcs G (k + 1)` — every factor `γ_2/γ_3, γ_3/γ_4, ...` is elementary abelian of exponent 2!), sharpened `2^{gens.length}` cover (`exp4_lcs_factor_cover_exp2`), and **sharp `|B(2,4) / γ_3| ≤ 32`** (`exp4_class2_2gen_order_le_32`).
22. `Exp4Class3.lean` — Universal class-3 exponent-4 squares drop by 2 steps: `exp4_comm_sq_eq_one_class3`, **`exp4_comm_sq_mem_lcs3`** (`[x, y]^2 ∈ γ_4`), **`lcs_comm_lcs_mem`** (`[γ_{i+1}, γ_{j+1}] ⊆ γ_{i+j+2}` via `three_subgroup_lemma`), and **`exp4_lcs_sq_mem_add2`** (`∀ k ≥ 1, ∀ x ∈ lcs G k, x * x ∈ lcs G (k + 2)` — i.e., `γ_2^2 ⊆ γ_4`, `γ_3^2 ⊆ γ_5`, `γ_4^2 ⊆ γ_6`, `γ_5^2 ⊆ γ_7`, ...).
23. `Exp4Class4.lean` — Universal degree-5 exponent-4 identity: `exp4_comm_sq_eq_triple_abstract`, **`exp4_comm_sq_eq_triple_mod_lcs5`** (`[c, a]^2 ≡ [c, a, a, a] (mod γ_6)` for all `c ∈ γ_2, a ∈ G`), `exp4_ca_sq_eq_caaa_mod_lcs5`, and `exp4_cb_sq_eq_cbbb_mod_lcs5`.
24. `Exp4Class5Rels.lean` — Exact weight-5 relations **`R1` and `R4`** of `B(2,4)`: `exp4_sq_mul_eq_dyy_abstract`, `exp4_comm_b_asq_mem_lcs2`, `exp4_b_asq_eq_ca_mod_lcs3`, `exp4_comm_asq_mem_add2`, **`exp4_caaa_eq_cabb_mod_lcs5`** (`caaa ≡ cabb mod γ_6`), and **`exp4_cbbb_eq_cbaa_mod_lcs5`** (`cbbb ≡ cbaa mod γ_6`).
25. `Exp4Class5HW.lean` — Exact Hall–Witt weight-5 canonical basis reduction: `exp4_caba_eq_caab_cca_mod_lcs5`, `exp4_cab_eq_cba_mod_lcs4`, `exp4_cbaa_eq_caab_cca_mod_lcs5`, and **`exp4_cbbb_eq_caab_cca_mod_lcs5`** (`cbbb ≡ caab * cca mod γ_6`).
26. `Exp4Class5R2R3.lean` — Exact weight-5 relations **`R2` and `R3`** of `B(2,4)`: **`exp4_cabb_eq_cca_mod_lcs5`** (`cabb ≡ cca mod γ_6`, derived directly from `R1(a, a * b)` + `exp4_caba_eq_caab_cca_mod_lcs5`), `exp4_caaa_eq_cca_mod_lcs5` (`caaa ≡ cca mod γ_6`), `exp4_cbaa_eq_ccb_mod_lcs5` (`R2(b, a)` symmetry), and **`exp4_ccb_eq_caab_cca_mod_lcs5`** (`ccb ≡ caab * cca mod γ_6`).
27. `Exp4Class6.lean` — Complete **weight-6 vanishing modulo `γ_7`**: `exp4_involution_comm_sq_eq_one` (exact in `G`!), `exp4_caa_sq_eq_one_mod_lcs6` (`caa² ≡ 1 mod γ_7`), `exp4_caa_sq_eq_caaaa_mod_lcs6` (`caa² ≡ caaaa mod γ_7`), `exp4_caaaa_eq_one_mod_lcs6`, **`exp4_cca_a_eq_one_mod_lcs6`** (`[cca, a] ≡ 1 mod γ_7`), **`exp4_ccb_b_eq_one_mod_lcs6`** (`[ccb, b] ≡ 1 mod γ_7`), `exp4_cab_sq_eq_one_mod_lcs6` (`cab² ≡ 1 mod γ_7` from `[a², b²]² = 1`), **`exp4_cca_b_eq_one_mod_lcs6`** (`[cca, b] ≡ 1 mod γ_7`), **`exp4_caab_b_eq_one_mod_lcs6`** (`[caab, b] ≡ 1 mod γ_7`), and **`exp4_caab_a_eq_one_mod_lcs6`** (`[caab, a] ≡ 1 mod γ_7` via Hall–Witt on `(ca, c, a)` and `(caa, a, b)`).
28. **`Exp4R24.lean`** — **LANDMARK: The Restricted Burnside Theorem `R(2, 4) ≤ 4096` (`2^12`)** in pure Lean 4.37.0!
    - `exp4_cbba_eq_caab_mod_lcs5`: `cbba ≡ caab (mod γ_6)`.
    - `exp4_2gen_lcs4_gen`: exact minimal generating lists `[a, b]` (16), `[c]` (2), `[ca, cb]` (4), `[caa, cab, cbb]` (8), `[caab, cca]` (4) — product `16 * 2 * 4 * 8 * 4 = 4096`.
    - **`exp4_2gen_lcs5_eq_lcs6`**: `γ_6(G) = γ_7(G)` for every 2-generated exponent-4 group `G`.
    - **`exp4_2gen_lcs_stabilizes`**: `γ_{k+1}(G) = γ_6(G)` for all `k ≥ 5`.
    - **`exp4_2gen_lcs5_cover_4096`**: explicit coset cover of `G` modulo `γ_6(G)` of length **exactly `4096`**.
    - **`R_2_4_order_le_4096`**: for EVERY 2-generated exponent-4 group `G` and EVERY `k : Nat`, `G / lcs G k` is covered by a list of length **`4096`**!
    - **`B_2_4_finite_of_nilpotent`**: ANY nilpotent 2-generated exponent-4 group (of ANY class `c`) has order **at most `4096`**!
29. **`Exp4B24Exact.lean`** — **Exact Non-Modular Involution-Center Theorems** (ONLY `[propext]`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `native_decide`!):
    - `exp4_involution_comm_conj_sq`: if `x^2 = 1`, then `x` commutes with `conj (y^2) x`.
    - `exp4_involution_comm_sq_comm_left`: if `x^2 = 1`, then `[x, y]^2` commutes with `x` (exact in `G`).
    - **`exp4_involution_comm_sq_comm_right`**: if `x^2 = 1`, then **`[x, y]^2` commutes with `y`** (exact 4-line proof in `G` via `x0*x1*x2*x3 = 1` and `x0↔x2, x1↔x3`!).
    - **`exp4_inv_comm_ysq_comm_y`**: if `x^2 = 1`, then **`[[x, y^2], y] = [x, y]^2`** (exact 3-line proof in `G`!).
    - **`exp4_comm_d8z_b_eq_cca` & `exp4_comm_d8z_a_eq_ccb`**: `[[a^2, b^2], b] = [a^2, b]^2` and `[[b^2, a^2], a] = [b^2, a]^2` (exact in `G`).
    - `exp4_cca_sq_eq_one`, `exp4_cca_comm_asq`, `exp4_cca_comm_b`, `exp4_ccb_sq_eq_one`, `exp4_ccb_comm_bsq`, `exp4_ccb_comm_a`.
    - **`exp4_conj_cca_eq_comm_asq_ab` & `exp4_cca_comm_a_iff`**: `[cca, a] = 1 ↔ [a^2, a * b]^2 = [a^2, b]^2` (exact in `G`).

30. **`Exp4TCCore.lean`** — **Proof-Carrying Todd–Coxeter Engine for Exponent-4 Groups** (zero axioms for `tc_gen2_covered_of_closed`!):
    - `TCGen`, `invW`, `evalW`, `evalW_append`, `evalW_invW`, `evalW_four_eq_one`.
    - 8 O(1)-checked proof-step combinators: `tc_inv`, `tc_cong`, `tc_sym`, `tc_trans`, `tc_col`, `tc_col_i`, `tc_rel`, `tc_ded`.
    - `tc_gen2_covered_of_closed`: closed finite list containing `1` covers all of `InGen2 a b` (zero axioms!).
31. **`Exp4B24.lean` + `B24Cert/` (`B24Defs0..4`, `B24Pf0..19`, `B24Final`, `B24Close0..15`)** — **LANDMARK UNCONDITIONAL THEOREM: Burnside (1902) `B_2_4_finite` (`|⟨a, b⟩| ≤ 4096`)!**
    - Proof-carrying Todd–Coxeter certificate over all 35 canonical length `≤ 4` relators `w^4 = 1`: 4,096 surviving cosets, 10,406 total cosets (10,324 used), 4 closed-loop relator merges, 4,215 relator deductions, 58,746 sliced proof nodes.
    - **`B_2_4_finite`**: `∀ {G : Type u} [Exp4Group G] (a b : G), ∃ (xs : List G), xs.length = 4096 ∧ ∀ g : G, InGen2 a b g → g ∈ xs`.
    - **Axiom audit (`AxiomAudit25.lean`, `test651.txt`)**: `B_2_4_finite`, `b24List_length`, `one_mem_b24List`, `b24List_closed` depend **ONLY on `[propext]`** (zero `Classical.choice`, zero `Quot.sound`, zero `sorryAx`, zero `native_decide`, zero custom axioms!). `tc_gen2_covered_of_closed` depends on **no axioms at all**.

## Remaining Step for General `sanov_B_m_4_finite`

- **Completed milestone**: **`B_2_4_finite` (`|B(2, 4)| ≤ 4096`) is 100% unconditionally proved in pure Lean 4.37.0!**
- **Next milestone (`B(m, 4)` for general `m ≥ 3`)**:
  - **Path A (Sanov 1940 extension lemma, `SanovSubgrpChain.lean`)**: Prove `SanovExtPrinciple G` for `[H : normInter H a] ≥ 4` (already proved for `|H| ≤ 2`, `[H : N] ≤ 2`, and `[H : N] ≤ 3`).
  - **Path B (Wright 1961 nilpotency, `SanovLCSGen.lean`)**: Prove `γ_{3m}(G) = {1}` for every `m`-generated exponent-4 group `G`, feeding directly into `sanov_exp4_fgen_nilpotent_finite`.

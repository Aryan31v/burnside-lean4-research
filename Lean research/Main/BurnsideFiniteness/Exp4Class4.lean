/-
  Exp4Class4.lean - Universal Exponent-4 Degree-5 Identity:
  For ANY `c ∈ γ_2(G)` and ANY `a ∈ G`:
      `[c, a]^2 ≡ [c, a, a, a] (mod γ_6(G))`!

  Pure Lean 4.37.0 kernel-verified (no Mathlib, zero sorry, zero native_decide).

  Key theorems:
  1. `exp4_comm_sq_eq_triple_abstract`: 8-line algebraic identity in any
     exponent-4 group when `c ∈ γ_2`, `γ_6 = {1}`.
  2. `exp4_comm_sq_eq_triple_mod_lcs5`: for ALL `c ∈ lcs G 1` (`γ_2`) and
     ALL `a : G`:
       `quotMk (lcs_normal 5) (comm c a * comm c a) =
        quotMk (lcs_normal 5) (comm (comm (comm c a) a) a)`!
  3. Immediate specializations for 2-generator exponent-4 groups `⟨a, b⟩`:
     - `exp4_ca_sq_eq_caaa_mod_lcs5`: `[b,a,a]^2 ≡ [b,a,a,a,a] (mod γ_6)`
     - `exp4_cb_sq_eq_cbbb_mod_lcs5`: `[b,a,b]^2 ≡ [b,a,b,b,b] (mod γ_6)`
  4. `exp4_lcs_sq_mem_add3_of_mem_lcs2`: bonus check of `γ_2^2 ⊆ γ_4`,
     `γ_3^2 ⊆ γ_5`, `γ_4^2 ⊆ γ_6` (already in `Exp4Class3`).
-/
import CoreGroup
import Exp4
import SanovNilpotent
import SanovLCS
import SanovLCSGen
import Exp4Engel
import Exp4Class3

namespace BurnsideFiniteness

section Class4TripleIdentity
variable {G : Type u} [Exp4Group G]

private theorem mul_eq_comm_mul4 (a b : G) : a * b = comm a b * (b * a) := by
  unfold comm
  calc a * b
      = a * b * (1 : G) := (mul_one _).symm
    _ = a * b * (a⁻¹ * a) := by rw [mul_left_inv]
    _ = a * b * (a⁻¹ * (1 * a)) := by rw [one_mul]
    _ = a * b * (a⁻¹ * ((b⁻¹ * b) * a)) := by rw [mul_left_inv]
    _ = a * b * a⁻¹ * b⁻¹ * (b * a) := by simp only [mul_assoc]

/-- **Universal Class-5 Exponent-4 Identity (`exp4_comm_sq_eq_triple_abstract`)**:
    In ANY exponent-4 group `G`, if `c, a : G` satisfy the exact `γ_2 / γ_6`
    commutation conditions (`caa ∈ γ_4`, `caaa, cca, ca^2 ∈ γ_5` central of order 2,
    `[c^2, a]` central of order 2, `[caa, c] = [caa, ca] = 1`), then:
      `ca * ca = caaa`! -/
theorem exp4_comm_sq_eq_triple_abstract {a c : G}
    (hca_c : comm (comm c a) c * c = c * comm (comm c a) c)
    (hca_a_ca : comm (comm c a) c * comm c a = comm c a * comm (comm c a) c)
    (hca_a_caa : comm (comm c a) c * comm (comm c a) a = comm (comm c a) a * comm (comm c a) c)
    (hca_a_caaa : comm (comm c a) c * comm (comm (comm c a) a) a = comm (comm (comm c a) a) a * comm (comm c a) c)
    (hcca_sq : comm (comm c a) c * comm (comm c a) c = 1)
    (hcaaa_a : comm (comm (comm c a) a) a * a = a * comm (comm (comm c a) a) a)
    (hcaaa_c : comm (comm (comm c a) a) a * c = c * comm (comm (comm c a) a) a)
    (hcaaa_ca : comm (comm (comm c a) a) a * comm c a = comm c a * comm (comm (comm c a) a) a)
    (hcaaa_caa : comm (comm (comm c a) a) a * comm (comm c a) a = comm (comm c a) a * comm (comm (comm c a) a) a)
    (hcaaa_sq : comm (comm (comm c a) a) a * comm (comm (comm c a) a) a = 1)
    (hcaa_c : comm (comm c a) a * c = c * comm (comm c a) a)
    (hcaa_ca : comm (comm c a) a * comm c a = comm c a * comm (comm c a) a)
    (hcaa_sq : comm (comm c a) a * comm (comm c a) a = 1)
    (hc2_ca : (c * c) * comm c a = comm c a * (c * c))
    (hc2_caa : (c * c) * comm (comm c a) a = comm (comm c a) a * (c * c))
    (hc2_caaa : (c * c) * comm (comm (comm c a) a) a = comm (comm (comm c a) a) a * (c * c))
    (hc2_a_comm : comm (c * c) a * a = a * comm (c * c) a)
    (hc2_a_c2 : comm (c * c) a * (c * c) = (c * c) * comm (c * c) a)
    (hc2_a_sq : comm (c * c) a * comm (c * c) a = 1) :
    comm c a * comm c a = comm (comm (comm c a) a) a := by
  let ca := comm c a
  let caa := comm ca a
  let caaa := comm caa a
  let cca := comm ca c
  -- Step 1: elementary swaps
  have hcaa_a : caa * a = a * caa * caaa := by
    calc caa * a = caaa * (a * caa) := mul_eq_comm_mul4 caa a
      _ = a * (caaa * caa) := by rw [← mul_assoc, hcaaa_a, mul_assoc]
      _ = a * caa * caaa := by rw [hcaaa_caa, ← mul_assoc]
  have hca_c_swap : ca * c = c * ca * cca := by
    calc ca * c = cca * (c * ca) := mul_eq_comm_mul4 ca c
      _ = c * (cca * ca) := by rw [← mul_assoc, hca_c, mul_assoc]
      _ = c * ca * cca := by rw [hca_a_ca, ← mul_assoc]
  have hca_a_swap : ca * a = a * ca * caa * caaa := by
    calc ca * a = caa * (a * ca) := mul_eq_comm_mul4 ca a
      _ = (caa * a) * ca := (mul_assoc _ _ _).symm
      _ = (a * caa * caaa) * ca := by rw [hcaa_a]
      _ = a * caa * (caaa * ca) := by simp only [mul_assoc]
      _ = a * caa * (ca * caaa) := by rw [hcaaa_ca]
      _ = a * (caa * ca) * caaa := by simp only [mul_assoc]
      _ = a * (ca * caa) * caaa := by rw [hcaa_ca]
      _ = a * ca * caa * caaa := by simp only [mul_assoc]
  have hc_a_swap : c * a = a * c * ca * caa * caaa * cca := by
    calc c * a = ca * (a * c) := mul_eq_comm_mul4 c a
      _ = (ca * a) * c := (mul_assoc _ _ _).symm
      _ = (a * ca * caa * caaa) * c := by rw [hca_a_swap]
      _ = a * ca * caa * (caaa * c) := by simp only [mul_assoc]
      _ = a * ca * caa * (c * caaa) := by rw [hcaaa_c]
      _ = a * ca * (caa * c) * caaa := by simp only [mul_assoc]
      _ = a * ca * (c * caa) * caaa := by rw [hcaa_c]
      _ = a * (ca * c) * caa * caaa := by simp only [mul_assoc]
      _ = a * (c * ca * cca) * caa * caaa := by rw [hca_c_swap]
      _ = a * c * ca * (cca * caa) * caaa := by simp only [mul_assoc]
      _ = a * c * ca * (caa * cca) * caaa := by rw [hca_a_caa]
      _ = a * c * ca * caa * (cca * caaa) := by simp only [mul_assoc]
      _ = a * c * ca * caa * (caaa * cca) := by rw [hca_a_caaa]
      _ = a * c * ca * caa * caaa * cca := by simp only [mul_assoc]
  -- Step 2: (a * c)^2 = (a^2 * c^2) * (ca * caa * caaa)
  have hac2 : (a * c) * (a * c) = ((a * a) * (c * c)) * (ca * caa * caaa) := by
    calc (a * c) * (a * c)
        = a * (c * a) * c := by simp only [mul_assoc]
      _ = a * (a * c * ca * caa * caaa * cca) * c := by rw [hc_a_swap]
      _ = (a * a) * c * ca * caa * caaa * (cca * c) := by simp only [mul_assoc]
      _ = (a * a) * c * ca * caa * caaa * (c * cca) := by rw [hca_c]
      _ = (a * a) * c * ca * caa * (caaa * c) * cca := by simp only [mul_assoc]
      _ = (a * a) * c * ca * caa * (c * caaa) * cca := by rw [hcaaa_c]
      _ = (a * a) * c * ca * (caa * c) * caaa * cca := by simp only [mul_assoc]
      _ = (a * a) * c * ca * (c * caa) * caaa * cca := by rw [hcaa_c]
      _ = (a * a) * c * (ca * c) * caa * caaa * cca := by simp only [mul_assoc]
      _ = (a * a) * c * (c * ca * cca) * caa * caaa * cca := by rw [hca_c_swap]
      _ = (a * a) * (c * c) * ca * (cca * caa) * caaa * cca := by simp only [mul_assoc]
      _ = (a * a) * (c * c) * ca * (caa * cca) * caaa * cca := by rw [hca_a_caa]
      _ = (a * a) * (c * c) * ca * caa * (cca * caaa) * cca := by simp only [mul_assoc]
      _ = (a * a) * (c * c) * ca * caa * (caaa * cca) * cca := by rw [hca_a_caaa]
      _ = (a * a) * (c * c) * ca * caa * caaa * (cca * cca) := by simp only [mul_assoc]
      _ = ((a * a) * (c * c)) * (ca * caa * caaa) := by rw [hcca_sq, mul_one]; simp only [mul_assoc]
  -- Step 3: c^2 commutes with a^2
  have hc2_a_swap : (c * c) * a = a * (c * c) * comm (c * c) a := by
    calc (c * c) * a = comm (c * c) a * (a * (c * c)) := mul_eq_comm_mul4 (c * c) a
      _ = a * (comm (c * c) a * (c * c)) := by rw [← mul_assoc, hc2_a_comm, mul_assoc]
      _ = a * (c * c) * comm (c * c) a := by rw [hc2_a_c2, ← mul_assoc]
  have hc2_a2 : (c * c) * (a * a) = (a * a) * (c * c) := by
    calc (c * c) * (a * a) = ((c * c) * a) * a := (mul_assoc _ _ _).symm
      _ = (a * (c * c) * comm (c * c) a) * a := by rw [hc2_a_swap]
      _ = a * (c * c) * (comm (c * c) a * a) := by simp only [mul_assoc]
      _ = a * (c * c) * (a * comm (c * c) a) := by rw [hc2_a_comm]
      _ = a * ((c * c) * a) * comm (c * c) a := by simp only [mul_assoc]
      _ = a * (a * (c * c) * comm (c * c) a) * comm (c * c) a := by rw [hc2_a_swap]
      _ = (a * a) * (c * c) * (comm (c * c) a * comm (c * c) a) := by simp only [mul_assoc]
      _ = (a * a) * (c * c) := by rw [hc2_a_sq, mul_one]
  -- Step 4: (a^2 * c^2)^2 = 1
  have hz2 : ((a * a) * (c * c)) * ((a * a) * (c * c)) = 1 := by
    calc ((a * a) * (c * c)) * ((a * a) * (c * c))
        = (a * a) * ((c * c) * (a * a)) * (c * c) := by simp only [mul_assoc]
      _ = (a * a) * ((a * a) * (c * c)) * (c * c) := by rw [hc2_a2]
      _ = ((a * a) * (a * a)) * ((c * c) * (c * c)) := by simp only [mul_assoc]
      _ = 1 * 1 := by rw [exp4_sq_sq a, exp4_sq_sq c]
      _ = 1 := one_mul 1
  -- Step 5: move w = ca * caa * caaa past a^2 and c^2
  have hcaa_a2 : caa * (a * a) = (a * a) * caa := by
    calc caa * (a * a) = (caa * a) * a := (mul_assoc _ _ _).symm
      _ = (a * caa * caaa) * a := by rw [hcaa_a]
      _ = a * caa * (caaa * a) := by simp only [mul_assoc]
      _ = a * caa * (a * caaa) := by rw [hcaaa_a]
      _ = a * (caa * a) * caaa := by simp only [mul_assoc]
      _ = a * (a * caa * caaa) * caaa := by rw [hcaa_a]
      _ = (a * a) * caa * (caaa * caaa) := by simp only [mul_assoc]
      _ = (a * a) * caa := by rw [hcaaa_sq, mul_one]
  have hca_a2 : ca * (a * a) = (a * a) * ca * caaa := by
    calc ca * (a * a) = (ca * a) * a := (mul_assoc _ _ _).symm
      _ = (a * ca * caa * caaa) * a := by rw [hca_a_swap]
      _ = a * ca * caa * (caaa * a) := by simp only [mul_assoc]
      _ = a * ca * caa * (a * caaa) := by rw [hcaaa_a]
      _ = a * ca * (caa * a) * caaa := by simp only [mul_assoc]
      _ = a * ca * (a * caa * caaa) * caaa := by rw [hcaa_a]
      _ = a * (ca * a) * caa * (caaa * caaa) := by simp only [mul_assoc]
      _ = a * (a * ca * caa * caaa) * caa * 1 := by rw [hca_a_swap, hcaaa_sq]
      _ = (a * a) * ca * caa * (caaa * caa) := by rw [mul_one]; simp only [mul_assoc]
      _ = (a * a) * ca * caa * (caa * caaa) := by rw [hcaaa_caa]
      _ = (a * a) * ca * (caa * caa) * caaa := by simp only [mul_assoc]
      _ = (a * a) * ca * caaa := by rw [hcaa_sq, mul_one]
  have hcaaa_a2 : caaa * (a * a) = (a * a) * caaa := by
    rw [← mul_assoc, hcaaa_a, mul_assoc, hcaaa_a, ← mul_assoc]
  have hw_a2 : (ca * caa * caaa) * (a * a) = (a * a) * (ca * caa * caaa) * caaa := by
    calc (ca * caa * caaa) * (a * a)
        = ca * caa * (caaa * (a * a)) := by simp only [mul_assoc]
      _ = ca * caa * ((a * a) * caaa) := by rw [hcaaa_a2]
      _ = ca * (caa * (a * a)) * caaa := by simp only [mul_assoc]
      _ = ca * ((a * a) * caa) * caaa := by rw [hcaa_a2]
      _ = (ca * (a * a)) * caa * caaa := by simp only [mul_assoc]
      _ = ((a * a) * ca * caaa) * caa * caaa := by rw [hca_a2]
      _ = (a * a) * ca * (caaa * caa) * caaa := by simp only [mul_assoc]
      _ = (a * a) * ca * (caa * caaa) * caaa := by rw [hcaaa_caa]
      _ = (a * a) * (ca * caa * caaa) * caaa := by simp only [mul_assoc]
  have hc2_w : (c * c) * (ca * caa * caaa) = (ca * caa * caaa) * (c * c) := by
    calc (c * c) * (ca * caa * caaa)
        = ((c * c) * ca) * caa * caaa := by simp only [mul_assoc]
      _ = (ca * (c * c)) * caa * caaa := by rw [hc2_ca]
      _ = ca * ((c * c) * caa) * caaa := by simp only [mul_assoc]
      _ = ca * (caa * (c * c)) * caaa := by rw [hc2_caa]
      _ = ca * caa * ((c * c) * caaa) := by simp only [mul_assoc]
      _ = ca * caa * (caaa * (c * c)) := by rw [hc2_caaa]
      _ = (ca * caa * caaa) * (c * c) := by simp only [mul_assoc]
  have hw_z : (ca * caa * caaa) * ((a * a) * (c * c)) =
      ((a * a) * (c * c)) * (ca * caa * caaa) * caaa := by
    calc (ca * caa * caaa) * ((a * a) * (c * c))
        = ((ca * caa * caaa) * (a * a)) * (c * c) := (mul_assoc _ _ _).symm
      _ = ((a * a) * (ca * caa * caaa) * caaa) * (c * c) := by rw [hw_a2]
      _ = (a * a) * (ca * caa * caaa) * (caaa * (c * c)) := by simp only [mul_assoc]
      _ = (a * a) * (ca * caa * caaa) * ((c * c) * caaa) := by rw [hc2_caaa]
      _ = (a * a) * ((ca * caa * caaa) * (c * c)) * caaa := by simp only [mul_assoc]
      _ = (a * a) * ((c * c) * (ca * caa * caaa)) * caaa := by rw [hc2_w]
      _ = ((a * a) * (c * c)) * (ca * caa * caaa) * caaa := by simp only [mul_assoc]
  -- Step 6: (ca * caa * caaa)^2 = ca * ca
  have hw2 : (ca * caa * caaa) * (ca * caa * caaa) = ca * ca := by
    calc (ca * caa * caaa) * (ca * caa * caaa)
        = ca * caa * (caaa * ca) * caa * caaa := by simp only [mul_assoc]
      _ = ca * caa * (ca * caaa) * caa * caaa := by rw [hcaaa_ca]
      _ = ca * (caa * ca) * (caaa * caa) * caaa := by simp only [mul_assoc]
      _ = ca * (ca * caa) * (caa * caaa) * caaa := by rw [hcaa_ca, hcaaa_caa]
      _ = (ca * ca) * (caa * caa) * (caaa * caaa) := by simp only [mul_assoc]
      _ = ca * ca := by rw [hcaa_sq, hcaaa_sq, mul_one, mul_one]
  -- Step 7: ((a * c)^2)^2 = ca^2 * caaa = 1 => ca^2 = caaa!
  have h4 : (a * c) * (a * c) * ((a * c) * (a * c)) = (ca * ca) * caaa := by
    rw [hac2]
    let z := (a * a) * (c * c)
    let w := ca * caa * caaa
    have hcaaa_w : caaa * w = w * caaa := by
      calc caaa * (ca * caa * caaa)
          = (caaa * ca) * caa * caaa := by simp only [mul_assoc]
        _ = (ca * caaa) * caa * caaa := by rw [hcaaa_ca]
        _ = ca * (caaa * caa) * caaa := by simp only [mul_assoc]
        _ = ca * (caa * caaa) * caaa := by rw [hcaaa_caa]
        _ = (ca * caa * caaa) * caaa := by simp only [mul_assoc]
    calc (z * w) * (z * w)
        = z * (w * z) * w := by simp only [mul_assoc]
      _ = z * (z * w * caaa) * w := by rw [hw_z]
      _ = (z * z) * w * (caaa * w) := by simp only [mul_assoc]
      _ = 1 * w * (w * caaa) := by rw [hz2, hcaaa_w]
      _ = (w * w) * caaa := by rw [one_mul]; simp only [mul_assoc]
      _ = (ca * ca) * caaa := by rw [hw2]
  have hprod1 : (ca * ca) * caaa = 1 := h4.symm.trans (exp4_sq_sq (a * c))
  calc ca * ca
      = (ca * ca) * 1 := (mul_one _).symm
    _ = (ca * ca) * (caaa * caaa) := by rw [hcaaa_sq]
    _ = ((ca * ca) * caaa) * caaa := (mul_assoc _ _ _).symm
    _ = 1 * caaa := by rw [hprod1]
    _ = caaa := one_mul caaa

/-- **Universal Theorem (`exp4_comm_sq_eq_triple_mod_lcs5`)**:
    In ANY exponent-4 group `G`, for ALL `c ∈ lcs G 1` (`γ_2(G)`) and ALL `a : G`:
    **`[c, a]^2 ≡ [c, a, a, a] (mod lcs G 5)`** (`γ_6(G)`)! -/
theorem exp4_comm_sq_eq_triple_mod_lcs5 {c : G} (hc : (lcs G 1).carrier c) (a : G) :
    quotMk (lcs_normal 5) (comm c a * comm c a) =
      quotMk (lcs_normal 5) (comm (comm (comm c a) a) a) := by
  let N := lcs G 5
  have hN : IsNormalSubgrp N := lcs_normal 5
  let π : G → QuotG N hN := quotMk hN
  have hca_lcs : (lcs G 2).carrier (comm c a) := lcs_comm_mem 1 hc a
  have hcaa_lcs : (lcs G 3).carrier (comm (comm c a) a) := lcs_comm_mem 2 hca_lcs a
  have hcaaa_lcs : (lcs G 4).carrier (comm (comm (comm c a) a) a) := lcs_comm_mem 3 hcaa_lcs a
  have hcca_lcs : (lcs G 4).carrier (comm (comm c a) c) :=
    lcs_comm_lcs_mem 2 1 (comm c a) c hca_lcs hc
  have hc2_lcs : (lcs G 3).carrier (c * c) := exp4_lcs_sq_mem_add2 1 (by decide) c hc
  have hc2_a_lcs : (lcs G 4).carrier (comm (c * c) a) := lcs_comm_mem 3 hc2_lcs a
  have hsq1 : ∀ (k : Nat) (hk : 1 ≤ k) (z : G), (lcs G k).carrier z →
      (lcs G 5).carrier (z * z) → π z * π z = 1 := by
    intro k _ z _ hz2
    have hm : N.carrier (1⁻¹ * (z * z)) := by rw [inv_one, one_mul]; exact hz2
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  have hcomm1 : ∀ (i j : Nat) (hi : 5 ≤ i + j + 1) (u v : G),
      (lcs G i).carrier u → (lcs G j).carrier v → π u * π v = π v * π u := by
    intro i j hi u v hu hv
    change π (u * v) = π (v * u)
    rw [quotMk_eq_iff]
    have hswap : (u * v)⁻¹ * (v * u) = comm v⁻¹ u⁻¹ := by
      unfold comm; rw [mul_inv_rev, inv_inv, inv_inv]; simp only [mul_assoc]
    rw [hswap]
    have hmem := lcs_comm_lcs_mem j i v⁻¹ u⁻¹ ((lcs G j).inv_mem hv) ((lcs G i).inv_mem hu)
    have hidx : ∀ d, (lcs G d).carrier (comm v⁻¹ u⁻¹) → ∀ e ≤ d, (lcs G e).carrier (comm v⁻¹ u⁻¹) := by
      intro d hd e hed
      induction d generalizing e with
      | zero => exact (Nat.eq_zero_of_le_zero hed) ▸ hd
      | succ d ihd =>
        by_cases h : e = d + 1
        · rw [h]; exact hd
        · exact ihd (lcs_antitone d _ hd) e (by omega)
    exact hidx (j + i + 1) hmem 5 (by omega)
  exact exp4_comm_sq_eq_triple_abstract (a := π a) (c := π c)
    (lcs_quot_central 4 hcca_lcs c).symm
    (lcs_quot_central 4 hcca_lcs (comm c a)).symm
    (lcs_quot_central 4 hcca_lcs (comm (comm c a) a)).symm
    (lcs_quot_central 4 hcca_lcs (comm (comm (comm c a) a) a)).symm
    (hsq1 4 (by decide) _ hcca_lcs (exp4_lcs_sq_mem_next 4 (by decide) _ hcca_lcs))
    (lcs_quot_central 4 hcaaa_lcs a).symm
    (lcs_quot_central 4 hcaaa_lcs c).symm
    (lcs_quot_central 4 hcaaa_lcs (comm c a)).symm
    (lcs_quot_central 4 hcaaa_lcs (comm (comm c a) a)).symm
    (hsq1 4 (by decide) _ hcaaa_lcs (exp4_lcs_sq_mem_next 4 (by decide) _ hcaaa_lcs))
    (hcomm1 3 1 (by decide) _ _ hcaa_lcs hc)
    (hcomm1 3 2 (by decide) _ _ hcaa_lcs hca_lcs)
    (hsq1 3 (by decide) _ hcaa_lcs (exp4_lcs_sq_mem_add2 3 (by decide) _ hcaa_lcs))
    (hcomm1 3 2 (by decide) _ _ hc2_lcs hca_lcs)
    (hcomm1 3 3 (by decide) _ _ hc2_lcs hcaa_lcs)
    (hcomm1 3 4 (by decide) _ _ hc2_lcs hcaaa_lcs)
    (lcs_quot_central 4 hc2_a_lcs a).symm
    (lcs_quot_central 4 hc2_a_lcs (c * c)).symm
    (hsq1 4 (by decide) _ hc2_a_lcs (exp4_lcs_sq_mem_next 4 (by decide) _ hc2_a_lcs))

/-- Specialization: in ANY exponent-4 group, `[b, a, a]^2 ≡ [b, a, a, a, a] (mod γ_6)`. -/
theorem exp4_ca_sq_eq_caaa_mod_lcs5 (a b : G) :
    let c := comm b a
    quotMk (lcs_normal 5) (comm c a * comm c a) =
      quotMk (lcs_normal 5) (comm (comm (comm c a) a) a) :=
  exp4_comm_sq_eq_triple_mod_lcs5 (lcs_comm_mem 0 trivial a) a

/-- Specialization: in ANY exponent-4 group, `[b, a, b]^2 ≡ [b, a, b, b, b] (mod γ_6)`. -/
theorem exp4_cb_sq_eq_cbbb_mod_lcs5 (a b : G) :
    let c := comm b a
    quotMk (lcs_normal 5) (comm c b * comm c b) =
      quotMk (lcs_normal 5) (comm (comm (comm c b) b) b) :=
  exp4_comm_sq_eq_triple_mod_lcs5 (lcs_comm_mem 0 trivial a) b

end Class4TripleIdentity

end BurnsideFiniteness

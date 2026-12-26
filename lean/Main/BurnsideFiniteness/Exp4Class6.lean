/-
  Exp4Class6.lean - Exact Weight-6 Vanishing Modulo γ_7 in Pure Lean 4.37.0!
  (No Mathlib, zero sorry, zero native_decide, zero custom axioms.)

  Key theorems (all universal for ALL `a, b : G` in ANY exponent-4 group `G`):
  1. `exp4_involution_comm_sq_eq_one`: if `u^2 = 1` and `v^2 = 1`, then `[u, v]^2 = 1` (exact in `G`!).
  2. `exp4_caa_sq_eq_one_mod_lcs6`: `caa^2 ≡ 1 (mod γ_7)` (from `[c, a^2]^2 = 1`!).
  3. `exp4_ca_sq_eq_caaa_mod_lcs6_for_ca`: `caa^2 ≡ caaaa (mod γ_7)` (applying `exp4_comm_sq_eq_triple_abstract` to `(a, ca)`!).
  4. `exp4_caaaa_eq_one_mod_lcs6`: `caaaa ≡ 1 (mod γ_7)`.
  5. **`exp4_cca_a_eq_one_mod_lcs6`**: `[cca, a] ≡ 1 (mod γ_7)` (`x1 = 1`, from `R1+R2` + (4)!).
  6. **`exp4_ccb_b_eq_one_mod_lcs6`**: `[ccb, b] ≡ 1 (mod γ_7)` (`a ↔ b` symmetry!).
  7. `exp4_cab_sq_eq_one_mod_lcs6`: `cab^2 ≡ 1 (mod γ_7)` (from `[a^2, b^2]^2 = 1`!).
  8. **`exp4_cca_b_eq_one_mod_lcs6`**: `[cca, b] ≡ 1 (mod γ_7)` (`x2 = 1`, from `[ca^2, b] = [caaa, b]`!).
  9. **`exp4_caab_b_eq_one_mod_lcs6`**: `[caab, b] ≡ 1 (mod γ_7)` (`x3 = 1`, from `R3` + (6) + (8)!).
  10. **`exp4_caab_a_eq_one_mod_lcs6`**: `[caab, a] ≡ 1 (mod γ_7)` (from `hall_witt` on `(ca, c, a)` and `(caa, a, b)`!).

  Consequence: **ALL 4 generators of `γ_6 / γ_7` vanish** in any 2-generator exponent-4 group!
-/
import CoreGroup
import Exp4
import SanovNilpotent
import SanovLCS
import SanovLCSGen
import Exp4Engel
import Exp4Class3
import Exp4Class4
import Exp4Class5Rels
import Exp4Class5HW
import Exp4Class5R2R3

namespace BurnsideFiniteness

section Class6Vanishing
variable {G : Type u} [Exp4Group G]

/-- In ANY exponent-4 group, the commutator of any two involutions has order dividing 2. -/
theorem exp4_involution_comm_sq_eq_one {u v : G} (hu : u * u = 1) (hv : v * v = 1) :
    comm u v * comm u v = 1 := by
  have hui : u⁻¹ = u := (inv_eq_of_mul_eq_one hu).symm
  have hvi : v⁻¹ = v := (inv_eq_of_mul_eq_one hv).symm
  have hc : comm u v = (u * v) * (u * v) := by
    unfold comm; rw [hui, hvi]; simp only [mul_assoc]
  rw [hc]
  exact exp4_sq_sq (u * v)

private theorem quot_sq_one_lcs5 {z : G} (hz : (lcs G 5).carrier z) :
    quotMk (lcs_normal 6) z * quotMk (lcs_normal 6) z = 1 := by
  have hm : (lcs G 6).carrier (1⁻¹ * (z * z)) := by
    rw [inv_one, one_mul]; exact exp4_lcs_sq_mem_next 5 (by decide) z hz
  exact ((quotMk_eq_iff (lcs_normal 6) _ _).mpr hm).symm

private theorem quot_self_inv_lcs5 {z : G} (hz : (lcs G 5).carrier z) :
    (quotMk (lcs_normal 6) z)⁻¹ = quotMk (lcs_normal 6) z :=
  (inv_eq_of_mul_eq_one (quot_sq_one_lcs5 hz)).symm

private theorem quot_comm_lcs6 {i j : Nat} (hi : 6 ≤ i + j + 1) {u v : G}
    (hu : (lcs G i).carrier u) (hv : (lcs G j).carrier v) :
    quotMk (lcs_normal 6) u * quotMk (lcs_normal 6) v =
      quotMk (lcs_normal 6) v * quotMk (lcs_normal 6) u := by
  change quotMk (lcs_normal 6) (u * v) = quotMk (lcs_normal 6) (v * u)
  rw [quotMk_eq_iff]
  have hswap : (u * v)⁻¹ * (v * u) = comm v⁻¹ u⁻¹ := by
    unfold comm; rw [mul_inv_rev, inv_inv, inv_inv]; simp only [mul_assoc]
  rw [hswap]
  exact lcs_le_of_le (by omega)
    (lcs_comm_lcs_mem j i v⁻¹ u⁻¹ ((lcs G j).inv_mem hv) ((lcs G i).inv_mem hu))

private theorem quot_comm_mul_eq_one_lcs6 {u v : G}
    (heq : quotMk (lcs_normal 5) u = quotMk (lcs_normal 5) v)
    (hu : (lcs G 4).carrier u) (g : G) :
    quotMk (lcs_normal 6) (comm u g) = quotMk (lcs_normal 6) (comm v g) := by
  have hm : (lcs G 5).carrier (u⁻¹ * v) :=
    (quotMk_eq_iff (lcs_normal 5) u v).mp heq
  let n := u⁻¹ * v
  have hv_eq : v = u * n := by
    change v = u * (u⁻¹ * v); rw [← mul_assoc, mul_right_inv, one_mul]
  rw [hv_eq, lcs_comm_mul_left_mod 4 g hu (lcs_antitone 4 n hm)]
  have hn1 : quotMk (lcs_normal 6) (comm n g) = 1 := by
    have hm' : (lcs G 6).carrier (1⁻¹ * comm n g) := by
      rw [inv_one, one_mul]; exact lcs_comm_mem 5 hm g
    exact ((quotMk_eq_iff (lcs_normal 6) _ _).mpr hm').symm
  rw [hn1, mul_one]

/-- Helper: `comm (u * u) g ≡ comm u g * comm u g (mod γ_7)` for `u ∈ γ_3`. -/
private theorem comm_sq_left_mod_lcs6 {u : G} (hu : (lcs G 2).carrier u) (g : G) :
    quotMk (lcs_normal 6) (comm (u * u) g) =
      quotMk (lcs_normal 6) (comm u g) * quotMk (lcs_normal 6) (comm u g) := by
  let N := lcs G 6
  have hN : IsNormalSubgrp N := lcs_normal 6
  let π : G → QuotG N hN := quotMk hN
  rw [comm_mul_left u u g]
  change π (conj u (comm u g)) * π (comm u g) = π (comm u g) * π (comm u g)
  have hug : (lcs G 3).carrier (comm u g) := lcs_comm_mem 2 hu g
  have hconj : π (conj u (comm u g)) = π (comm u g) := by
    symm
    change π (comm u g) = π (conj u (comm u g))
    rw [quotMk_eq_iff]
    have heq : (comm u g)⁻¹ * conj u (comm u g) = comm (comm u g)⁻¹ u := by
      unfold conj comm; rw [inv_inv]; simp only [mul_assoc]
    rw [heq]
    exact lcs_le_of_le (by decide)
      (lcs_comm_lcs_mem 3 2 (comm u g)⁻¹ u ((lcs G 3).inv_mem hug) hu)
  rw [hconj]

/-- **1. `exp4_caa_sq_eq_one_mod_lcs6`**: `caa^2 ≡ 1 (mod γ_7)` from `(a^2 * c)^4 = 1`! -/
theorem exp4_caa_sq_eq_one_mod_lcs6 (a b : G) :
    let c := comm b a
    let ca := comm c a
    let caa := comm ca a
    quotMk (lcs_normal 6) (caa * caa) = 1 := by
  let N := lcs G 6
  have hN : IsNormalSubgrp N := lcs_normal 6
  let π : G → QuotG N hN := quotMk hN
  let c := comm b a
  let ca := comm c a
  let caa := comm ca a
  let x := a * a
  let d := comm c x
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hca_lcs2 : (lcs G 2).carrier ca := lcs_comm_mem 1 hc_lcs1 a
  have hcaa_lcs3 : (lcs G 3).carrier caa := lcs_comm_mem 2 hca_lcs2 a
  have hd_lcs3 : (lcs G 3).carrier d := exp4_comm_asq_mem_add2 1 (by decide) hc_lcs1 a
  have hx_inv : x⁻¹ = x := (inv_eq_of_mul_eq_one (exp4_sq_sq a)).symm
  -- Step 1: (x * c)^2 = d⁻¹ * c^2, so 1 = (x * c)^4 = (d⁻¹)^2 * c^4 = (d^2)⁻¹ mod γ_7
  have hxc_sq : (x * c) * (x * c) = d⁻¹ * (c * c) := by
    have hconj : x * c * x = d⁻¹ * c := by
      have hd_inv : d⁻¹ = comm x c := comm_inv_swap c x
      rw [hd_inv]
      unfold comm
      rw [hx_inv]
      calc x * c * x
          = x * c * x * (c⁻¹ * c) := by rw [mul_left_inv, mul_one]
        _ = x * c * x * c⁻¹ * c := by simp only [mul_assoc]
    calc (x * c) * (x * c)
        = (x * c * x) * c := by simp only [mul_assoc]
      _ = (d⁻¹ * c) * c := by rw [hconj]
      _ = d⁻¹ * (c * c) := mul_assoc _ _ _
  have hc2_lcs3 : (lcs G 3).carrier (c * c) := exp4_lcs_sq_mem_add2 1 (by decide) c hc_lcs1
  have hd_c2 : π d⁻¹ * π (c * c) = π (c * c) * π d⁻¹ :=
    quot_comm_lcs6 (by decide) ((lcs G 3).inv_mem hd_lcs3) hc2_lcs3
  have hd2_inv : π (d⁻¹ * d⁻¹) = 1 := by
    have h4 : π (((x * c) * (x * c)) * ((x * c) * (x * c))) = 1 := by
      rw [exp4_sq_sq (x * c)]; rfl
    rw [hxc_sq] at h4
    change (π d⁻¹ * π (c * c)) * (π d⁻¹ * π (c * c)) = 1 at h4
    have hsimp : (π d⁻¹ * π (c * c)) * (π d⁻¹ * π (c * c)) = π (d⁻¹ * d⁻¹) := by
      calc (π d⁻¹ * π (c * c)) * (π d⁻¹ * π (c * c))
          = π d⁻¹ * (π (c * c) * π d⁻¹) * π (c * c) := by simp only [mul_assoc]
        _ = π d⁻¹ * (π d⁻¹ * π (c * c)) * π (c * c) := by rw [← hd_c2]
        _ = (π d⁻¹ * π d⁻¹) * (π (c * c) * π (c * c)) := by simp only [mul_assoc]
        _ = (π d⁻¹ * π d⁻¹) * π ((c * c) * (c * c)) := rfl
        _ = (π d⁻¹ * π d⁻¹) * 1 := by rw [exp4_sq_sq c]; rfl
        _ = π (d⁻¹ * d⁻¹) := mul_one _
    exact hsimp.symm.trans h4
  have hd2_one : π (d * d) = 1 := by
    have heq : (π d * π d)⁻¹ = π (d⁻¹ * d⁻¹) := by
      rw [mul_inv_rev]
      have hd_comm : (π d)⁻¹ * (π d)⁻¹ = π (d⁻¹ * d⁻¹) := rfl
      exact hd_comm
    have h := congrArg Inv.inv hd2_inv
    rw [← heq, inv_inv, inv_one] at h
    exact h
  -- Step 2: d = ca * (conj a ca) = (caa⁻¹ * ca^2) mod γ_7, so d^2 = (caa^2)⁻¹ mod γ_7
  have hd_eq : π d = π caa⁻¹ * π (ca * ca) := by
    change π (comm c (a * a)) = _
    rw [comm_mul_right c a a]
    change π ca * π (conj a ca) = π caa⁻¹ * π (ca * ca)
    have hconj : conj a ca = caa⁻¹ * ca := by
      have : caa⁻¹ = comm a ca := comm_inv_swap ca a
      rw [this]; unfold conj comm; simp only [mul_assoc, mul_left_inv, mul_one]
    rw [hconj]
    change π ca * (π caa⁻¹ * π ca) = π caa⁻¹ * (π ca * π ca)
    have hswap : π ca * π caa⁻¹ = π caa⁻¹ * π ca :=
      quot_comm_lcs6 (by decide) hca_lcs2 ((lcs G 3).inv_mem hcaa_lcs3)
    rw [← mul_assoc, hswap, mul_assoc]
  have hca2_lcs4 : (lcs G 4).carrier (ca * ca) := exp4_lcs_sq_mem_add2 2 (by decide) ca hca_lcs2
  have hca2_sq : π (ca * ca) * π (ca * ca) = 1 := by
    have hm : N.carrier (1⁻¹ * ((ca * ca) * (ca * ca))) := by
      rw [inv_one, one_mul]; exact exp4_lcs_sq_mem_add2 4 (by decide) _ hca2_lcs4
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  have hca2_caa : π (ca * ca) * π caa⁻¹ = π caa⁻¹ * π (ca * ca) :=
    quot_comm_lcs6 (by decide) hca2_lcs4 ((lcs G 3).inv_mem hcaa_lcs3)
  have hd2_eq_caa2 : π (d * d) = (π (caa * caa))⁻¹ := by
    change π d * π d = _
    rw [hd_eq]
    calc (π caa⁻¹ * π (ca * ca)) * (π caa⁻¹ * π (ca * ca))
        = π caa⁻¹ * (π (ca * ca) * π caa⁻¹) * π (ca * ca) := by simp only [mul_assoc]
      _ = π caa⁻¹ * (π caa⁻¹ * π (ca * ca)) * π (ca * ca) := by rw [hca2_caa]
      _ = (π caa⁻¹ * π caa⁻¹) * (π (ca * ca) * π (ca * ca)) := by simp only [mul_assoc]
      _ = π caa⁻¹ * π caa⁻¹ := by rw [hca2_sq, mul_one]
      _ = (π caa * π caa)⁻¹ := by rw [mul_inv_rev]; rfl
  have h := congrArg Inv.inv (hd2_eq_caa2.symm.trans hd2_one)
  rw [inv_inv, inv_one] at h
  exact h

/-- **2. `exp4_caa_sq_eq_caaaa_mod_lcs6`**: `caa^2 ≡ caaaa (mod γ_7)` via `exp4_comm_sq_eq_triple_abstract` on `(a, ca)`! -/
theorem exp4_caa_sq_eq_caaaa_mod_lcs6 (a b : G) :
    let c := comm b a
    let ca := comm c a
    let caa := comm ca a
    let caaa := comm caa a
    quotMk (lcs_normal 6) (caa * caa) =
      quotMk (lcs_normal 6) (comm caaa a) := by
  let N := lcs G 6
  have hN : IsNormalSubgrp N := lcs_normal 6
  let π : G → QuotG N hN := quotMk hN
  let c := comm b a
  let ca := comm c a
  let caa := comm ca a
  let caaa := comm caa a
  let caaaa := comm caaa a
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hca_lcs2 : (lcs G 2).carrier ca := lcs_comm_mem 1 hc_lcs1 a
  have hcaa_lcs3 : (lcs G 3).carrier caa := lcs_comm_mem 2 hca_lcs2 a
  have hcaaa_lcs4 : (lcs G 4).carrier caaa := lcs_comm_mem 3 hcaa_lcs3 a
  have hcaaaa_lcs5 : (lcs G 5).carrier caaaa := lcs_comm_mem 4 hcaaa_lcs4 a
  have hca2_lcs4 : (lcs G 4).carrier (ca * ca) := exp4_lcs_sq_mem_add2 2 (by decide) ca hca_lcs2
  have hca2_a_lcs5 : (lcs G 5).carrier (comm (ca * ca) a) := lcs_comm_mem 4 hca2_lcs4 a
  have hcaa_ca_1 : π (comm caa ca) = 1 := by
    have hm : N.carrier (1⁻¹ * comm caa ca) := by
      rw [inv_one, one_mul]
      exact lcs_le_of_le (by decide) (lcs_comm_lcs_mem 3 2 caa ca hcaa_lcs3 hca_lcs2)
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  have hsq_lcs4 : ∀ (z : G), (lcs G 4).carrier z → π z * π z = 1 := by
    intro z hz
    have hm : N.carrier (1⁻¹ * (z * z)) := by
      rw [inv_one, one_mul]; exact exp4_lcs_sq_mem_add2 4 (by decide) z hz
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  exact exp4_comm_sq_eq_triple_abstract (a := π a) (c := π ca)
    (by change π (comm caa ca) * π ca = π ca * π (comm caa ca); rw [hcaa_ca_1, one_mul, mul_one])
    (by change π (comm caa ca) * π caa = π caa * π (comm caa ca); rw [hcaa_ca_1, one_mul, mul_one])
    (by change π (comm caa ca) * π caaa = π caaa * π (comm caa ca); rw [hcaa_ca_1, one_mul, mul_one])
    (by change π (comm caa ca) * π caaaa = π caaaa * π (comm caa ca); rw [hcaa_ca_1, one_mul, mul_one])
    (by change π (comm caa ca) * π (comm caa ca) = 1; rw [hcaa_ca_1, mul_one])
    (lcs_quot_central 5 hcaaaa_lcs5 a).symm
    (lcs_quot_central 5 hcaaaa_lcs5 ca).symm
    (lcs_quot_central 5 hcaaaa_lcs5 caa).symm
    (lcs_quot_central 5 hcaaaa_lcs5 caaa).symm
    (quot_sq_one_lcs5 hcaaaa_lcs5)
    (quot_comm_lcs6 (by decide) hcaaa_lcs4 hca_lcs2)
    (quot_comm_lcs6 (by decide) hcaaa_lcs4 hcaa_lcs3)
    (hsq_lcs4 caaa hcaaa_lcs4)
    (quot_comm_lcs6 (by decide) hca2_lcs4 hcaa_lcs3)
    (quot_comm_lcs6 (by decide) hca2_lcs4 hcaaa_lcs4)
    (quot_comm_lcs6 (by decide) hca2_lcs4 hcaaaa_lcs5)
    (lcs_quot_central 5 hca2_a_lcs5 a).symm
    (lcs_quot_central 5 hca2_a_lcs5 (ca * ca)).symm
    (quot_sq_one_lcs5 hca2_a_lcs5)

/-- **3. `exp4_caaaa_eq_one_mod_lcs6`**: `caaaa ≡ 1 (mod γ_7)`! -/
theorem exp4_caaaa_eq_one_mod_lcs6 (a b : G) :
    let c := comm b a
    let ca := comm c a
    quotMk (lcs_normal 6) (comm (comm (comm ca a) a) a) = 1 :=
  (exp4_caa_sq_eq_caaaa_mod_lcs6 a b).symm.trans (exp4_caa_sq_eq_one_mod_lcs6 a b)

/-- **4. `exp4_cca_a_eq_one_mod_lcs6`**: `[cca, a] ≡ 1 (mod γ_7)` (`x1 = 1`!)! -/
theorem exp4_cca_a_eq_one_mod_lcs6 (a b : G) :
    let c := comm b a
    let ca := comm c a
    quotMk (lcs_normal 6) (comm (comm ca c) a) = 1 := by
  let c := comm b a
  let ca := comm c a
  have hcaaa_lcs4 : (lcs G 4).carrier (comm (comm ca a) a) :=
    lcs_comm_mem 3 (lcs_comm_mem 2 (lcs_comm_mem 1 (lcs_comm_mem 0 trivial a) a) a) a
  have hstep := quot_comm_mul_eq_one_lcs6 (exp4_caaa_eq_cca_mod_lcs5 a b) hcaaa_lcs4 a
  exact hstep.symm.trans (exp4_caaaa_eq_one_mod_lcs6 a b)

/-- **5. `exp4_ccb_b_eq_one_mod_lcs6`**: `[ccb, b] ≡ 1 (mod γ_7)` (`a ↔ b` symmetry!)! -/
theorem exp4_ccb_b_eq_one_mod_lcs6 (a b : G) :
    let c := comm b a
    let cb := comm c b
    quotMk (lcs_normal 6) (comm (comm cb c) b) = 1 := by
  have hswap := exp4_cca_a_eq_one_mod_lcs6 b a
  let c := comm b a
  let cb := comm c b
  let c' := comm a b
  let cb' := comm c' b
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hcb_lcs2 : (lcs G 2).carrier cb := lcs_comm_mem 1 hc_lcs1 b
  have hccb_lcs4 : (lcs G 4).carrier (comm cb c) := lcs_comm_lcs_mem 2 1 cb c hcb_lcs2 hc_lcs1
  have h1 : quotMk (lcs_normal 2) c' = (quotMk (lcs_normal 2) c)⁻¹ := by
    change quotMk (lcs_normal 2) c' = quotMk (lcs_normal 2) c⁻¹
    rw [comm_inv_swap b a]
  -- ccb' ≡ ccb (mod γ_6) since c' = c⁻¹ => cb' = cb⁻¹ => [cb', c'] = [cb, c]
  have hcb'_eq : quotMk (lcs_normal 3) cb' = (quotMk (lcs_normal 3) cb)⁻¹ := by
    have hm : (lcs G 2).carrier (c⁻¹⁻¹ * c') := (quotMk_eq_iff (lcs_normal 2) c⁻¹ c').mp h1.symm
    let n := c⁻¹⁻¹ * c'
    have hc'_eq : c' = c⁻¹ * n := by
      change c' = c⁻¹ * (c⁻¹⁻¹ * c'); rw [← mul_assoc, mul_right_inv, one_mul]
    change quotMk (lcs_normal 3) (comm c' b) = _
    rw [hc'_eq, lcs_comm_mul_left_mod 1 b ((lcs G 1).inv_mem hc_lcs1) (lcs_antitone 1 n hm)]
    have hn1 : quotMk (lcs_normal 3) (comm n b) = 1 := by
      have hm' : (lcs G 3).carrier (1⁻¹ * comm n b) := by
        rw [inv_one, one_mul]; exact lcs_comm_mem 2 hm b
      exact ((quotMk_eq_iff (lcs_normal 3) _ _).mpr hm').symm
    rw [hn1, mul_one, lcs_comm_inv_left_mod 1 b hc_lcs1]
  have hccb'_eq : quotMk (lcs_normal 5) (comm cb' c') = quotMk (lcs_normal 5) (comm cb c) := by
    have hcb'_mem : (lcs G 2).carrier cb' := lcs_comm_mem 1 (lcs_comm_mem 0 trivial b) b
    have hdiff_cb : (lcs G 3).carrier (cb⁻¹⁻¹ * cb') :=
      (quotMk_eq_iff (lcs_normal 3) cb⁻¹ cb').mp hcb'_eq.symm
    let n1 := cb⁻¹⁻¹ * cb'
    have hcb_eq : cb' = cb⁻¹ * n1 := by
      change cb' = cb⁻¹ * (cb⁻¹⁻¹ * cb'); rw [← mul_assoc, mul_right_inv, one_mul]
    have hstep1 : quotMk (lcs_normal 5) (comm cb' c') =
        (quotMk (lcs_normal 5) (comm cb c'))⁻¹ := by
      rw [hcb_eq, comm_mul_left cb⁻¹ n1 c']
      change quotMk (lcs_normal 5) (conj cb⁻¹ (comm n1 c')) *
          quotMk (lcs_normal 5) (comm cb⁻¹ c') = _
      have hn1_1 : quotMk (lcs_normal 5) (conj cb⁻¹ (comm n1 c')) = 1 := by
        have hm' : (lcs G 5).carrier (1⁻¹ * conj cb⁻¹ (comm n1 c')) := by
          rw [inv_one, one_mul]
          exact lcs_normal 5 cb⁻¹ _ (lcs_comm_lcs_mem 3 1 n1 c' hdiff_cb (lcs_comm_mem 0 trivial b))
        exact ((quotMk_eq_iff (lcs_normal 5) _ _).mpr hm').symm
      rw [hn1_1, one_mul]
      have hmul : comm (cb * cb⁻¹) c' = 1 := by rw [mul_right_inv, comm_one_left]
      have h0 : quotMk (lcs_normal 5) (conj cb (comm cb⁻¹ c')) *
          quotMk (lcs_normal 5) (comm cb c') = 1 := by
        have h := congrArg (quotMk (lcs_normal 5)) hmul
        rw [comm_mul_left cb cb⁻¹ c'] at h; exact h
      have hconj : quotMk (lcs_normal 5) (conj cb (comm cb⁻¹ c')) =
          quotMk (lcs_normal 5) (comm cb⁻¹ c') := by
        symm
        exact (quotMk_eq_iff (lcs_normal 5) _ _).mpr
          (lcs_conj_eq_mod 4 (lcs_comm_lcs_mem 2 1 cb⁻¹ c'
            ((lcs G 2).inv_mem hcb_lcs2) (lcs_comm_mem 0 trivial b)))
      rw [hconj] at h0
      exact eq_inv_of_mul_eq_one h0
    have hstep2 : quotMk (lcs_normal 5) (comm cb c') =
        (quotMk (lcs_normal 5) (comm cb c))⁻¹ := by
      have hdiff_c : (lcs G 2).carrier (c⁻¹⁻¹ * c') :=
        (quotMk_eq_iff (lcs_normal 2) c⁻¹ c').mp h1.symm
      let n2 := c⁻¹⁻¹ * c'
      have hc'_eq : c' = c⁻¹ * n2 := by
        change c' = c⁻¹ * (c⁻¹⁻¹ * c'); rw [← mul_assoc, mul_right_inv, one_mul]
      rw [hc'_eq, comm_mul_right cb c⁻¹ n2]
      change quotMk (lcs_normal 5) (comm cb c⁻¹) *
          quotMk (lcs_normal 5) (conj c⁻¹ (comm cb n2)) = _
      have hn2_1 : quotMk (lcs_normal 5) (conj c⁻¹ (comm cb n2)) = 1 := by
        have hm' : (lcs G 5).carrier (1⁻¹ * conj c⁻¹ (comm cb n2)) := by
          rw [inv_one, one_mul]
          exact lcs_normal 5 c⁻¹ _ (lcs_comm_lcs_mem 2 2 cb n2 hcb_lcs2 hdiff_c)
        exact ((quotMk_eq_iff (lcs_normal 5) _ _).mpr hm').symm
      rw [hn2_1, mul_one]
      have hmul : comm cb (c * c⁻¹) = 1 := by rw [mul_right_inv, comm_one_right]
      have h0 : quotMk (lcs_normal 5) (comm cb c) *
          quotMk (lcs_normal 5) (conj c (comm cb c⁻¹)) = 1 := by
        have h := congrArg (quotMk (lcs_normal 5)) hmul
        rw [comm_mul_right cb c c⁻¹] at h; exact h
      have hconj : quotMk (lcs_normal 5) (conj c (comm cb c⁻¹)) =
          quotMk (lcs_normal 5) (comm cb c⁻¹) := by
        symm
        exact (quotMk_eq_iff (lcs_normal 5) _ _).mpr
          (lcs_conj_eq_mod 4 (lcs_comm_lcs_mem 2 1 cb c⁻¹
            hcb_lcs2 ((lcs G 1).inv_mem hc_lcs1)))
      rw [hconj] at h0
      exact inv_eq_of_mul_eq_one h0
    rw [hstep1, hstep2, inv_inv]
  have hstep := quot_comm_mul_eq_one_lcs6 hccb'_eq (lcs_comm_lcs_mem 2 1 cb' c'
    (lcs_comm_mem 1 (lcs_comm_mem 0 trivial b) b) (lcs_comm_mem 0 trivial b)) b
  exact hstep.symm.trans hswap

/-- **6. `exp4_cab_sq_eq_one_mod_lcs6`**: `cab^2 ≡ 1 (mod γ_7)` from `[a^2, b^2]^2 = 1`! -/
theorem exp4_cab_sq_eq_one_mod_lcs6 (a b : G) :
    let c := comm b a
    let ca := comm c a
    let cab := comm ca b
    quotMk (lcs_normal 6) (cab * cab) = 1 := by
  let N := lcs G 6
  have hN : IsNormalSubgrp N := lcs_normal 6
  let π : G → QuotG N hN := quotMk hN
  let c := comm b a
  let ca := comm c a
  let cab := comm ca b
  let x := comm (a * a) b
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hca_lcs2 : (lcs G 2).carrier ca := lcs_comm_mem 1 hc_lcs1 a
  have hcab_lcs3 : (lcs G 3).carrier cab := lcs_comm_mem 2 hca_lcs2 b
  have hd_lcs2 : (lcs G 2).carrier (comm b (a * a)) := exp4_comm_b_asq_mem_lcs2 a b
  have hx_lcs2 : (lcs G 2).carrier x := by
    change (lcs G 2).carrier (comm (a * a) b)
    rw [show comm (a * a) b = (comm b (a * a))⁻¹ from (comm_inv_swap _ _).symm]
    exact (lcs G 2).inv_mem hd_lcs2
  have hxb_lcs3 : (lcs G 3).carrier (comm x b) := lcs_comm_mem 2 hx_lcs2 b
  have hx2_lcs4 : (lcs G 4).carrier (x * x) := exp4_lcs_sq_mem_add2 2 (by decide) x hx_lcs2
  -- Step 1: [a^2, b^2]^2 = 1 exact in G!
  have h1 : π (comm (a * a) (b * b) * comm (a * a) (b * b)) = 1 := by
    rw [exp4_involution_comm_sq_eq_one (exp4_sq_sq a) (exp4_sq_sq b)]; rfl
  -- Step 2: [a^2, b^2] = [x, b]⁻¹ * x^2 mod γ_7
  have hcomm_eq : π (comm (a * a) (b * b)) = π (comm x b)⁻¹ * π (x * x) := by
    rw [comm_mul_right (a * a) b b]
    change π x * π (conj b x) = π (comm x b)⁻¹ * π (x * x)
    have hconj : conj b x = (comm x b)⁻¹ * x := by
      have : (comm x b)⁻¹ = comm b x := comm_inv_swap x b
      rw [this]; unfold conj comm; simp only [mul_assoc, mul_left_inv, mul_one]
    rw [hconj]
    change π x * (π (comm x b)⁻¹ * π x) = π (comm x b)⁻¹ * (π x * π x)
    have hswap : π x * π (comm x b)⁻¹ = π (comm x b)⁻¹ * π x :=
      quot_comm_lcs6 (by decide) hx_lcs2 ((lcs G 3).inv_mem hxb_lcs3)
    rw [← mul_assoc, hswap, mul_assoc]
  -- Step 3: square => (comm x b)^2 = 1 mod γ_7
  have hx2_sq : π (x * x) * π (x * x) = 1 := by
    have hm : N.carrier (1⁻¹ * ((x * x) * (x * x))) := by
      rw [inv_one, one_mul]; exact exp4_lcs_sq_mem_add2 4 (by decide) _ hx2_lcs4
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  have hx2_xb : π (x * x) * π (comm x b)⁻¹ = π (comm x b)⁻¹ * π (x * x) :=
    quot_comm_lcs6 (by decide) hx2_lcs4 ((lcs G 3).inv_mem hxb_lcs3)
  have hxb_sq_inv : (π (comm x b) * π (comm x b))⁻¹ = 1 := by
    change π (comm (a * a) (b * b)) * π (comm (a * a) (b * b)) = 1 at h1
    rw [hcomm_eq] at h1
    have hsimp : (π (comm x b)⁻¹ * π (x * x)) * (π (comm x b)⁻¹ * π (x * x)) =
        (π (comm x b) * π (comm x b))⁻¹ := by
      calc (π (comm x b)⁻¹ * π (x * x)) * (π (comm x b)⁻¹ * π (x * x))
          = π (comm x b)⁻¹ * (π (x * x) * π (comm x b)⁻¹) * π (x * x) := by simp only [mul_assoc]
        _ = π (comm x b)⁻¹ * (π (comm x b)⁻¹ * π (x * x)) * π (x * x) := by rw [hx2_xb]
        _ = (π (comm x b)⁻¹ * π (comm x b)⁻¹) * (π (x * x) * π (x * x)) := by simp only [mul_assoc]
        _ = π (comm x b)⁻¹ * π (comm x b)⁻¹ := by rw [hx2_sq, mul_one]
        _ = (π (comm x b) * π (comm x b))⁻¹ := by rw [mul_inv_rev]; rfl
    exact hsimp.symm.trans h1
  have hxb_sq : π (comm x b) * π (comm x b) = 1 := by
    have h := congrArg Inv.inv hxb_sq_inv
    rw [inv_inv, inv_one] at h; exact h
  -- Step 4: x ≡ ca⁻¹ (mod γ_4) => [x, b] ≡ cab⁻¹ (mod γ_5) => cab^2 ≡ [x, b]⁻² = 1 (mod γ_7)!
  have hx_eq : quotMk (lcs_normal 3) x = (quotMk (lcs_normal 3) ca)⁻¹ := by
    change quotMk (lcs_normal 3) (comm (a * a) b) = (quotMk (lcs_normal 3) ca)⁻¹
    rw [show comm (a * a) b = (comm b (a * a))⁻¹ from (comm_inv_swap _ _).symm]
    change (quotMk (lcs_normal 3) (comm b (a * a)))⁻¹ = (quotMk (lcs_normal 3) ca)⁻¹
    rw [exp4_b_asq_eq_ca_mod_lcs3 a b]
  have hdiff : (lcs G 3).carrier (ca⁻¹⁻¹ * x) :=
    (quotMk_eq_iff (lcs_normal 3) ca⁻¹ x).mp hx_eq.symm
  let n := ca⁻¹⁻¹ * x
  have hx_n : x = ca⁻¹ * n := by
    change x = ca⁻¹ * (ca⁻¹⁻¹ * x); rw [← mul_assoc, mul_right_inv, one_mul]
  have hxb_eq : quotMk (lcs_normal 4) (comm x b) = (quotMk (lcs_normal 4) cab)⁻¹ := by
    rw [hx_n, lcs_comm_mul_left_mod 2 b ((lcs G 2).inv_mem hca_lcs2) (lcs_antitone 2 n hdiff)]
    have hn1 : quotMk (lcs_normal 4) (comm n b) = 1 := by
      have hm' : (lcs G 4).carrier (1⁻¹ * comm n b) := by
        rw [inv_one, one_mul]; exact lcs_comm_mem 3 hdiff b
      exact ((quotMk_eq_iff (lcs_normal 4) _ _).mpr hm').symm
    rw [hn1, mul_one, lcs_comm_inv_left_mod 2 b hca_lcs2]
  have hdiff2 : (lcs G 4).carrier (cab⁻¹⁻¹ * comm x b) :=
    (quotMk_eq_iff (lcs_normal 4) cab⁻¹ (comm x b)).mp hxb_eq.symm
  let m := cab⁻¹⁻¹ * comm x b
  have hm_eq : comm x b = cab⁻¹ * m := by
    change comm x b = cab⁻¹ * (cab⁻¹⁻¹ * comm x b); rw [← mul_assoc, mul_right_inv, one_mul]
  have hm_sq : π m * π m = 1 := by
    have hm' : N.carrier (1⁻¹ * (m * m)) := by
      rw [inv_one, one_mul]; exact exp4_lcs_sq_mem_add2 4 (by decide) m hdiff2
    exact ((quotMk_eq_iff hN _ _).mpr hm').symm
  have hm_cab : π m * π cab⁻¹ = π cab⁻¹ * π m :=
    quot_comm_lcs6 (by decide) hdiff2 ((lcs G 3).inv_mem hcab_lcs3)
  have hcab_inv_sq : (π cab * π cab)⁻¹ = 1 := by
    have heq : π (comm x b) * π (comm x b) = (π cab * π cab)⁻¹ := by
      rw [hm_eq]
      change (π cab⁻¹ * π m) * (π cab⁻¹ * π m) = (π cab * π cab)⁻¹
      calc (π cab⁻¹ * π m) * (π cab⁻¹ * π m)
          = π cab⁻¹ * (π m * π cab⁻¹) * π m := by simp only [mul_assoc]
        _ = π cab⁻¹ * (π cab⁻¹ * π m) * π m := by rw [hm_cab]
        _ = (π cab⁻¹ * π cab⁻¹) * (π m * π m) := by simp only [mul_assoc]
        _ = π cab⁻¹ * π cab⁻¹ := by rw [hm_sq, mul_one]
        _ = (π cab * π cab)⁻¹ := by rw [mul_inv_rev]; rfl
    exact heq.symm.trans hxb_sq
  have h := congrArg Inv.inv hcab_inv_sq
  rw [inv_inv, inv_one] at h; exact h

/-- **7. `exp4_cca_b_eq_one_mod_lcs6`**: `[cca, b] ≡ 1 (mod γ_7)` (`x2 = 1`!)! -/
theorem exp4_cca_b_eq_one_mod_lcs6 (a b : G) :
    let c := comm b a
    let ca := comm c a
    quotMk (lcs_normal 6) (comm (comm ca c) b) = 1 := by
  let c := comm b a
  let ca := comm c a
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hca_lcs2 : (lcs G 2).carrier ca := lcs_comm_mem 1 hc_lcs1 a
  have hca2_lcs4 : (lcs G 4).carrier (ca * ca) := exp4_lcs_sq_mem_add2 2 (by decide) ca hca_lcs2
  have h1 : quotMk (lcs_normal 5) (ca * ca) = quotMk (lcs_normal 5) (comm ca c) :=
    (exp4_ca_sq_eq_caaa_mod_lcs5 a b).trans (exp4_caaa_eq_cca_mod_lcs5 a b)
  have hstep := quot_comm_mul_eq_one_lcs6 h1 hca2_lcs4 b
  exact hstep.symm.trans ((comm_sq_left_mod_lcs6 hca_lcs2 b).trans (exp4_cab_sq_eq_one_mod_lcs6 a b))

/-- **8. `exp4_caab_b_eq_one_mod_lcs6`**: `[caab, b] ≡ 1 (mod γ_7)` (`x3 = 1`!)! -/
theorem exp4_caab_b_eq_one_mod_lcs6 (a b : G) :
    let c := comm b a
    let ca := comm c a
    quotMk (lcs_normal 6) (comm (comm (comm ca a) b) b) = 1 := by
  let c := comm b a
  let ca := comm c a
  let cb := comm c b
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hca_lcs2 : (lcs G 2).carrier ca := lcs_comm_mem 1 hc_lcs1 a
  have hcb_lcs2 : (lcs G 2).carrier cb := lcs_comm_mem 1 hc_lcs1 b
  have hcaab_lcs4 : (lcs G 4).carrier (comm (comm ca a) b) :=
    lcs_comm_mem 3 (lcs_comm_mem 2 hca_lcs2 a) b
  have hcca_lcs4 : (lcs G 4).carrier (comm ca c) := lcs_comm_lcs_mem 2 1 ca c hca_lcs2 hc_lcs1
  have hccb_lcs4 : (lcs G 4).carrier (comm cb c) := lcs_comm_lcs_mem 2 1 cb c hcb_lcs2 hc_lcs1
  have hstep := quot_comm_mul_eq_one_lcs6 (exp4_ccb_eq_caab_cca_mod_lcs5 a b) hccb_lcs4 b
  have hsplit : quotMk (lcs_normal 6) (comm (comm (comm ca a) b * comm ca c) b) =
      quotMk (lcs_normal 6) (comm (comm (comm ca a) b) b) *
      quotMk (lcs_normal 6) (comm (comm ca c) b) :=
    lcs_comm_mul_left_mod 4 b hcaab_lcs4 hcca_lcs4
  have heq : quotMk (lcs_normal 6) (comm (comm (comm ca a) b) b) * 1 = 1 := by
    calc quotMk (lcs_normal 6) (comm (comm (comm ca a) b) b) * 1
        = quotMk (lcs_normal 6) (comm (comm (comm ca a) b) b) *
          quotMk (lcs_normal 6) (comm (comm ca c) b) := by rw [exp4_cca_b_eq_one_mod_lcs6 a b]
      _ = quotMk (lcs_normal 6) (comm (comm (comm ca a) b * comm ca c) b) := hsplit.symm
      _ = quotMk (lcs_normal 6) (comm (comm cb c) b) := hstep.symm
      _ = 1 := exp4_ccb_b_eq_one_mod_lcs6 a b
  simpa only [mul_one] using heq

/-- Helper: `comm (comm ca c) a ≡ comm (comm ca a) c (mod γ_7)` via `hall_witt (ca, c, a)`. -/
private theorem exp4_cca_a_eq_caa_c_mod_lcs6 (a b : G) :
    let c := comm b a
    let ca := comm c a
    quotMk (lcs_normal 6) (comm (comm ca c) a) =
      quotMk (lcs_normal 6) (comm (comm ca a) c) := by
  let N := lcs G 6
  have hN : IsNormalSubgrp N := lcs_normal 6
  let π : G → QuotG N hN := quotMk hN
  let c := comm b a
  let ca := comm c a
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hca_lcs2 : (lcs G 2).carrier ca := lcs_comm_mem 1 hc_lcs1 a
  have hcaa_lcs3 : (lcs G 3).carrier (comm ca a) := lcs_comm_mem 2 hca_lcs2 a
  have hcca_lcs4 : (lcs G 4).carrier (comm ca c) := lcs_comm_lcs_mem 2 1 ca c hca_lcs2 hc_lcs1
  have hconj5 : ∀ (z : G), (lcs G 5).carrier z → ∀ g : G, π (conj g z) = π z := by
    intro z hz g; symm; exact (quotMk_eq_iff hN _ _).mpr (lcs_conj_eq_mod 5 hz)
  have hw_π : π (conj ca (comm a (comm ca⁻¹ c))) *
      π (conj c (comm ca (comm c⁻¹ a))) *
      π (conj a (comm c (comm a⁻¹ ca))) = 1 :=
    congrArg π (hall_witt ca c a)
  -- Term 1: [a, [ca⁻¹, c]] ≡ [cca, a] (mod γ_7)
  have ht1 : π (conj ca (comm a (comm ca⁻¹ c))) = π (comm (comm ca c) a) := by
    have hmem : (lcs G 5).carrier (comm a (comm ca⁻¹ c)) :=
      lcs_comm_lcs_mem 0 4 a (comm ca⁻¹ c) trivial
        (lcs_comm_lcs_mem 2 1 ca⁻¹ c ((lcs G 2).inv_mem hca_lcs2) hc_lcs1)
    rw [hconj5 _ hmem ca]
    have h1 : quotMk (lcs_normal 5) (comm ca⁻¹ c) = (quotMk (lcs_normal 5) (comm ca c))⁻¹ := by
      have hmul : comm (ca * ca⁻¹) c = 1 := by rw [mul_right_inv, comm_one_left]
      have h0 : quotMk (lcs_normal 5) (conj ca (comm ca⁻¹ c)) *
          quotMk (lcs_normal 5) (comm ca c) = 1 := by
        have h := congrArg (quotMk (lcs_normal 5)) hmul
        rw [comm_mul_left ca ca⁻¹ c] at h; exact h
      have hconj : quotMk (lcs_normal 5) (conj ca (comm ca⁻¹ c)) =
          quotMk (lcs_normal 5) (comm ca⁻¹ c) := by
        symm
        exact (quotMk_eq_iff (lcs_normal 5) _ _).mpr
          (lcs_conj_eq_mod 4 (lcs_comm_lcs_mem 2 1 ca⁻¹ c ((lcs G 2).inv_mem hca_lcs2) hc_lcs1))
      rw [hconj] at h0
      exact eq_inv_of_mul_eq_one h0
    have hsw : comm a (comm ca⁻¹ c) = (comm (comm ca⁻¹ c) a)⁻¹ := (comm_inv_swap _ _).symm
    change π (comm a (comm ca⁻¹ c)) = π (comm (comm ca c) a)
    rw [hsw]
    have hdiff : (lcs G 5).carrier ((comm ca c)⁻¹⁻¹ * comm ca⁻¹ c) :=
      (quotMk_eq_iff (lcs_normal 5) (comm ca c)⁻¹ (comm ca⁻¹ c)).mp h1.symm
    let n := (comm ca c)⁻¹⁻¹ * comm ca⁻¹ c
    have heq_n : comm ca⁻¹ c = (comm ca c)⁻¹ * n := by
      change comm ca⁻¹ c = (comm ca c)⁻¹ * ((comm ca c)⁻¹⁻¹ * comm ca⁻¹ c)
      rw [← mul_assoc, mul_right_inv, one_mul]
    have hstep : π (comm (comm ca⁻¹ c) a) = (π (comm (comm ca c) a))⁻¹ := by
      rw [heq_n]
      dsimp only [π]
      rw [lcs_comm_mul_left_mod 4 a ((lcs G 4).inv_mem hcca_lcs4) (lcs_antitone 4 n hdiff)]
      have hn1 : quotMk (lcs_normal 6) (comm n a) = 1 := by
        have hm' : (lcs G 6).carrier (1⁻¹ * comm n a) := by
          rw [inv_one, one_mul]; exact lcs_comm_mem 5 hdiff a
        exact ((quotMk_eq_iff (lcs_normal 6) _ _).mpr hm').symm
      rw [hn1, mul_one, lcs_comm_inv_left_mod 4 a hcca_lcs4]
    change (π (comm (comm ca⁻¹ c) a))⁻¹ = _
    rw [hstep, inv_inv]
  -- Term 2: [ca, [c⁻¹, a]] ≡ [ca, ca⁻¹] = 1 (mod γ_7)
  have ht2 : π (conj c (comm ca (comm c⁻¹ a))) = 1 := by
    have hmem : (lcs G 5).carrier (comm ca (comm c⁻¹ a)) :=
      lcs_comm_lcs_mem 2 2 ca (comm c⁻¹ a) hca_lcs2 (lcs_comm_mem 1 ((lcs G 1).inv_mem hc_lcs1) a)
    rw [hconj5 _ hmem c]
    have h1 : quotMk (lcs_normal 3) (comm c⁻¹ a) = (quotMk (lcs_normal 3) ca)⁻¹ :=
      lcs_comm_inv_left_mod 1 a hc_lcs1
    have hdiff : (lcs G 3).carrier (ca⁻¹⁻¹ * comm c⁻¹ a) :=
      (quotMk_eq_iff (lcs_normal 3) ca⁻¹ (comm c⁻¹ a)).mp h1.symm
    let n := ca⁻¹⁻¹ * comm c⁻¹ a
    have heq_n : comm c⁻¹ a = ca⁻¹ * n := by
      change comm c⁻¹ a = ca⁻¹ * (ca⁻¹⁻¹ * comm c⁻¹ a)
      rw [← mul_assoc, mul_right_inv, one_mul]
    rw [heq_n, comm_mul_right ca ca⁻¹ n]
    change π (comm ca ca⁻¹) * π (conj ca⁻¹ (comm ca n)) = 1
    have hn1 : π (conj ca⁻¹ (comm ca n)) = 1 := by
      have hm' : N.carrier (1⁻¹ * conj ca⁻¹ (comm ca n)) := by
        rw [inv_one, one_mul]
        exact hN ca⁻¹ _ (lcs_le_of_le (by decide) (lcs_comm_lcs_mem 2 3 ca n hca_lcs2 hdiff))
      exact ((quotMk_eq_iff hN _ _).mpr hm').symm
    have hca_inv : comm ca ca⁻¹ = 1 := by
      unfold comm; rw [inv_inv, mul_right_inv, one_mul, mul_left_inv]
    rw [hn1, mul_one, hca_inv]; rfl
  -- Term 3: [c, [a⁻¹, ca]] ≡ [caa, c] (mod γ_7)
  have ht3 : π (conj a (comm c (comm a⁻¹ ca))) = π (comm (comm ca a) c) := by
    have hmem : (lcs G 5).carrier (comm c (comm a⁻¹ ca)) :=
      lcs_comm_lcs_mem 1 3 c (comm a⁻¹ ca) hc_lcs1 (lcs_comm_mem_left 2 a⁻¹ hca_lcs2)
    rw [hconj5 _ hmem a]
    have h1 : quotMk (lcs_normal 4) (comm a⁻¹ ca) = quotMk (lcs_normal 4) (comm ca a) := by
      rw [show comm a⁻¹ ca = (comm ca a⁻¹)⁻¹ from (comm_inv_swap _ _).symm]
      change (quotMk (lcs_normal 4) (comm ca a⁻¹))⁻¹ = _
      rw [lcs_comm_inv_right_mod 2 a hca_lcs2, inv_inv]
    have hdiff : (lcs G 4).carrier ((comm ca a)⁻¹ * comm a⁻¹ ca) :=
      (quotMk_eq_iff (lcs_normal 4) (comm ca a) (comm a⁻¹ ca)).mp h1.symm
    let n := (comm ca a)⁻¹ * comm a⁻¹ ca
    have heq_n : comm a⁻¹ ca = comm ca a * n := by
      change comm a⁻¹ ca = comm ca a * ((comm ca a)⁻¹ * comm a⁻¹ ca)
      rw [← mul_assoc, mul_right_inv, one_mul]
    rw [show comm c (comm a⁻¹ ca) = (comm (comm a⁻¹ ca) c)⁻¹ from (comm_inv_swap _ _).symm]
    have hlhs : π (comm (comm a⁻¹ ca) c) = π (comm (comm ca a) c) := by
      rw [heq_n, comm_mul_left (comm ca a) n c]
      change π (conj (comm ca a) (comm n c)) * π (comm (comm ca a) c) = _
      have hn1 : π (conj (comm ca a) (comm n c)) = 1 := by
        have hm' : N.carrier (1⁻¹ * conj (comm ca a) (comm n c)) := by
          rw [inv_one, one_mul]
          exact hN (comm ca a) _ (lcs_le_of_le (by decide) (lcs_comm_lcs_mem 4 1 n c hdiff hc_lcs1))
        exact ((quotMk_eq_iff hN _ _).mpr hm').symm
      rw [hn1, one_mul]
    change (π (comm (comm a⁻¹ ca) c))⁻¹ = _
    rw [hlhs]
    exact quot_self_inv_lcs5 (lcs_comm_lcs_mem 3 1 (comm ca a) c hcaa_lcs3 hc_lcs1)
  rw [ht1, ht2, ht3, mul_one] at hw_π
  exact (eq_inv_of_mul_eq_one hw_π).trans
    (quot_self_inv_lcs5 (lcs_comm_lcs_mem 3 1 (comm ca a) c hcaa_lcs3 hc_lcs1))

/-- **9. `exp4_caab_a_eq_one_mod_lcs6`**: `[caab, a] ≡ 1 (mod γ_7)` via `hall_witt (caa, a, b)`! -/
theorem exp4_caab_a_eq_one_mod_lcs6 (a b : G) :
    let c := comm b a
    let ca := comm c a
    quotMk (lcs_normal 6) (comm (comm (comm ca a) b) a) = 1 := by
  let N := lcs G 6
  have hN : IsNormalSubgrp N := lcs_normal 6
  let π : G → QuotG N hN := quotMk hN
  let c := comm b a
  let ca := comm c a
  let caa := comm ca a
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hca_lcs2 : (lcs G 2).carrier ca := lcs_comm_mem 1 hc_lcs1 a
  have hcaa_lcs3 : (lcs G 3).carrier caa := lcs_comm_mem 2 hca_lcs2 a
  have hcaaa_lcs4 : (lcs G 4).carrier (comm caa a) := lcs_comm_mem 3 hcaa_lcs3 a
  have hcaab_lcs4 : (lcs G 4).carrier (comm caa b) := lcs_comm_mem 3 hcaa_lcs3 b
  have hconj5 : ∀ (z : G), (lcs G 5).carrier z → ∀ g : G, π (conj g z) = π z := by
    intro z hz g; symm; exact (quotMk_eq_iff hN _ _).mpr (lcs_conj_eq_mod 5 hz)
  have hw_π : π (conj caa (comm b (comm caa⁻¹ a))) *
      π (conj a (comm caa (comm a⁻¹ b))) *
      π (conj b (comm a (comm b⁻¹ caa))) = 1 :=
    congrArg π (hall_witt caa a b)
  -- Term 1: [b, [caa⁻¹, a]] ≡ [caaa, b] ≡ [cca, b] = 1 (mod γ_7)
  have ht1 : π (conj caa (comm b (comm caa⁻¹ a))) = 1 := by
    have hmem : (lcs G 5).carrier (comm b (comm caa⁻¹ a)) :=
      lcs_comm_lcs_mem 0 4 b (comm caa⁻¹ a) trivial (lcs_comm_mem 3 ((lcs G 3).inv_mem hcaa_lcs3) a)
    rw [hconj5 _ hmem caa]
    have h1 : quotMk (lcs_normal 5) (comm caa⁻¹ a) = (quotMk (lcs_normal 5) (comm caa a))⁻¹ :=
      lcs_comm_inv_left_mod 3 a hcaa_lcs3
    have hdiff : (lcs G 5).carrier ((comm caa a)⁻¹⁻¹ * comm caa⁻¹ a) :=
      (quotMk_eq_iff (lcs_normal 5) (comm caa a)⁻¹ (comm caa⁻¹ a)).mp h1.symm
    let n := (comm caa a)⁻¹⁻¹ * comm caa⁻¹ a
    have heq_n : comm caa⁻¹ a = (comm caa a)⁻¹ * n := by
      change comm caa⁻¹ a = (comm caa a)⁻¹ * ((comm caa a)⁻¹⁻¹ * comm caa⁻¹ a)
      rw [← mul_assoc, mul_right_inv, one_mul]
    rw [show comm b (comm caa⁻¹ a) = (comm (comm caa⁻¹ a) b)⁻¹ from (comm_inv_swap _ _).symm]
    have hstep : π (comm (comm caa⁻¹ a) b) = (π (comm (comm caa a) b))⁻¹ := by
      rw [heq_n]
      dsimp only [π]
      rw [lcs_comm_mul_left_mod 4 b ((lcs G 4).inv_mem hcaaa_lcs4) (lcs_antitone 4 n hdiff)]
      have hn1 : quotMk (lcs_normal 6) (comm n b) = 1 := by
        have hm' : (lcs G 6).carrier (1⁻¹ * comm n b) := by
          rw [inv_one, one_mul]; exact lcs_comm_mem 5 hdiff b
        exact ((quotMk_eq_iff (lcs_normal 6) _ _).mpr hm').symm
      rw [hn1, mul_one, lcs_comm_inv_left_mod 4 b hcaaa_lcs4]
    have hcaaa_b : π (comm (comm caa a) b) = 1 :=
      (quot_comm_mul_eq_one_lcs6 (exp4_caaa_eq_cca_mod_lcs5 a b) hcaaa_lcs4 b).trans
        (exp4_cca_b_eq_one_mod_lcs6 a b)
    change (π (comm (comm caa⁻¹ a) b))⁻¹ = 1
    rw [hstep, inv_inv, hcaaa_b]
  -- Term 2: [caa, [a⁻¹, b]] ≡ [caa, c] ≡ [cca, a] = 1 (mod γ_7)
  have ht2 : π (conj a (comm caa (comm a⁻¹ b))) = 1 := by
    have hmem : (lcs G 5).carrier (comm caa (comm a⁻¹ b)) :=
      lcs_comm_lcs_mem 3 1 caa (comm a⁻¹ b) hcaa_lcs3 (lcs_comm_mem 0 trivial b)
    rw [hconj5 _ hmem a]
    have hdiff : (lcs G 2).carrier (c⁻¹ * comm a⁻¹ b) := by
      rw [comm_inv_left a b]; exact lcs_conj_eq_mod 1 hc_lcs1
    let n := c⁻¹ * comm a⁻¹ b
    have heq_n : comm a⁻¹ b = c * n := by
      change comm a⁻¹ b = c * (c⁻¹ * comm a⁻¹ b); rw [← mul_assoc, mul_right_inv, one_mul]
    rw [heq_n, comm_mul_right caa c n]
    change π (comm caa c) * π (conj c (comm caa n)) = 1
    have hn1 : π (conj c (comm caa n)) = 1 := by
      have hm' : N.carrier (1⁻¹ * conj c (comm caa n)) := by
        rw [inv_one, one_mul]
        exact hN c _ (lcs_le_of_le (by decide) (lcs_comm_lcs_mem 3 2 caa n hcaa_lcs3 hdiff))
      exact ((quotMk_eq_iff hN _ _).mpr hm').symm
    rw [hn1, mul_one]
    exact (exp4_cca_a_eq_caa_c_mod_lcs6 a b).symm.trans (exp4_cca_a_eq_one_mod_lcs6 a b)
  -- Term 3: [a, [b⁻¹, caa]] ≡ [caab, a] (mod γ_7)
  have ht3 : π (conj b (comm a (comm b⁻¹ caa))) = π (comm (comm caa b) a) := by
    have hmem : (lcs G 5).carrier (comm a (comm b⁻¹ caa)) :=
      lcs_comm_lcs_mem 0 4 a (comm b⁻¹ caa) trivial (lcs_comm_mem_left 3 b⁻¹ hcaa_lcs3)
    rw [hconj5 _ hmem b]
    have h1 : quotMk (lcs_normal 5) (comm b⁻¹ caa) = quotMk (lcs_normal 5) (comm caa b) := by
      rw [show comm b⁻¹ caa = (comm caa b⁻¹)⁻¹ from (comm_inv_swap _ _).symm]
      change (quotMk (lcs_normal 5) (comm caa b⁻¹))⁻¹ = _
      rw [lcs_comm_inv_right_mod 3 b hcaa_lcs3, inv_inv]
    have hdiff : (lcs G 5).carrier ((comm caa b)⁻¹ * comm b⁻¹ caa) :=
      (quotMk_eq_iff (lcs_normal 5) (comm caa b) (comm b⁻¹ caa)).mp h1.symm
    let n := (comm caa b)⁻¹ * comm b⁻¹ caa
    have heq_n : comm b⁻¹ caa = comm caa b * n := by
      change comm b⁻¹ caa = comm caa b * ((comm caa b)⁻¹ * comm b⁻¹ caa)
      rw [← mul_assoc, mul_right_inv, one_mul]
    rw [show comm a (comm b⁻¹ caa) = (comm (comm b⁻¹ caa) a)⁻¹ from (comm_inv_swap _ _).symm]
    have hlhs : π (comm (comm b⁻¹ caa) a) = π (comm (comm caa b) a) := by
      rw [heq_n]
      dsimp only [π]
      rw [lcs_comm_mul_left_mod 4 a hcaab_lcs4 (lcs_antitone 4 n hdiff)]
      have hn1 : quotMk (lcs_normal 6) (comm n a) = 1 := by
        have hm' : (lcs G 6).carrier (1⁻¹ * comm n a) := by
          rw [inv_one, one_mul]; exact lcs_comm_mem 5 hdiff a
        exact ((quotMk_eq_iff (lcs_normal 6) _ _).mpr hm').symm
      rw [hn1, mul_one]
    change (π (comm (comm b⁻¹ caa) a))⁻¹ = _
    rw [hlhs]
    exact quot_self_inv_lcs5 (lcs_comm_mem 4 hcaab_lcs4 a)
  rw [ht1, ht2, ht3, one_mul, one_mul] at hw_π
  exact hw_π

end Class6Vanishing
end BurnsideFiniteness

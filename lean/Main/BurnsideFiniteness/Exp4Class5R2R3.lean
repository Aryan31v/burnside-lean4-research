/-
  Exp4Class5R2R3.lean - Exact Weight-5 Relations R2 & R3 of B(2,4) in Pure Lean 4.37.0!
  (No Mathlib, zero sorry, zero native_decide, zero custom axioms.)

  Key theorems (all universal for ALL `a, b : G` in ANY exponent-4 group `G`):
  1. **`exp4_cabb_eq_cca_mod_lcs5`** (**`R2`**):
     `[[[b, a], a], b, b] ≡ [[[b, a], a], [b, a]] (mod γ_6(G))`
     (derived directly from `R1(a, a * b)` + `exp4_caba_eq_caab_cca_mod_lcs5`!).
  2. **`exp4_caaa_eq_cca_mod_lcs5`**:
     `[[[b, a], a], a, a] ≡ [[[b, a], a], [b, a]] (mod γ_6(G))`
     (`R1` + `R2`!).
  3. **`exp4_cbaa_eq_ccb_mod_lcs5`**:
     `[[[b, a], b], a, a] ≡ [[[b, a], b], [b, a]] (mod γ_6(G))`
     (derived directly from `R2(b, a)` by `a ↔ b` symmetry!).
  4. **`exp4_ccb_eq_caab_cca_mod_lcs5`** (**`R3`**):
     `[[[b, a], b], [b, a]] ≡ [[[b, a], a], a, b] * [[[b, a], a], [b, a]] (mod γ_6(G))`
     (`exp4_cbaa_eq_ccb_mod_lcs5` + `exp4_cbaa_eq_caab_cca_mod_lcs5`!).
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

namespace BurnsideFiniteness

section Class5R2R3
variable {G : Type u} [Exp4Group G]

private theorem quot_self_inv_lcs4' {z : G} (hz : (lcs G 4).carrier z) :
    (quotMk (lcs_normal 5) z)⁻¹ = quotMk (lcs_normal 5) z := by
  have hsq : quotMk (lcs_normal 5) z * quotMk (lcs_normal 5) z = 1 := by
    have hm : (lcs G 5).carrier (1⁻¹ * (z * z)) := by
      rw [inv_one, one_mul]; exact exp4_lcs_sq_mem_next 4 (by decide) z hz
    exact ((quotMk_eq_iff (lcs_normal 5) _ _).mpr hm).symm
  exact (inv_eq_of_mul_eq_one hsq).symm

private theorem quot_sq_one_lcs4 {z : G} (hz : (lcs G 4).carrier z) :
    quotMk (lcs_normal 5) z * quotMk (lcs_normal 5) z = 1 := by
  have hm : (lcs G 5).carrier (1⁻¹ * (z * z)) := by
    rw [inv_one, one_mul]; exact exp4_lcs_sq_mem_next 4 (by decide) z hz
  exact ((quotMk_eq_iff (lcs_normal 5) _ _).mpr hm).symm

private theorem quot_comm_lcs4 {u v : G}
    (hu : (lcs G 4).carrier u) (hv : (lcs G 4).carrier v) :
    quotMk (lcs_normal 5) u * quotMk (lcs_normal 5) v =
      quotMk (lcs_normal 5) v * quotMk (lcs_normal 5) u := by
  change quotMk (lcs_normal 5) (u * v) = quotMk (lcs_normal 5) (v * u)
  rw [quotMk_eq_iff]
  have hswap : (u * v)⁻¹ * (v * u) = comm v⁻¹ u⁻¹ := by
    unfold comm; rw [mul_inv_rev, inv_inv, inv_inv]; simp only [mul_assoc]
  rw [hswap]
  exact lcs_le_of_le (by decide)
    (lcs_comm_lcs_mem 4 4 v⁻¹ u⁻¹ ((lcs G 4).inv_mem hv) ((lcs G 4).inv_mem hu))

private theorem comm_eq_mod_left (k : Nat) (u u' v : G)
    (hu : (lcs G k).carrier u)
    (heq : quotMk (lcs_normal (k + 1)) u' = quotMk (lcs_normal (k + 1)) u) :
    quotMk (lcs_normal (k + 2)) (comm u' v) = quotMk (lcs_normal (k + 2)) (comm u v) := by
  have hm : (lcs G (k + 1)).carrier (u⁻¹ * u') :=
    (quotMk_eq_iff (lcs_normal (k + 1)) u u').mp heq.symm
  let n := u⁻¹ * u'
  have hu'_eq : u' = u * n := by
    change u' = u * (u⁻¹ * u'); rw [← mul_assoc, mul_right_inv, one_mul]
  rw [hu'_eq, lcs_comm_mul_left_mod k v hu (lcs_antitone k n hm)]
  have hn1 : quotMk (lcs_normal (k + 2)) (comm n v) = 1 := by
    have hm' : (lcs G (k + 2)).carrier (1⁻¹ * comm n v) := by
      rw [inv_one, one_mul]; exact lcs_comm_mem (k + 1) hm v
    exact ((quotMk_eq_iff (lcs_normal (k + 2)) _ _).mpr hm').symm
  rw [hn1, mul_one]

private theorem comm_inv_left_mod' (k : Nat) (u u' v : G)
    (hu : (lcs G k).carrier u)
    (heq : quotMk (lcs_normal (k + 1)) u' = (quotMk (lcs_normal (k + 1)) u)⁻¹) :
    quotMk (lcs_normal (k + 2)) (comm u' v) =
      (quotMk (lcs_normal (k + 2)) (comm u v))⁻¹ := by
  have hm : (lcs G (k + 1)).carrier (u⁻¹⁻¹ * u') :=
    (quotMk_eq_iff (lcs_normal (k + 1)) u⁻¹ u').mp heq.symm
  let n := u⁻¹⁻¹ * u'
  have hu'_eq : u' = u⁻¹ * n := by
    change u' = u⁻¹ * (u⁻¹⁻¹ * u'); rw [← mul_assoc, mul_right_inv, one_mul]
  rw [hu'_eq, lcs_comm_mul_left_mod k v ((lcs G k).inv_mem hu) (lcs_antitone k n hm)]
  have hn1 : quotMk (lcs_normal (k + 2)) (comm n v) = 1 := by
    have hm' : (lcs G (k + 2)).carrier (1⁻¹ * comm n v) := by
      rw [inv_one, one_mul]; exact lcs_comm_mem (k + 1) hm v
    exact ((quotMk_eq_iff (lcs_normal (k + 2)) _ _).mpr hm').symm
  rw [hn1, mul_one, lcs_comm_inv_left_mod k v hu]

private theorem comm_inv_right_mod' (i j : Nat) (u v v' : G)
    (hu : (lcs G i).carrier u)
    (heq : quotMk (lcs_normal (j + 1)) v' = (quotMk (lcs_normal (j + 1)) v)⁻¹)
    (hv : (lcs G j).carrier v) :
    quotMk (lcs_normal (i + j + 2)) (comm u v') =
      (quotMk (lcs_normal (i + j + 2)) (comm u v))⁻¹ := by
  let N := lcs G (i + j + 2)
  have hN : IsNormalSubgrp N := lcs_normal (i + j + 2)
  let π : G → QuotG N hN := quotMk hN
  have hdiff : (lcs G (j + 1)).carrier (v⁻¹⁻¹ * v') :=
    (quotMk_eq_iff (lcs_normal (j + 1)) v⁻¹ v').mp heq.symm
  let n := v⁻¹⁻¹ * v'
  have hv'_eq : v' = v⁻¹ * n := by
    change v' = v⁻¹ * (v⁻¹⁻¹ * v'); rw [← mul_assoc, mul_right_inv, one_mul]
  rw [hv'_eq, comm_mul_right u v⁻¹ n]
  change π (comm u v⁻¹) * π (conj v⁻¹ (comm u n)) = (π (comm u v))⁻¹
  have hun : N.carrier (comm u n) := lcs_comm_lcs_mem i (j + 1) u n hu hdiff
  have hn1 : π (conj v⁻¹ (comm u n)) = 1 := by
    have hm : N.carrier (1⁻¹ * conj v⁻¹ (comm u n)) := by
      rw [inv_one, one_mul]; exact hN v⁻¹ _ hun
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  rw [hn1, mul_one]
  -- Now show π (comm u v⁻¹) = (π (comm u v))⁻¹
  have hmul : comm u (v * v⁻¹) = 1 := by rw [mul_right_inv, comm_one_right]
  have hstep : π (comm u v) * π (conj v (comm u v⁻¹)) = 1 := by
    have h0 := congrArg π hmul
    rw [comm_mul_right u v v⁻¹] at h0
    exact h0
  have hconj : π (conj v (comm u v⁻¹)) = π (comm u v⁻¹) := by
    symm
    have hmem : (lcs G (i + j + 1)).carrier (comm u v⁻¹) :=
      lcs_comm_lcs_mem i j u v⁻¹ hu ((lcs G j).inv_mem hv)
    exact (quotMk_eq_iff hN _ _).mpr (lcs_conj_eq_mod (i + j + 1) hmem)
  rw [hconj] at hstep
  exact inv_eq_of_mul_eq_one hstep

private theorem comm_ab_a_eq_mod_lcs2 (a b : G) :
    quotMk (lcs_normal 2) (comm (a * b) a) = quotMk (lcs_normal 2) (comm b a) := by
  have hconj : comm (a * b) a = conj a (comm b a) := by
    unfold comm conj
    calc (a * b) * a * (a * b)⁻¹ * a⁻¹
        = a * b * a * (b⁻¹ * a⁻¹) * a⁻¹ := by rw [mul_inv_rev]
      _ = a * (b * a * b⁻¹ * a⁻¹) * a⁻¹ := by simp only [mul_assoc]
  rw [hconj]
  symm
  exact (quotMk_eq_iff (lcs_normal 2) _ _).mpr (lcs_conj_eq_mod 1 (lcs_comm_mem 0 trivial a))

/-- **Exact Weight-5 Relation `R2` (`exp4_cabb_eq_cca_mod_lcs5`)**:
    In ANY exponent-4 group `G`, for ALL `a, b : G`:
    **`[[[b, a], a], b, b] ≡ [[[b, a], a], [b, a]] (mod γ_6(G))`**! -/
theorem exp4_cabb_eq_cca_mod_lcs5 (a b : G) :
    let c := comm b a
    let ca := comm c a
    quotMk (lcs_normal 5) (comm (comm ca b) b) =
      quotMk (lcs_normal 5) (comm ca c) := by
  let N := lcs G 5
  have hN : IsNormalSubgrp N := lcs_normal 5
  let π : G → QuotG N hN := quotMk hN
  let c := comm b a
  let ca := comm c a
  let caa := comm ca a
  let cab := comm ca b
  let c' := comm (a * b) a
  let ca' := comm c' a
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hca_lcs2 : (lcs G 2).carrier ca := lcs_comm_mem 1 hc_lcs1 a
  have hcaa_lcs3 : (lcs G 3).carrier caa := lcs_comm_mem 2 hca_lcs2 a
  have hcab_lcs3 : (lcs G 3).carrier cab := lcs_comm_mem 2 hca_lcs2 b
  have hc'_lcs1 : (lcs G 1).carrier c' := lcs_comm_mem 0 trivial a
  have hca'_lcs2 : (lcs G 2).carrier ca' := lcs_comm_mem 1 hc'_lcs1 a
  have hcaaa_lcs4 : (lcs G 4).carrier (comm caa a) := lcs_comm_mem 3 hcaa_lcs3 a
  have hcaab_lcs4 : (lcs G 4).carrier (comm caa b) := lcs_comm_mem 3 hcaa_lcs3 b
  have hcaba_lcs4 : (lcs G 4).carrier (comm cab a) := lcs_comm_mem 3 hcab_lcs3 a
  have hcabb_lcs4 : (lcs G 4).carrier (comm cab b) := lcs_comm_mem 3 hcab_lcs3 b
  have hcca_lcs4 : (lcs G 4).carrier (comm ca c) := lcs_comm_lcs_mem 2 1 ca c hca_lcs2 hc_lcs1
  -- Step 1: R1 applied to (a, a * b)
  have hr1_sub : π (comm (comm ca' a) a) =
      π (comm (comm ca' (a * b)) (a * b)) :=
    exp4_caaa_eq_cabb_mod_lcs5 a (a * b)
  -- Step 2: c' ≡ c (mod γ_3) => ca' ≡ ca (mod γ_4)
  have hc'_eq : quotMk (lcs_normal 2) c' = quotMk (lcs_normal 2) c :=
    comm_ab_a_eq_mod_lcs2 a b
  have hca'_eq : quotMk (lcs_normal 3) ca' = quotMk (lcs_normal 3) ca :=
    comm_eq_mod_left 1 c c' a hc_lcs1 hc'_eq
  -- Step 3: LHS ≡ caaa (mod γ_6)
  have hcaa'_eq : quotMk (lcs_normal 4) (comm ca' a) = quotMk (lcs_normal 4) caa :=
    comm_eq_mod_left 2 ca ca' a hca_lcs2 hca'_eq
  have hlhs : π (comm (comm ca' a) a) = π (comm caa a) :=
    comm_eq_mod_left 3 caa (comm ca' a) a hcaa_lcs3 hcaa'_eq
  -- Step 4: RHS ≡ caaa * caab * caba * cabb (mod γ_6)
  have hcab'_eq1 : quotMk (lcs_normal 4) (comm ca' (a * b)) =
      quotMk (lcs_normal 4) (comm ca (a * b)) :=
    comm_eq_mod_left 2 ca ca' (a * b) hca_lcs2 hca'_eq
  have hcab'_eq2 : quotMk (lcs_normal 4) (comm ca (a * b)) =
      quotMk (lcs_normal 4) (caa * cab) :=
    lcs_comm_mul_right_mod 2 a b hca_lcs2
  have hrhs1 : π (comm (comm ca' (a * b)) (a * b)) =
      π (comm (caa * cab) (a * b)) :=
    comm_eq_mod_left 3 (caa * cab) (comm ca' (a * b)) (a * b)
      ((lcs G 3).mul_mem hcaa_lcs3 hcab_lcs3) (hcab'_eq1.trans hcab'_eq2)
  have hrhs2 : π (comm (caa * cab) (a * b)) =
      (π (comm caa a) * π (comm caa b)) * (π (comm cab a) * π (comm cab b)) := by
    dsimp only [π]
    rw [lcs_comm_mul_left_mod 3 (a * b) hcaa_lcs3 hcab_lcs3]
    change quotMk (lcs_normal 5) (comm caa (a * b)) *
        quotMk (lcs_normal 5) (comm cab (a * b)) = _
    rw [lcs_comm_mul_right_mod 3 a b hcaa_lcs3, lcs_comm_mul_right_mod 3 a b hcab_lcs3]
  have hrhs : π (comm (comm ca' (a * b)) (a * b)) =
      (π (comm caa a) * π (comm caa b)) * (π (comm cab a) * π (comm cab b)) :=
    hrhs1.trans hrhs2
  -- Step 5: cancel caaa => 1 = caab * (caba * cabb)
  have heq1 : π (comm caa a) =
      π (comm caa a) * (π (comm caa b) * (π (comm cab a) * π (comm cab b))) := by
    calc π (comm caa a)
        = (π (comm caa a) * π (comm caa b)) * (π (comm cab a) * π (comm cab b)) :=
          hlhs.symm.trans (hr1_sub.trans hrhs)
      _ = π (comm caa a) * (π (comm caa b) * (π (comm cab a) * π (comm cab b))) := by
          simp only [mul_assoc]
  have hzero : π (comm caa b) * (π (comm cab a) * π (comm cab b)) = 1 := by
    have h := congrArg (fun x => (π (comm caa a))⁻¹ * x) heq1
    simp only [← mul_assoc, mul_left_inv, one_mul] at h
    simpa only [mul_assoc] using h.symm
  -- Step 6: plug caba = caab * cca and caab^2 = 1 => cca * cabb = 1 => cabb = cca!
  have hcaba_eq : π (comm cab a) = π (comm caa b) * π (comm ca c) :=
    exp4_caba_eq_caab_cca_mod_lcs5 a b
  rw [hcaba_eq] at hzero
  have hcaab_sq : π (comm caa b) * π (comm caa b) = 1 := quot_sq_one_lcs4 hcaab_lcs4
  have hcca_sq : π (comm ca c) * π (comm ca c) = 1 := quot_sq_one_lcs4 hcca_lcs4
  have hcca_cabb : π (comm ca c) * π (comm cab b) = 1 := by
    calc π (comm ca c) * π (comm cab b)
        = 1 * (π (comm ca c) * π (comm cab b)) := (one_mul _).symm
      _ = (π (comm caa b) * π (comm caa b)) * (π (comm ca c) * π (comm cab b)) := by
          rw [hcaab_sq]
      _ = π (comm caa b) * ((π (comm caa b) * π (comm ca c)) * π (comm cab b)) := by
          simp only [mul_assoc]
      _ = 1 := hzero
  calc π (comm cab b)
      = 1 * π (comm cab b) := (one_mul _).symm
    _ = (π (comm ca c) * π (comm ca c)) * π (comm cab b) := by rw [hcca_sq]
    _ = π (comm ca c) * (π (comm ca c) * π (comm cab b)) := mul_assoc _ _ _
    _ = π (comm ca c) * 1 := by rw [hcca_cabb]
    _ = π (comm ca c) := mul_one _

/-- **Combined Weight-5 Identity (`exp4_caaa_eq_cca_mod_lcs5`)**:
    `caaa ≡ cca (mod γ_6)` (`R1` + `R2`)! -/
theorem exp4_caaa_eq_cca_mod_lcs5 (a b : G) :
    let c := comm b a
    let ca := comm c a
    quotMk (lcs_normal 5) (comm (comm ca a) a) =
      quotMk (lcs_normal 5) (comm ca c) :=
  (exp4_caaa_eq_cabb_mod_lcs5 a b).trans (exp4_cabb_eq_cca_mod_lcs5 a b)

/-- **Symmetric Weight-5 Identity (`exp4_cbaa_eq_ccb_mod_lcs5`)**:
    `cbaa ≡ ccb (mod γ_6)` (`R2(b, a)` by `a ↔ b` symmetry)! -/
theorem exp4_cbaa_eq_ccb_mod_lcs5 (a b : G) :
    let c := comm b a
    let cb := comm c b
    quotMk (lcs_normal 5) (comm (comm cb a) a) =
      quotMk (lcs_normal 5) (comm cb c) := by
  have hswap := exp4_cabb_eq_cca_mod_lcs5 b a
  let c := comm b a
  let cb := comm c b
  let c' := comm a b
  let cb' := comm c' b
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hcb_lcs2 : (lcs G 2).carrier cb := lcs_comm_mem 1 hc_lcs1 b
  have hcba_lcs3 : (lcs G 3).carrier (comm cb a) := lcs_comm_mem 2 hcb_lcs2 a
  have hc'_lcs1 : (lcs G 1).carrier c' := lcs_comm_mem 0 trivial b
  have hcb'_lcs2 : (lcs G 2).carrier cb' := lcs_comm_mem 1 hc'_lcs1 b
  have hcbaa_lcs4 : (lcs G 4).carrier (comm (comm cb a) a) := lcs_comm_mem 3 hcba_lcs3 a
  have hccb_lcs4 : (lcs G 4).carrier (comm cb c) := lcs_comm_lcs_mem 2 1 cb c hcb_lcs2 hc_lcs1
  have h1 : quotMk (lcs_normal 2) c' = (quotMk (lcs_normal 2) c)⁻¹ := by
    change quotMk (lcs_normal 2) c' = quotMk (lcs_normal 2) c⁻¹
    rw [comm_inv_swap b a]
  have h2 := comm_inv_left_mod' 1 c c' b hc_lcs1 h1
  have h3a := comm_inv_left_mod' 2 cb cb' a hcb_lcs2 h2
  have h4a := comm_inv_left_mod' 3 (comm cb a) (comm cb' a) a hcba_lcs3 h3a
  have hlhs : quotMk (lcs_normal 5) (comm (comm cb' a) a) =
      quotMk (lcs_normal 5) (comm (comm cb a) a) :=
    h4a.trans (quot_self_inv_lcs4' hcbaa_lcs4)
  have h3b : quotMk (lcs_normal 5) (comm cb' c') = (quotMk (lcs_normal 5) (comm cb c'))⁻¹ := by
    have hm : (lcs G 3).carrier (cb⁻¹⁻¹ * cb') :=
      (quotMk_eq_iff (lcs_normal 3) cb⁻¹ cb').mp h2.symm
    let n := cb⁻¹⁻¹ * cb'
    have hcb'_eq : cb' = cb⁻¹ * n := by
      change cb' = cb⁻¹ * (cb⁻¹⁻¹ * cb'); rw [← mul_assoc, mul_right_inv, one_mul]
    rw [hcb'_eq, comm_mul_left cb⁻¹ n c']
    change quotMk (lcs_normal 5) (conj cb⁻¹ (comm n c')) *
        quotMk (lcs_normal 5) (comm cb⁻¹ c') = _
    have hn1 : quotMk (lcs_normal 5) (conj cb⁻¹ (comm n c')) = 1 := by
      have hm' : (lcs G 5).carrier (1⁻¹ * conj cb⁻¹ (comm n c')) := by
        rw [inv_one, one_mul]
        exact lcs_normal 5 cb⁻¹ _ (lcs_comm_lcs_mem 3 1 n c' hm hc'_lcs1)
      exact ((quotMk_eq_iff (lcs_normal 5) _ _).mpr hm').symm
    rw [hn1, one_mul]
    have hmul : comm (cb * cb⁻¹) c' = 1 := by rw [mul_right_inv, comm_one_left]
    have hstep : quotMk (lcs_normal 5) (conj cb (comm cb⁻¹ c')) *
        quotMk (lcs_normal 5) (comm cb c') = 1 := by
      have h0 := congrArg (quotMk (lcs_normal 5)) hmul
      rw [comm_mul_left cb cb⁻¹ c'] at h0
      exact h0
    have hconj : quotMk (lcs_normal 5) (conj cb (comm cb⁻¹ c')) =
        quotMk (lcs_normal 5) (comm cb⁻¹ c') := by
      symm
      exact (quotMk_eq_iff (lcs_normal 5) _ _).mpr
        (lcs_conj_eq_mod 4 (lcs_comm_lcs_mem 2 1 cb⁻¹ c' ((lcs G 2).inv_mem hcb_lcs2) hc'_lcs1))
    rw [hconj] at hstep
    exact eq_inv_of_mul_eq_one hstep
  have h3c : quotMk (lcs_normal 5) (comm cb c') = (quotMk (lcs_normal 5) (comm cb c))⁻¹ :=
    comm_inv_right_mod' 2 1 cb c c' hcb_lcs2 h1 hc_lcs1
  have hrhs : quotMk (lcs_normal 5) (comm cb' c') =
      quotMk (lcs_normal 5) (comm cb c) := by
    calc quotMk (lcs_normal 5) (comm cb' c')
        = (quotMk (lcs_normal 5) (comm cb c'))⁻¹ := h3b
      _ = ((quotMk (lcs_normal 5) (comm cb c))⁻¹)⁻¹ := by rw [h3c]
      _ = quotMk (lcs_normal 5) (comm cb c) := inv_inv _
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- **Exact Weight-5 Relation `R3` (`exp4_ccb_eq_caab_cca_mod_lcs5`)**:
    In ANY exponent-4 group `G`, for ALL `a, b : G`:
    **`[[[b, a], b], [b, a]] ≡ [[[b, a], a], a, b] * [[[b, a], a], [b, a]] (mod γ_6(G))`**! -/
theorem exp4_ccb_eq_caab_cca_mod_lcs5 (a b : G) :
    let c := comm b a
    let ca := comm c a
    let cb := comm c b
    quotMk (lcs_normal 5) (comm cb c) =
      quotMk (lcs_normal 5) (comm (comm ca a) b) *
      quotMk (lcs_normal 5) (comm ca c) :=
  (exp4_cbaa_eq_ccb_mod_lcs5 a b).symm.trans (exp4_cbaa_eq_caab_cca_mod_lcs5 a b)

end Class5R2R3
end BurnsideFiniteness

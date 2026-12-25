/-
  Exp4Class5HW.lean - Exact Hall-Witt Weight-5 Identities in Pure Lean 4.37.0!
  (No Mathlib, zero sorry, zero native_decide, zero custom axioms.)

  Key theorems (all universal for ALL `a, b : G` in ANY exponent-4 group `G`):
  1. `exp4_caba_eq_caab_cca_mod_lcs5`:
     `[[[b, a], a], b, a] ≡ [[[b, a], a], a, b] * [[[b, a], a], [b, a]] (mod γ_6)`
     (direct 10-line corollary of `hall_witt (ca, a, b)`!).
  2. `exp4_cab_eq_cba_mod_lcs4`:
     `[[b, a], a, b] ≡ [[b, a], b, a] (mod γ_5)`
     (direct corollary of `hall_witt (c, a, b)`!).
  3. **`exp4_cbaa_eq_caab_cca_mod_lcs5`**:
     `[[[b, a], b], a, a] ≡ [[[b, a], a], a, b] * [[[b, a], a], [b, a]] (mod γ_6)`!
  4. **`exp4_cbbb_eq_caab_cca_mod_lcs5`**:
     `[[[b, a], b], b, b] ≡ [[[b, a], a], a, b] * [[[b, a], a], [b, a]] (mod γ_6)`
     (combining `R4` from `Exp4Class5Rels.lean` with (3)!).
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

namespace BurnsideFiniteness

section Class5HW
variable {G : Type u} [Exp4Group G]

private theorem quot_self_inv_lcs4 {z : G} (hz : (lcs G 4).carrier z) :
    (quotMk (lcs_normal 5) z)⁻¹ = quotMk (lcs_normal 5) z := by
  have hsq : quotMk (lcs_normal 5) z * quotMk (lcs_normal 5) z = 1 := by
    have hm : (lcs G 5).carrier (1⁻¹ * (z * z)) := by
      rw [inv_one, one_mul]; exact exp4_lcs_sq_mem_next 4 (by decide) z hz
    exact ((quotMk_eq_iff (lcs_normal 5) _ _).mpr hm).symm
  exact (inv_eq_of_mul_eq_one hsq).symm

private theorem quot_conj_eq_lcs4 {z : G} (hz : (lcs G 4).carrier z) (g : G) :
    quotMk (lcs_normal 5) (conj g z) = quotMk (lcs_normal 5) z := by
  symm
  exact (quotMk_eq_iff (lcs_normal 5) _ _).mpr (lcs_conj_eq_mod 4 hz)

private theorem comm_inv_left_eq_mod (k : Nat) (u u' v : G)
    (hu : (lcs G k).carrier u) (_hu' : (lcs G k).carrier u')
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

private theorem comm_eq_mod_right (i j : Nat) (u v v' : G)
    (hu : (lcs G i).carrier u)
    (hdiff : (lcs G (j + 1)).carrier (v⁻¹ * v')) :
    quotMk (lcs_normal (i + j + 2)) (comm u v') =
      quotMk (lcs_normal (i + j + 2)) (comm u v) := by
  let N := lcs G (i + j + 2)
  have hN : IsNormalSubgrp N := lcs_normal (i + j + 2)
  let π : G → QuotG N hN := quotMk hN
  let n := v⁻¹ * v'
  have hv'_eq : v' = v * n := by
    change v' = v * (v⁻¹ * v'); rw [← mul_assoc, mul_right_inv, one_mul]
  rw [hv'_eq, comm_mul_right u v n]
  change π (comm u v) * π (conj v (comm u n)) = π (comm u v)
  have hun : N.carrier (comm u n) := lcs_comm_lcs_mem i (j + 1) u n hu hdiff
  have hconj : N.carrier (conj v (comm u n)) := hN v _ hun
  have h1 : π (conj v (comm u n)) = 1 := by
    have hm : N.carrier (1⁻¹ * conj v (comm u n)) := by rw [inv_one, one_mul]; exact hconj
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  rw [h1, mul_one]

/-- Helper: `comm a⁻¹ b ≡ (comm b a)⁻¹ (mod γ_3)` — actually `comm a⁻¹ b = conj a⁻¹ (comm b a)`. -/
private theorem comm_ainv_b_eq_mod_lcs2 (a b : G) :
    (lcs G 2).carrier ((comm b a)⁻¹ * comm a⁻¹ b) := by
  rw [comm_inv_left a b]
  have hc : (lcs G 1).carrier (comm b a) := lcs_comm_mem 0 trivial a
  exact lcs_conj_eq_mod 1 hc

/-- **Exact Hall–Witt Identity 1 (`exp4_caba_eq_caab_cca_mod_lcs5`)**:
    In ANY exponent-4 group `G`, for ALL `a, b : G`:
    `caba ≡ caab * cca (mod γ_6)`! -/
theorem exp4_caba_eq_caab_cca_mod_lcs5 (a b : G) :
    let c := comm b a
    let ca := comm c a
    quotMk (lcs_normal 5) (comm (comm ca b) a) =
      quotMk (lcs_normal 5) (comm (comm ca a) b) *
      quotMk (lcs_normal 5) (comm ca c) := by
  let N := lcs G 5
  have hN : IsNormalSubgrp N := lcs_normal 5
  let π : G → QuotG N hN := quotMk hN
  let c := comm b a
  let ca := comm c a
  let caa := comm ca a
  let cab := comm ca b
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hca_lcs2 : (lcs G 2).carrier ca := lcs_comm_mem 1 hc_lcs1 a
  have hcaa_lcs3 : (lcs G 3).carrier caa := lcs_comm_mem 2 hca_lcs2 a
  have hcab_lcs3 : (lcs G 3).carrier cab := lcs_comm_mem 2 hca_lcs2 b
  have hcaab_lcs4 : (lcs G 4).carrier (comm caa b) := lcs_comm_mem 3 hcaa_lcs3 b
  have hcaba_lcs4 : (lcs G 4).carrier (comm cab a) := lcs_comm_mem 3 hcab_lcs3 a
  have hcca_lcs4 : (lcs G 4).carrier (comm ca c) := lcs_comm_lcs_mem 2 1 ca c hca_lcs2 hc_lcs1
  -- Hall-Witt on (ca, a, b):
  --   conj ca [b, [ca⁻¹, a]] * conj a [ca, [a⁻¹, b]] * conj b [a, [b⁻¹, ca]] = 1
  have hw := hall_witt ca a b
  have hw_π : π (conj ca (comm b (comm ca⁻¹ a))) *
      π (conj a (comm ca (comm a⁻¹ b))) *
      π (conj b (comm a (comm b⁻¹ ca))) = 1 :=
    congrArg π hw
  -- Term 1: [b, [ca⁻¹, a]] ≡ caab (mod γ_6)
  have ht1 : π (conj ca (comm b (comm ca⁻¹ a))) = π (comm caa b) := by
    have hmem : (lcs G 4).carrier (comm b (comm ca⁻¹ a)) :=
      lcs_comm_lcs_mem 0 3 b (comm ca⁻¹ a) trivial (lcs_comm_mem 2 ((lcs G 2).inv_mem hca_lcs2) a)
    dsimp only [π]
    rw [quot_conj_eq_lcs4 hmem ca]
    have heq_ca : quotMk (lcs_normal 4) (comm ca⁻¹ a) = (quotMk (lcs_normal 4) caa)⁻¹ :=
      lcs_comm_inv_left_mod 2 a hca_lcs2
    have hsw : comm b (comm ca⁻¹ a) = (comm (comm ca⁻¹ a) b)⁻¹ := (comm_inv_swap _ _).symm
    change π (comm b (comm ca⁻¹ a)) = π (comm caa b)
    rw [hsw]
    have hcomm := comm_inv_left_eq_mod 3 caa (comm ca⁻¹ a) b hcaa_lcs3
      (lcs_comm_mem 2 ((lcs G 2).inv_mem hca_lcs2) a) heq_ca
    change (quotMk (lcs_normal 5) (comm (comm ca⁻¹ a) b))⁻¹ = quotMk (lcs_normal 5) (comm caa b)
    rw [hcomm, inv_inv]
  -- Term 2: [ca, [a⁻¹, b]] ≡ cca (mod γ_6)
  have ht2 : π (conj a (comm ca (comm a⁻¹ b))) = π (comm ca c) := by
    have hmem : (lcs G 4).carrier (comm ca (comm a⁻¹ b)) :=
      lcs_comm_lcs_mem 2 1 ca (comm a⁻¹ b) hca_lcs2 (lcs_comm_mem 0 trivial b)
    dsimp only [π]
    rw [quot_conj_eq_lcs4 hmem a]
    exact comm_eq_mod_right 2 1 ca c (comm a⁻¹ b) hca_lcs2 (comm_ainv_b_eq_mod_lcs2 a b)
  -- Term 3: [a, [b⁻¹, ca]] ≡ caba (mod γ_6)
  have ht3 : π (conj b (comm a (comm b⁻¹ ca))) = π (comm cab a) := by
    have hb_ca_lcs3 : (lcs G 3).carrier (comm b⁻¹ ca) := lcs_comm_mem_left 2 b⁻¹ hca_lcs2
    have hmem : (lcs G 4).carrier (comm a (comm b⁻¹ ca)) :=
      lcs_comm_lcs_mem 0 3 a (comm b⁻¹ ca) trivial hb_ca_lcs3
    dsimp only [π]
    rw [quot_conj_eq_lcs4 hmem b]
    have hb_eq : quotMk (lcs_normal 4) (comm b⁻¹ ca) = quotMk (lcs_normal 4) cab := by
      rw [show comm b⁻¹ ca = (comm ca b⁻¹)⁻¹ from (comm_inv_swap _ _).symm]
      change (quotMk (lcs_normal 4) (comm ca b⁻¹))⁻¹ = _
      rw [lcs_comm_inv_right_mod 2 b hca_lcs2, inv_inv]
    have hsw : comm a (comm b⁻¹ ca) = (comm (comm b⁻¹ ca) a)⁻¹ := (comm_inv_swap _ _).symm
    change π (comm a (comm b⁻¹ ca)) = π (comm cab a)
    rw [hsw]
    have hdiff : (lcs G 4).carrier (cab⁻¹ * comm b⁻¹ ca) :=
      (quotMk_eq_iff (lcs_normal 4) cab (comm b⁻¹ ca)).mp hb_eq.symm
    let n := cab⁻¹ * comm b⁻¹ ca
    have heq_n : comm b⁻¹ ca = cab * n := by
      change comm b⁻¹ ca = cab * (cab⁻¹ * comm b⁻¹ ca)
      rw [← mul_assoc, mul_right_inv, one_mul]
    have hlhs : π (comm (comm b⁻¹ ca) a) = π (comm cab a) := by
      rw [heq_n]
      dsimp only [π]
      rw [lcs_comm_mul_left_mod 3 a hcab_lcs3 (lcs_antitone 3 n hdiff)]
      have hn1 : π (comm n a) = 1 := by
        have hm' : N.carrier (1⁻¹ * comm n a) := by rw [inv_one, one_mul]; exact lcs_comm_mem 4 hdiff a
        exact ((quotMk_eq_iff hN _ _).mpr hm').symm
      change π (comm cab a) * π (comm n a) = π (comm cab a)
      rw [hn1, mul_one]
    change (π (comm (comm b⁻¹ ca) a))⁻¹ = π (comm cab a)
    rw [hlhs]
    exact quot_self_inv_lcs4 hcaba_lcs4
  rw [ht1, ht2, ht3] at hw_π
  -- hw_π : (π caab * π cca) * π caba = 1 => π caba = (π caab * π cca)⁻¹ = π caab * π cca!
  have hinv_eq : π (comm cab a) = (π (comm caa b) * π (comm ca c))⁻¹ :=
    inv_eq_of_mul_eq_one hw_π
  have hprod_lcs4 : (lcs G 4).carrier (comm caa b * comm ca c) :=
    (lcs G 4).mul_mem hcaab_lcs4 hcca_lcs4
  have hself : (π (comm caa b) * π (comm ca c))⁻¹ = π (comm caa b) * π (comm ca c) :=
    quot_self_inv_lcs4 hprod_lcs4
  exact hinv_eq.trans hself

/-- **Exact Hall–Witt Identity 2 (`exp4_cab_eq_cba_mod_lcs4`)**:
    In ANY exponent-4 group `G`, for ALL `a, b : G`:
    `[[b, a], a, b] ≡ [[b, a], b, a] (mod γ_5)`! -/
theorem exp4_cab_eq_cba_mod_lcs4 (a b : G) :
    let c := comm b a
    quotMk (lcs_normal 4) (comm (comm c a) b) =
      quotMk (lcs_normal 4) (comm (comm c b) a) := by
  let N := lcs G 4
  have hN : IsNormalSubgrp N := lcs_normal 4
  let π : G → QuotG N hN := quotMk hN
  let c := comm b a
  let ca := comm c a
  let cb := comm c b
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hca_lcs2 : (lcs G 2).carrier ca := lcs_comm_mem 1 hc_lcs1 a
  have hcb_lcs2 : (lcs G 2).carrier cb := lcs_comm_mem 1 hc_lcs1 b
  have hcab_lcs3 : (lcs G 3).carrier (comm ca b) := lcs_comm_mem 2 hca_lcs2 b
  have hcba_lcs3 : (lcs G 3).carrier (comm cb a) := lcs_comm_mem 2 hcb_lcs2 a
  have hconj3 : ∀ (z : G), (lcs G 3).carrier z → ∀ g : G, π (conj g z) = π z := by
    intro z hz g; symm; exact (quotMk_eq_iff hN _ _).mpr (lcs_conj_eq_mod 3 hz)
  have hself3 : ∀ (z : G), (lcs G 3).carrier z → (π z)⁻¹ = π z := by
    intro z hz
    have hsq : π z * π z = 1 := by
      have hm : N.carrier (1⁻¹ * (z * z)) := by
        rw [inv_one, one_mul]; exact exp4_lcs_sq_mem_next 3 (by decide) z hz
      exact ((quotMk_eq_iff hN _ _).mpr hm).symm
    exact (inv_eq_of_mul_eq_one hsq).symm
  -- Hall-Witt on (c, a, b) mod γ_5:
  have hw_π : π (conj c (comm b (comm c⁻¹ a))) *
      π (conj a (comm c (comm a⁻¹ b))) *
      π (conj b (comm a (comm b⁻¹ c))) = 1 :=
    congrArg π (hall_witt c a b)
  -- Term 1: [b, [c⁻¹, a]] ≡ cab (mod γ_5)
  have ht1 : π (conj c (comm b (comm c⁻¹ a))) = π (comm ca b) := by
    have hmem : (lcs G 3).carrier (comm b (comm c⁻¹ a)) :=
      lcs_comm_lcs_mem 0 2 b (comm c⁻¹ a) trivial (lcs_comm_mem 1 ((lcs G 1).inv_mem hc_lcs1) a)
    rw [hconj3 _ hmem c]
    have heq_c : quotMk (lcs_normal 3) (comm c⁻¹ a) = (quotMk (lcs_normal 3) ca)⁻¹ :=
      lcs_comm_inv_left_mod 1 a hc_lcs1
    change π (comm b (comm c⁻¹ a)) = π (comm ca b)
    rw [show comm b (comm c⁻¹ a) = (comm (comm c⁻¹ a) b)⁻¹ from (comm_inv_swap _ _).symm]
    have hcomm := comm_inv_left_eq_mod 2 ca (comm c⁻¹ a) b hca_lcs2
      (lcs_comm_mem 1 ((lcs G 1).inv_mem hc_lcs1) a) heq_c
    change (quotMk (lcs_normal 4) (comm (comm c⁻¹ a) b))⁻¹ = quotMk (lcs_normal 4) (comm ca b)
    rw [hcomm, inv_inv]
  -- Term 2: [c, [a⁻¹, b]] ≡ [c, c] = 1 (mod γ_5)
  have ht2 : π (conj a (comm c (comm a⁻¹ b))) = 1 := by
    have hmem : (lcs G 3).carrier (comm c (comm a⁻¹ b)) :=
      lcs_comm_lcs_mem 1 1 c (comm a⁻¹ b) hc_lcs1 (lcs_comm_mem 0 trivial b)
    rw [hconj3 _ hmem a]
    have h1 := comm_eq_mod_right 1 1 c c (comm a⁻¹ b) hc_lcs1 (comm_ainv_b_eq_mod_lcs2 a b)
    dsimp only [π]
    rw [h1]
    change π (comm c c) = 1
    rw [comm_self]; rfl
  -- Term 3: [a, [b⁻¹, c]] ≡ cba (mod γ_5)
  have ht3 : π (conj b (comm a (comm b⁻¹ c))) = π (comm cb a) := by
    have hb_c_lcs2 : (lcs G 2).carrier (comm b⁻¹ c) := lcs_comm_mem_left 1 b⁻¹ hc_lcs1
    have hmem : (lcs G 3).carrier (comm a (comm b⁻¹ c)) :=
      lcs_comm_lcs_mem 0 2 a (comm b⁻¹ c) trivial hb_c_lcs2
    rw [hconj3 _ hmem b]
    have hb_eq : quotMk (lcs_normal 3) (comm b⁻¹ c) = quotMk (lcs_normal 3) cb := by
      rw [show comm b⁻¹ c = (comm c b⁻¹)⁻¹ from (comm_inv_swap _ _).symm]
      change (quotMk (lcs_normal 3) (comm c b⁻¹))⁻¹ = _
      rw [lcs_comm_inv_right_mod 1 b hc_lcs1, inv_inv]
    have hdiff : (lcs G 3).carrier (cb⁻¹ * comm b⁻¹ c) :=
      (quotMk_eq_iff (lcs_normal 3) cb (comm b⁻¹ c)).mp hb_eq.symm
    let n := cb⁻¹ * comm b⁻¹ c
    have heq_n : comm b⁻¹ c = cb * n := by
      change comm b⁻¹ c = cb * (cb⁻¹ * comm b⁻¹ c)
      rw [← mul_assoc, mul_right_inv, one_mul]
    change π (comm a (comm b⁻¹ c)) = π (comm cb a)
    rw [show comm a (comm b⁻¹ c) = (comm (comm b⁻¹ c) a)⁻¹ from (comm_inv_swap _ _).symm]
    have hlhs : π (comm (comm b⁻¹ c) a) = π (comm cb a) := by
      rw [heq_n]
      dsimp only [π]
      rw [lcs_comm_mul_left_mod 2 a hcb_lcs2 (lcs_antitone 2 n hdiff)]
      have hn1 : π (comm n a) = 1 := by
        have hm' : N.carrier (1⁻¹ * comm n a) := by rw [inv_one, one_mul]; exact lcs_comm_mem 3 hdiff a
        exact ((quotMk_eq_iff hN _ _).mpr hm').symm
      change π (comm cb a) * π (comm n a) = π (comm cb a)
      rw [hn1, mul_one]
    change (π (comm (comm b⁻¹ c) a))⁻¹ = π (comm cb a)
    rw [hlhs, hself3 _ hcba_lcs3]
  rw [ht1, ht2, ht3, mul_one] at hw_π
  exact (eq_inv_of_mul_eq_one hw_π).trans (hself3 _ hcba_lcs3)

/-- **Exact Weight-5 Identity (`exp4_cbaa_eq_caab_cca_mod_lcs5`)**:
    In ANY exponent-4 group `G`, for ALL `a, b : G`:
    `cbaa ≡ caab * cca (mod γ_6)`! -/
theorem exp4_cbaa_eq_caab_cca_mod_lcs5 (a b : G) :
    let c := comm b a
    let ca := comm c a
    quotMk (lcs_normal 5) (comm (comm (comm c b) a) a) =
      quotMk (lcs_normal 5) (comm (comm ca a) b) *
      quotMk (lcs_normal 5) (comm ca c) := by
  let c := comm b a
  let ca := comm c a
  let cb := comm c b
  have hcab_lcs3 : (lcs G 3).carrier (comm ca b) := lcs_comm_mem 2 (lcs_comm_mem 1 (lcs_comm_mem 0 trivial a) a) b
  have hcba_lcs3 : (lcs G 3).carrier (comm cb a) := lcs_comm_mem 2 (lcs_comm_mem 1 (lcs_comm_mem 0 trivial a) b) a
  have hdiff : (lcs G 4).carrier ((comm ca b)⁻¹ * comm cb a) :=
    (quotMk_eq_iff (lcs_normal 4) (comm ca b) (comm cb a)).mp (exp4_cab_eq_cba_mod_lcs4 a b)
  let n := (comm ca b)⁻¹ * comm cb a
  have heq_n : comm cb a = comm ca b * n := by
    change comm cb a = comm ca b * ((comm ca b)⁻¹ * comm cb a)
    rw [← mul_assoc, mul_right_inv, one_mul]
  have hstep : quotMk (lcs_normal 5) (comm (comm cb a) a) =
      quotMk (lcs_normal 5) (comm (comm ca b) a) := by
    rw [heq_n, lcs_comm_mul_left_mod 3 a hcab_lcs3 (lcs_antitone 3 n hdiff)]
    have hn1 : quotMk (lcs_normal 5) (comm n a) = 1 := by
      have hm' : (lcs G 5).carrier (1⁻¹ * comm n a) := by
        rw [inv_one, one_mul]; exact lcs_comm_mem 4 hdiff a
      exact ((quotMk_eq_iff (lcs_normal 5) _ _).mpr hm').symm
    rw [hn1, mul_one]
  exact hstep.trans (exp4_caba_eq_caab_cca_mod_lcs5 a b)

/-- **Combined Weight-5 Identity (`exp4_cbbb_eq_caab_cca_mod_lcs5`)**:
    In ANY exponent-4 group `G`, for ALL `a, b : G`:
    `cbbb ≡ caab * cca (mod γ_6)`! -/
theorem exp4_cbbb_eq_caab_cca_mod_lcs5 (a b : G) :
    let c := comm b a
    let ca := comm c a
    quotMk (lcs_normal 5) (comm (comm (comm c b) b) b) =
      quotMk (lcs_normal 5) (comm (comm ca a) b) *
      quotMk (lcs_normal 5) (comm ca c) :=
  (exp4_cbbb_eq_cbaa_mod_lcs5 a b).trans (exp4_cbaa_eq_caab_cca_mod_lcs5 a b)

end Class5HW
end BurnsideFiniteness

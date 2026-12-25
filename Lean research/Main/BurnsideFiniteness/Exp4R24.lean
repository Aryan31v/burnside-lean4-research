/-
  Exp4R24.lean - The Restricted Burnside Theorem R(2, 4) ≤ 4096 in Pure Lean 4.37.0!
  (No Mathlib, zero sorry, zero native_decide, zero custom axioms.)

  Key theorems (all universal for ANY 2-generated exponent-4 group `G = ⟨a, b⟩`):
  1. `exp4_cbba_eq_caab_mod_lcs5`:
     `[[[b, a], b], b, a] ≡ [[[b, a], a], a, b] (mod γ_6(G))`.
  2. Explicit minimal generating sets for every lower central factor of `G`:
     - `gen_lcs0`: `[a, b]` (cover size `4^2 = 16`)
     - `gen_lcs1`: `[c]` (cover size `2^1 = 2`)
     - `gen_lcs2`: `[ca, cb]` (cover size `2^2 = 4`)
     - `gen_lcs3`: `[caa, cab, cbb]` (cover size `2^3 = 8`)
     - `gen_lcs4`: `[caab, cca]` (cover size `2^2 = 4`)
     - `gen_lcs5`: `[]` (all 4 generators vanish mod `γ_7` by `Exp4Class6.lean`!)
  3. **`exp4_2gen_lcs5_eq_lcs6`**: `∀ x : G, (lcs G 5).carrier x ↔ (lcs G 6).carrier x` (`γ_6 = γ_7`).
  4. **`exp4_2gen_lcs_stabilizes`**: `∀ k ≥ 5, ∀ x : G, (lcs G k).carrier x ↔ (lcs G 5).carrier x` (`γ_{k+1} = γ_6`).
  5. **`exp4_2gen_lcs5_cover_4096`**: `∃ L : List G, L.length = 4096 ∧ ∀ g : G, ∃ r ∈ L, (lcs G 5).carrier (r⁻¹ * g)`.
  6. **`R_2_4_order_le_4096`**: For EVERY `k : Nat`, the quotient `G / lcs G k` is covered by an
     explicit finite list of length `4096` (so `|G / γ_{k+1}(G)| ≤ 4096` for ALL `k : Nat`!).
  7. **`B_2_4_finite_of_nilpotent`**: For ANY nilpotent 2-generated exponent-4 group `G`,
     `∃ L : List G, L.length = 4096 ∧ ∀ g : G, g ∈ L` (`|G| ≤ 4096`!).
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
import Exp4Class6

namespace BurnsideFiniteness

section R24Helpers
variable {G : Type u} [Exp4Group G]

private theorem quot_sq_one_lcs4' {z : G} (hz : (lcs G 4).carrier z) :
    quotMk (lcs_normal 5) z * quotMk (lcs_normal 5) z = 1 := by
  have hm : (lcs G 5).carrier (1⁻¹ * (z * z)) := by
    rw [inv_one, one_mul]; exact exp4_lcs_sq_mem_next 4 (by decide) z hz
  exact ((quotMk_eq_iff (lcs_normal 5) _ _).mpr hm).symm

private theorem quot_self_inv_lcs4'' {z : G} (hz : (lcs G 4).carrier z) :
    (quotMk (lcs_normal 5) z)⁻¹ = quotMk (lcs_normal 5) z :=
  (inv_eq_of_mul_eq_one (quot_sq_one_lcs4' hz)).symm

private theorem quot_comm_lcs5 {i j : Nat} (hi : 5 ≤ i + j + 1) {u v : G}
    (hu : (lcs G i).carrier u) (hv : (lcs G j).carrier v) :
    quotMk (lcs_normal 5) u * quotMk (lcs_normal 5) v =
      quotMk (lcs_normal 5) v * quotMk (lcs_normal 5) u := by
  change quotMk (lcs_normal 5) (u * v) = quotMk (lcs_normal 5) (v * u)
  rw [quotMk_eq_iff]
  have hswap : (u * v)⁻¹ * (v * u) = comm v⁻¹ u⁻¹ := by
    unfold comm; rw [mul_inv_rev, inv_inv, inv_inv]; simp only [mul_assoc]
  rw [hswap]
  exact lcs_le_of_le (by omega)
    (lcs_comm_lcs_mem j i v⁻¹ u⁻¹ ((lcs G j).inv_mem hv) ((lcs G i).inv_mem hu))

private theorem comm_inv_left_mod'' (k : Nat) (u u' v : G)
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

private theorem comm_eq_mod_left' (k : Nat) (u u' v : G)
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

/-- Helper: **`cbba ≡ caab (mod γ_6)`** for ALL `a, b : G` in ANY exponent-4 group! -/
theorem exp4_cbba_eq_caab_mod_lcs5 (a b : G) :
    let c := comm b a
    let ca := comm c a
    let cb := comm c b
    quotMk (lcs_normal 5) (comm (comm cb b) a) =
      quotMk (lcs_normal 5) (comm (comm ca a) b) := by
  let N := lcs G 5
  have hN : IsNormalSubgrp N := lcs_normal 5
  let π : G → QuotG N hN := quotMk hN
  let c := comm b a
  let ca := comm c a
  let cb := comm c b
  let c' := comm a b
  let cb' := comm c' b
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hca_lcs2 : (lcs G 2).carrier ca := lcs_comm_mem 1 hc_lcs1 a
  have hcb_lcs2 : (lcs G 2).carrier cb := lcs_comm_mem 1 hc_lcs1 b
  have hcaab_lcs4 : (lcs G 4).carrier (comm (comm ca a) b) :=
    lcs_comm_mem 3 (lcs_comm_mem 2 hca_lcs2 a) b
  have hcca_lcs4 : (lcs G 4).carrier (comm ca c) := lcs_comm_lcs_mem 2 1 ca c hca_lcs2 hc_lcs1
  have hcbba_lcs4 : (lcs G 4).carrier (comm (comm cb b) a) :=
    lcs_comm_mem 3 (lcs_comm_mem 2 hcb_lcs2 b) a
  have hcbab_lcs4 : (lcs G 4).carrier (comm (comm cb a) b) :=
    lcs_comm_mem 3 (lcs_comm_mem 2 hcb_lcs2 a) b
  have hccb_lcs4 : (lcs G 4).carrier (comm cb c) := lcs_comm_lcs_mem 2 1 cb c hcb_lcs2 hc_lcs1
  -- Apply exp4_caba_eq_caab_cca_mod_lcs5 to (b, a): cbab' ≡ cbba' * ccb' (mod γ_6)
  have hswap := exp4_caba_eq_caab_cca_mod_lcs5 b a
  have h1 : quotMk (lcs_normal 2) c' = (quotMk (lcs_normal 2) c)⁻¹ := by
    change quotMk (lcs_normal 2) c' = quotMk (lcs_normal 2) c⁻¹; rw [comm_inv_swap b a]
  have h2 := comm_inv_left_mod'' 1 c c' b hc_lcs1 h1
  have h3a := comm_inv_left_mod'' 2 cb cb' a hcb_lcs2 h2
  have h4ab := comm_inv_left_mod'' 3 (comm cb a) (comm cb' a) b (lcs_comm_mem 2 hcb_lcs2 a) h3a
  have h3b := comm_inv_left_mod'' 2 cb cb' b hcb_lcs2 h2
  have h4ba := comm_inv_left_mod'' 3 (comm cb b) (comm cb' b) a (lcs_comm_mem 2 hcb_lcs2 b) h3b
  have hccb'_eq : π (comm cb' c') = π (comm cb c) := by
    have hdiff_cb : (lcs G 3).carrier (cb⁻¹⁻¹ * cb') :=
      (quotMk_eq_iff (lcs_normal 3) cb⁻¹ cb').mp h2.symm
    let n1 := cb⁻¹⁻¹ * cb'
    have hcb_eq : cb' = cb⁻¹ * n1 := by
      change cb' = cb⁻¹ * (cb⁻¹⁻¹ * cb'); rw [← mul_assoc, mul_right_inv, one_mul]
    have hs1 : π (comm cb' c') = (π (comm cb c'))⁻¹ := by
      rw [hcb_eq, comm_mul_left cb⁻¹ n1 c']
      change π (conj cb⁻¹ (comm n1 c')) * π (comm cb⁻¹ c') = _
      have hn1_1 : π (conj cb⁻¹ (comm n1 c')) = 1 := by
        have hm' : N.carrier (1⁻¹ * conj cb⁻¹ (comm n1 c')) := by
          rw [inv_one, one_mul]
          exact hN cb⁻¹ _ (lcs_comm_lcs_mem 3 1 n1 c' hdiff_cb (lcs_comm_mem 0 trivial b))
        exact ((quotMk_eq_iff hN _ _).mpr hm').symm
      rw [hn1_1, one_mul]
      have hmul : comm (cb * cb⁻¹) c' = 1 := by rw [mul_right_inv, comm_one_left]
      have h0 : π (conj cb (comm cb⁻¹ c')) * π (comm cb c') = 1 := by
        have h := congrArg π hmul; rw [comm_mul_left cb cb⁻¹ c'] at h; exact h
      have hconj : π (conj cb (comm cb⁻¹ c')) = π (comm cb⁻¹ c') := by
        symm
        exact (quotMk_eq_iff hN _ _).mpr
          (lcs_conj_eq_mod 4 (lcs_comm_lcs_mem 2 1 cb⁻¹ c'
            ((lcs G 2).inv_mem hcb_lcs2) (lcs_comm_mem 0 trivial b)))
      rw [hconj] at h0
      exact eq_inv_of_mul_eq_one h0
    have hs2 : π (comm cb c') = (π (comm cb c))⁻¹ := by
      have hdiff_c : (lcs G 2).carrier (c⁻¹⁻¹ * c') :=
        (quotMk_eq_iff (lcs_normal 2) c⁻¹ c').mp h1.symm
      let n2 := c⁻¹⁻¹ * c'
      have hc'_eq : c' = c⁻¹ * n2 := by
        change c' = c⁻¹ * (c⁻¹⁻¹ * c'); rw [← mul_assoc, mul_right_inv, one_mul]
      rw [hc'_eq, comm_mul_right cb c⁻¹ n2]
      change π (comm cb c⁻¹) * π (conj c⁻¹ (comm cb n2)) = _
      have hn2_1 : π (conj c⁻¹ (comm cb n2)) = 1 := by
        have hm' : N.carrier (1⁻¹ * conj c⁻¹ (comm cb n2)) := by
          rw [inv_one, one_mul]
          exact hN c⁻¹ _ (lcs_comm_lcs_mem 2 2 cb n2 hcb_lcs2 hdiff_c)
        exact ((quotMk_eq_iff hN _ _).mpr hm').symm
      rw [hn2_1, mul_one]
      have hmul : comm cb (c * c⁻¹) = 1 := by rw [mul_right_inv, comm_one_right]
      have h0 : π (comm cb c) * π (conj c (comm cb c⁻¹)) = 1 := by
        have h := congrArg π hmul; rw [comm_mul_right cb c c⁻¹] at h; exact h
      have hconj : π (conj c (comm cb c⁻¹)) = π (comm cb c⁻¹) := by
        symm
        exact (quotMk_eq_iff hN _ _).mpr
          (lcs_conj_eq_mod 4 (lcs_comm_lcs_mem 2 1 cb c⁻¹
            hcb_lcs2 ((lcs G 1).inv_mem hc_lcs1)))
      rw [hconj] at h0
      exact inv_eq_of_mul_eq_one h0
    rw [hs1, hs2, inv_inv]
  have hrel : π (comm (comm cb a) b) = π (comm (comm cb b) a) * π (comm cb c) := by
    have hl : π (comm (comm cb' a) b) = π (comm (comm cb a) b) :=
      h4ab.trans (quot_self_inv_lcs4'' hcbab_lcs4)
    have hr1 : π (comm (comm cb' b) a) = π (comm (comm cb b) a) :=
      h4ba.trans (quot_self_inv_lcs4'' hcbba_lcs4)
    have hswap' : π (comm (comm cb' a) b) = π (comm (comm cb' b) a) * π (comm cb' c') := hswap
    calc π (comm (comm cb a) b)
        = π (comm (comm cb' a) b) := hl.symm
      _ = π (comm (comm cb' b) a) * π (comm cb' c') := hswap'
      _ = π (comm (comm cb b) a) * π (comm cb c) := by rw [hr1, hccb'_eq]
  -- cbab = cabb = cca, and ccb = caab * cca => cbba = cca * (caab * cca) = caab!
  have hcbab_eq : π (comm (comm cb a) b) = π (comm ca c) :=
    (comm_eq_mod_left' 3 (comm ca b) (comm cb a) b
      (lcs_comm_mem 2 hca_lcs2 b) (exp4_cab_eq_cba_mod_lcs4 a b).symm).trans
      (exp4_cabb_eq_cca_mod_lcs5 a b)
  have hccb_eq : π (comm cb c) = π (comm (comm ca a) b) * π (comm ca c) :=
    exp4_ccb_eq_caab_cca_mod_lcs5 a b
  have h1' : π (comm ca c) = π (comm (comm cb b) a) * (π (comm (comm ca a) b) * π (comm ca c)) := by
    calc π (comm ca c) = π (comm (comm cb a) b) := hcbab_eq.symm
      _ = π (comm (comm cb b) a) * π (comm cb c) := hrel
      _ = π (comm (comm cb b) a) * (π (comm (comm ca a) b) * π (comm ca c)) := by rw [hccb_eq]
  have hsq_cca : π (comm ca c) * π (comm ca c) = 1 := quot_sq_one_lcs4' hcca_lcs4
  have hcomm_ab : π (comm (comm ca a) b) * π (comm ca c) =
      π (comm ca c) * π (comm (comm ca a) b) :=
    quot_comm_lcs5 (by decide) hcaab_lcs4 hcca_lcs4
  have hcaab_sq : π (comm (comm ca a) b) * π (comm (comm ca a) b) = 1 :=
    quot_sq_one_lcs4' hcaab_lcs4
  have hmul : π (comm (comm cb b) a) * π (comm (comm ca a) b) = 1 := by
    have h := congrArg (fun x => x * π (comm ca c)) h1'
    simp only [mul_assoc, hsq_cca, mul_one] at h
    exact h.symm
  calc π (comm (comm cb b) a)
      = π (comm (comm cb b) a) * 1 := (mul_one _).symm
    _ = π (comm (comm cb b) a) * (π (comm (comm ca a) b) * π (comm (comm ca a) b)) := by
        rw [hcaab_sq]
    _ = (π (comm (comm cb b) a) * π (comm (comm ca a) b)) * π (comm (comm ca a) b) :=
        (mul_assoc _ _ _).symm
    _ = π (comm (comm ca a) b) := by rw [hmul, one_mul]

/-- Helper: if `A` generates `lcs G k` mod `lcs G (k+1)` and `B ⊆ lcs G k` covers
    every element of `A` mod `lcs G (k+1)` (as a word in `B`), then `B` generates
    `lcs G k` mod `lcs G (k+1)`! -/
theorem genLCSMod_refine (k : Nat) (A B : List G)
    (hA : GenLCSMod k A)
    (hB_mem : ∀ b ∈ B, (lcs G k).carrier b)
    (hcov : ∀ a ∈ A, ∃ w : List (Fin B.length),
      (lcs G (k + 1)).carrier ((evalGenList4 B w)⁻¹ * a)) :
    GenLCSMod k B := by
  let π := quotMk (G := G) (lcs_normal (G := G) (k + 1))
  refine ⟨hB_mem, fun x hx => ?_⟩
  rcases hA.2 x hx with ⟨wa, hwa⟩
  have hword : ∃ wb : List (Fin B.length), π (evalGenList4 B wb) = π (evalGenList4 A wa) := by
    clear hwa
    induction wa with
    | nil => exact ⟨[], rfl⟩
    | cons i ws ih =>
      rcases ih with ⟨wb, hwb⟩
      rcases hcov (A.get i) (List.get_mem A i) with ⟨wi, hwi⟩
      refine ⟨wi ++ wb, ?_⟩
      rw [evalGenList4_append]
      change π (evalGenList4 B wi) * π (evalGenList4 B wb) =
        π (A.get i) * π (evalGenList4 A ws)
      have hi : π (evalGenList4 B wi) = π (A.get i) :=
        (quotMk_eq_iff (lcs_normal (k + 1)) _ _).mpr hwi
      rw [hi, hwb]
  rcases hword with ⟨wb, hwb⟩
  have hx' : π (evalGenList4 A wa) = π x := (quotMk_eq_iff (lcs_normal (k + 1)) _ _).mpr hwa
  exact ⟨wb, (quotMk_eq_iff (lcs_normal (k + 1)) _ _).mp (hwb.trans hx')⟩

/-- Helper: if `lcs G k = lcs G (k + 1)` (every element of `lcs G k` lies in `lcs G (k + 1)`),
    then **`lcs G m = lcs G k` for ALL `m ≥ k`**! -/
theorem lcs_stabilizes_of_step {k : Nat}
    (hstep : ∀ x : G, (lcs G k).carrier x → (lcs G (k + 1)).carrier x) :
    ∀ m : Nat, k ≤ m → ∀ x : G, (lcs G m).carrier x ↔ (lcs G k).carrier x := by
  have hsucc : ∀ n : Nat,
      (∀ x : G, (lcs G n).carrier x → (lcs G (n + 1)).carrier x) →
      (∀ x : G, (lcs G (n + 1)).carrier x → (lcs G (n + 2)).carrier x) := by
    intro n hn x hx
    change (lcs G (n + 2)).carrier x
    induction hx with
    | one => exact (lcs G (n + 2)).one_mem
    | of hs =>
      rcases hs with ⟨u, v, hu, hv, rfl⟩
      exact lcs_comm_mem (n + 1) (hn u hu) v
    | mul _ _ ihx ihy => exact (lcs G (n + 2)).mul_mem ihx ihy
    | inv _ ih => exact (lcs G (n + 2)).inv_mem ih
  have hall : ∀ d : Nat, ∀ x : G, (lcs G (k + d)).carrier x → (lcs G (k + d + 1)).carrier x := by
    intro d; induction d with
    | zero => exact hstep
    | succ d ih => exact hsucc (k + d) ih
  intro m hkm x
  refine ⟨lcs_le_of_le hkm, ?_⟩
  have hm : m = k + (m - k) := (Nat.add_sub_cancel' hkm).symm
  rw [hm]
  intro hx
  induction (m - k) with
  | zero => exact hx
  | succ d ih => exact hall d x ih

/-- Helper: product of two finite coset covers multiplies their lengths. -/
private theorem cover_compose (M N : Subgrp G)
    (LM LN : List G)
    (hM : ∀ g : G, ∃ r ∈ LM, M.carrier (r⁻¹ * g))
    (hN : ∀ m : G, M.carrier m → ∃ s ∈ LN, N.carrier (s⁻¹ * m)) :
    ∃ L : List G, L.length = LM.length * LN.length ∧
      ∀ g : G, ∃ t ∈ L, N.carrier (t⁻¹ * g) := by
  let L := LM.flatMap fun r => LN.map fun s => r * s
  refine ⟨L, ?_, ?_⟩
  · clear hM hN
    induction LM with
    | nil => simp [L]
    | cons r rs ih =>
      simp only [L, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at ih ⊢
      rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  · intro g
    rcases hM g with ⟨r, hr, hmg⟩
    rcases hN (r⁻¹ * g) hmg with ⟨s, hs, hns⟩
    refine ⟨r * s, List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨s, hs, rfl⟩⟩, ?_⟩
    have heq : (r * s)⁻¹ * g = s⁻¹ * (r⁻¹ * g) := by
      rw [mul_inv_rev, mul_assoc]
    rw [heq]; exact hns

end R24Helpers

section RestrictedBurnsideR24
variable {G : Type u} [Exp4Group G]

/-- Helper: exact minimal `GenLCSMod` for `lcs G 0 .. lcs G 5` of any 2-generated
    exponent-4 group `G = ⟨a, b⟩`. -/
theorem exp4_2gen_lcs4_gen (a b : G)
    (hgen : ∀ g : G, ∃ w : List (Fin ([a, b] : List G).length), evalGenList4 [a, b] w = g) :
    let c := comm b a
    let ca := comm c a
    let cb := comm c b
    GenLCSMod 0 [a, b] ∧
    GenLCSMod 1 [c] ∧
    GenLCSMod 2 [ca, cb] ∧
    GenLCSMod 3 [comm ca a, comm ca b, comm cb b] ∧
    GenLCSMod 4 [comm (comm ca a) b, comm ca c] := by
  let gens : List G := [a, b]
  let c := comm b a
  let ca := comm c a
  let cb := comm c b
  let caa := comm ca a
  let cab := comm ca b
  let cbb := comm cb b
  let caab := comm caa b
  let cca := comm ca c
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hca_lcs2 : (lcs G 2).carrier ca := lcs_comm_mem 1 hc_lcs1 a
  have hcb_lcs2 : (lcs G 2).carrier cb := lcs_comm_mem 1 hc_lcs1 b
  have hcaa_lcs3 : (lcs G 3).carrier caa := lcs_comm_mem 2 hca_lcs2 a
  have hcab_lcs3 : (lcs G 3).carrier cab := lcs_comm_mem 2 hca_lcs2 b
  have hcbb_lcs3 : (lcs G 3).carrier cbb := lcs_comm_mem 2 hcb_lcs2 b
  have hcaab_lcs4 : (lcs G 4).carrier caab := lcs_comm_mem 3 hcaa_lcs3 b
  have hcca_lcs4 : (lcs G 4).carrier cca := lcs_comm_lcs_mem 2 1 ca c hca_lcs2 hc_lcs1
  -- Level 0: [a, b]
  have hG0 : GenLCSMod 0 [a, b] := by
    refine ⟨(fun _ _ => trivial), fun x _ => ?_⟩
    rcases hgen x with ⟨w, hw⟩
    exact ⟨w, by rw [hw, mul_left_inv]; exact (lcs G 1).one_mem⟩
  -- Level 1: [c]
  have hG1_raw := lcs_factor_gen_step 0 [a, b] [a, b] hgen hG0
  have hG1 : GenLCSMod 1 [c] := by
    apply genLCSMod_refine 1 _ [c] hG1_raw
    · intro z hz; simp only [List.mem_singleton] at hz; exact hz ▸ hc_lcs1
    · intro z hz
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨[], by
          rw [comm_self]; change (lcs G 2).carrier (1⁻¹ * 1)
          rw [inv_one, one_mul]; exact (lcs G 2).one_mem⟩
      · refine ⟨[⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩], ?_⟩
        change (lcs G 2).carrier ((c * (c * (c * 1)))⁻¹ * comm a b)
        rw [mul_one]
        have hcube : c * (c * c) = c⁻¹ := by
          have h4 : c * (c * (c * c)) = 1 := by
            simpa only [mul_assoc] using exp4_sq_sq c
          exact inv_eq_of_mul_eq_one h4
        rw [hcube, inv_inv]
        have heq : c = comm b a := rfl
        rw [heq, ← comm_inv_swap a b, mul_left_inv]
        exact (lcs G 2).one_mem
      · exact ⟨[⟨0, by simp⟩], by
          change (lcs G 2).carrier ((c * 1)⁻¹ * c)
          rw [mul_one, mul_left_inv]; exact (lcs G 2).one_mem⟩
      · exact ⟨[], by
          rw [comm_self]; change (lcs G 2).carrier (1⁻¹ * 1)
          rw [inv_one, one_mul]; exact (lcs G 2).one_mem⟩
  -- Level 2: [ca, cb]
  have hG2 : GenLCSMod 2 [ca, cb] := lcs_factor_gen_step 1 [a, b] [c] hgen hG1
  -- Level 3: [caa, cab, cbb] (using exp4_cab_eq_cba_mod_lcs4!)
  have hG3_raw := lcs_factor_gen_step 2 [a, b] [ca, cb] hgen hG2
  have hG3 : GenLCSMod 3 [caa, cab, cbb] := by
    apply genLCSMod_refine 3 _ [caa, cab, cbb] hG3_raw
    · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact hcaa_lcs3
      · exact hcab_lcs3
      · exact hcbb_lcs3
    · intro z hz
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨[⟨0, by simp⟩], by
          change (lcs G 4).carrier ((caa * 1)⁻¹ * caa)
          rw [mul_one, mul_left_inv]; exact (lcs G 4).one_mem⟩
      · exact ⟨[⟨1, by simp⟩], by
          change (lcs G 4).carrier ((cab * 1)⁻¹ * cab)
          rw [mul_one, mul_left_inv]; exact (lcs G 4).one_mem⟩
      · exact ⟨[⟨1, by simp⟩], by
          change (lcs G 4).carrier ((cab * 1)⁻¹ * comm cb a)
          rw [mul_one]
          exact (quotMk_eq_iff (lcs_normal 4) cab (comm cb a)).mp (exp4_cab_eq_cba_mod_lcs4 a b)⟩
      · exact ⟨[⟨2, by simp⟩], by
          change (lcs G 4).carrier ((cbb * 1)⁻¹ * cbb)
          rw [mul_one, mul_left_inv]; exact (lcs G 4).one_mem⟩
  -- Level 4: [caab, cca] (using R1, R2, R3, R4, exp4_caba_eq_caab_cca_mod_lcs5, exp4_cbba_eq_caab_mod_lcs5!)
  have hG4_raw := lcs_factor_gen_step 3 [a, b] [caa, cab, cbb] hgen hG3
  have hG4 : GenLCSMod 4 [caab, cca] := by
    apply genLCSMod_refine 4 _ [caab, cca] hG4_raw
    · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hcaab_lcs4
      · exact hcca_lcs4
    · intro z hz
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · -- caaa ≡ cca
        exact ⟨[⟨1, by simp⟩], by
          change (lcs G 5).carrier ((cca * 1)⁻¹ * comm caa a)
          rw [mul_one]
          exact (quotMk_eq_iff (lcs_normal 5) cca (comm caa a)).mp
            (exp4_caaa_eq_cca_mod_lcs5 a b).symm⟩
      · -- caab = caab
        exact ⟨[⟨0, by simp⟩], by
          change (lcs G 5).carrier ((caab * 1)⁻¹ * caab)
          rw [mul_one, mul_left_inv]; exact (lcs G 5).one_mem⟩
      · -- caba ≡ caab * cca
        exact ⟨[⟨0, by simp⟩, ⟨1, by simp⟩], by
          change (lcs G 5).carrier ((caab * (cca * 1))⁻¹ * comm cab a)
          rw [mul_one]
          exact (quotMk_eq_iff (lcs_normal 5) (caab * cca) (comm cab a)).mp
            (exp4_caba_eq_caab_cca_mod_lcs5 a b).symm⟩
      · -- cabb ≡ cca
        exact ⟨[⟨1, by simp⟩], by
          change (lcs G 5).carrier ((cca * 1)⁻¹ * comm cab b)
          rw [mul_one]
          exact (quotMk_eq_iff (lcs_normal 5) cca (comm cab b)).mp
            (exp4_cabb_eq_cca_mod_lcs5 a b).symm⟩
      · -- cbba ≡ caab
        exact ⟨[⟨0, by simp⟩], by
          change (lcs G 5).carrier ((caab * 1)⁻¹ * comm cbb a)
          rw [mul_one]
          exact (quotMk_eq_iff (lcs_normal 5) caab (comm cbb a)).mp
            (exp4_cbba_eq_caab_mod_lcs5 a b).symm⟩
      · -- cbbb ≡ caab * cca
        exact ⟨[⟨0, by simp⟩, ⟨1, by simp⟩], by
          change (lcs G 5).carrier ((caab * (cca * 1))⁻¹ * comm cbb b)
          rw [mul_one]
          exact (quotMk_eq_iff (lcs_normal 5) (caab * cca) (comm cbb b)).mp
            (exp4_cbbb_eq_caab_cca_mod_lcs5 a b).symm⟩
  exact ⟨hG0, hG1, hG2, hG3, hG4⟩

/-- **Theorem (`exp4_2gen_lcs5_eq_lcs6`)**:
    In ANY 2-generated exponent-4 group `G = ⟨a, b⟩`:
    **`γ_6(G) = γ_7(G)`** (`∀ x, (lcs G 5).carrier x ↔ (lcs G 6).carrier x`)! -/
theorem exp4_2gen_lcs5_eq_lcs6 (a b : G)
    (hgen : ∀ g : G, ∃ w : List (Fin ([a, b] : List G).length), evalGenList4 [a, b] w = g) :
    ∀ x : G, (lcs G 5).carrier x ↔ (lcs G 6).carrier x := by
  have ⟨_, _, _, _, hG4⟩ := exp4_2gen_lcs4_gen a b hgen
  have hG5 := lcs_factor_gen_step 4 [a, b] _ hgen hG4
  intro x
  refine ⟨fun hx => ?_, lcs_antitone 5 x⟩
  rcases hG5.2 x hx with ⟨w, hw⟩
  have hw1 : quotMk (lcs_normal 6) (evalGenList4 _ w) = 1 := by
    clear hw
    induction w with
    | nil => rfl
    | cons i ws ih =>
      change quotMk (lcs_normal 6) ((_ : List G).get i) *
          quotMk (lcs_normal 6) (evalGenList4 _ ws) = 1
      rw [ih, mul_one]
      have hmem := List.get_mem _ i
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h <;> rw [h]
      · exact exp4_caab_a_eq_one_mod_lcs6 a b
      · exact exp4_caab_b_eq_one_mod_lcs6 a b
      · exact exp4_cca_a_eq_one_mod_lcs6 a b
      · exact exp4_cca_b_eq_one_mod_lcs6 a b
  have hx1 : quotMk (lcs_normal 6) x = 1 :=
    ((quotMk_eq_iff (lcs_normal 6) _ _).mpr hw).symm.trans hw1
  have hm := (quotMk_eq_iff (lcs_normal 6) 1 x).mp hx1.symm
  rw [inv_one, one_mul] at hm
  exact hm

/-- **Theorem (`exp4_2gen_lcs_stabilizes`)**:
    In ANY 2-generated exponent-4 group `G = ⟨a, b⟩`, the lower central series
    stabilizes at `γ_6`:
    **`∀ k ≥ 5, ∀ x : G, (lcs G k).carrier x ↔ (lcs G 5).carrier x`**! -/
theorem exp4_2gen_lcs_stabilizes (a b : G)
    (hgen : ∀ g : G, ∃ w : List (Fin ([a, b] : List G).length), evalGenList4 [a, b] w = g) :
    ∀ k : Nat, 5 ≤ k → ∀ x : G, (lcs G k).carrier x ↔ (lcs G 5).carrier x :=
  lcs_stabilizes_of_step (fun x hx => (exp4_2gen_lcs5_eq_lcs6 a b hgen x).mp hx)

/-- **Theorem (`exp4_2gen_lcs5_cover_4096`)**:
    In ANY 2-generated exponent-4 group `G = ⟨a, b⟩`, there is an explicit finite
    coset cover of `G` modulo `lcs G 5` (`γ_6(G)`) of cardinality **exactly `4096 = 2^12`**! -/
theorem exp4_2gen_lcs5_cover_4096 (a b : G)
    (hgen : ∀ g : G, ∃ w : List (Fin ([a, b] : List G).length), evalGenList4 [a, b] w = g) :
    ∃ L : List G, L.length = 4096 ∧ ∀ g : G, ∃ r ∈ L, (lcs G 5).carrier (r⁻¹ * g) := by
  have ⟨hG0, hG1, hG2, hG3, hG4⟩ := exp4_2gen_lcs4_gen a b hgen
  -- Factor 0: |G / γ_2| ≤ 4^2 = 16
  rcases lcs_factor_cover_step 0 [a, b] hG0.1 hG0.2 with ⟨L0, hlen0, hcov0⟩
  -- Factor 1: |γ_2 / γ_3| ≤ 2^1 = 2
  rcases exp4_lcs_factor_cover_exp2 1 (by decide) _ hG1.1 hG1.2 with ⟨L1, hlen1, hcov1⟩
  -- Factor 2: |γ_3 / γ_4| ≤ 2^2 = 4
  rcases exp4_lcs_factor_cover_exp2 2 (by decide) _ hG2.1 hG2.2 with ⟨L2, hlen2, hcov2⟩
  -- Factor 3: |γ_4 / γ_5| ≤ 2^3 = 8
  rcases exp4_lcs_factor_cover_exp2 3 (by decide) _ hG3.1 hG3.2 with ⟨L3, hlen3, hcov3⟩
  -- Factor 4: |γ_5 / γ_6| ≤ 2^2 = 4
  rcases exp4_lcs_factor_cover_exp2 4 (by decide) _ hG4.1 hG4.2 with ⟨L4, hlen4, hcov4⟩
  rcases cover_compose (lcs G 1) (lcs G 2) L0 L1
    (fun g => hcov0 g trivial) hcov1 with ⟨C2, hC2len, hC2⟩
  rcases cover_compose (lcs G 2) (lcs G 3) C2 L2 hC2 hcov2 with ⟨C3, hC3len, hC3⟩
  rcases cover_compose (lcs G 3) (lcs G 4) C3 L3 hC3 hcov3 with ⟨C4, hC4len, hC4⟩
  rcases cover_compose (lcs G 4) (lcs G 5) C4 L4 hC4 hcov4 with ⟨C5, hC5len, hC5⟩
  refine ⟨C5, ?_, hC5⟩
  rw [hC5len, hC4len, hC3len, hC2len, hlen0, hlen1, hlen2, hlen3, hlen4]
  simp only [List.length_cons, List.length_nil]

/-- **Restricted Burnside Theorem `R_2_4_order_le_4096`**:
    For ANY 2-generated exponent-4 group `G = ⟨a, b⟩` and ANY `k : Nat`,
    the quotient `G / lcs G k` is covered by an explicit finite list of cardinality
    **at most `4096 = 2^12`** (exact `= 4096` for all `k ≥ 5`!). -/
theorem R_2_4_order_le_4096 (a b : G)
    (hgen : ∀ g : G, ∃ w : List (Fin ([a, b] : List G).length), evalGenList4 [a, b] w = g)
    (k : Nat) :
    ∃ L : List (QuotG (lcs G k) (lcs_normal k)),
      L.length = 4096 ∧ ∀ q : QuotG (lcs G k) (lcs_normal k), q ∈ L := by
  rcases exp4_2gen_lcs5_cover_4096 a b hgen with ⟨C5, hlen, hcov⟩
  have hle : ∀ x : G, (lcs G 5).carrier x → (lcs G k).carrier x := by
    by_cases hk : 5 ≤ k
    · exact fun x hx => (exp4_2gen_lcs_stabilizes a b hgen k hk x).mpr hx
    · exact fun x hx => lcs_le_of_le (by omega) hx
  refine ⟨C5.map (quotMk (lcs_normal k)), ?_, ?_⟩
  · rw [List.length_map, hlen]
  · intro q
    refine Quotient.inductionOn q fun g => ?_
    rcases hcov g with ⟨r, hr, hmem⟩
    have heq : quotMk (lcs_normal k) r = quotMk (lcs_normal k) g :=
      (quotMk_eq_iff (lcs_normal k) r g).mpr (hle _ hmem)
    change quotMk (lcs_normal k) g ∈ C5.map (quotMk (lcs_normal k))
    rw [← heq]
    exact List.mem_map_of_mem hr

/-- **Corollary (`B_2_4_finite_of_nilpotent`)**:
    ANY nilpotent 2-generated exponent-4 group `G = ⟨a, b⟩` (of ANY nilpotency class `c`!)
    has order **at most `4096 = 2^12`**! -/
theorem B_2_4_finite_of_nilpotent (a b : G)
    (hgen : ∀ g : G, ∃ w : List (Fin ([a, b] : List G).length), evalGenList4 [a, b] w = g)
    (c : Nat) (htriv : ∀ x : G, (lcs G c).carrier x → x = 1) :
    ∃ L : List G, L.length = 4096 ∧ ∀ g : G, g ∈ L := by
  have htriv5 : ∀ x : G, (lcs G 5).carrier x → x = 1 := by
    intro x hx
    apply htriv
    by_cases hc : 5 ≤ c
    · exact (exp4_2gen_lcs_stabilizes a b hgen c hc x).mpr hx
    · exact lcs_le_of_le (by omega) hx
  rcases exp4_2gen_lcs5_cover_4096 a b hgen with ⟨C5, hlen, hcov⟩
  refine ⟨C5, hlen, fun g => ?_⟩
  rcases hcov g with ⟨r, hr, hmem⟩
  have heq : r⁻¹ * g = 1 := htriv5 _ hmem
  have hgr : r = g := by
    calc r = r * 1 := (mul_one r).symm
      _ = r * (r⁻¹ * g) := by rw [heq]
      _ = (r * r⁻¹) * g := (mul_assoc _ _ _).symm
      _ = g := by rw [mul_right_inv, one_mul]
  exact hgr ▸ hr

end RestrictedBurnsideR24
end BurnsideFiniteness

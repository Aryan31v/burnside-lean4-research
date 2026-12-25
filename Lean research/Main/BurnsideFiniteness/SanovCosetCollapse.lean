/-
  SanovCosetCollapse.lean - General left-coset 3-to-1 collapse law for
  Sanov extensions ⟨H, a⟩ (a^2 ∈ H) in arbitrary exponent-4 groups.

  Pure Lean 4.37.0 kernel-verified (no Mathlib, zero sorry, zero native_decide).

  Key Discovery:
  For ANY a, b, c in an exponent-4 group:
    a * b * a * c * a = b⁻¹ * a⁻¹ * b⁻¹ * (a⁻¹ * (b⁻¹ * c) * a)
                      = (b⁻¹ * a²) * a * (b⁻¹ * (a² * conj a (b⁻¹ * c) * a²))
  Whenever `b⁻¹ * c ∈ N = H ∩ a⁻¹ H a` (i.e., `b` and `c` lie in the SAME left
  coset of `N` in `H`), `a * b * a * c * a` collapses from 3 `a`'s to 1 `a`
  with all outer factors in `H`!

  Also proves:
  - `sanov_evalAlt_left_coset_collapse`: -2 length collapse on `evalAlt`.
  - `sanov_conj_ainv_eq_sq_conj`: `conj a⁻¹ x = a² * conj a x * a²` in exponent 4.
  - `isCosetReduced H a hs`: no middle element in `N`, no adjacent `b, c` with `b⁻¹ * c ∈ N`.
  - `sanov_reduce_to_coset_reduced`: strong induction reducing every alternating word
    in `⟨H, a⟩` to a coset-reduced word of no greater length.
  - `sanov_conj_ainv_eq_conj_of_central_sq`: when `a²` commutes with `h`, `conj a⁻¹ h = conj a h`.
-/
import CoreGroup
import Exp4
import SanovStep
import SanovNormalForm
import SanovAltWords
import SanovSubgrpChain
import SanovCosetPush

namespace BurnsideFiniteness

section CosetCollapse
variable {G : Type u} [Exp4Group G]

/-- In any exponent-4 group, `a⁻¹ * x * a = a² * conj a x * a²`. -/
theorem sanov_ainv_mul_a_eq_sq_conj (a x : G) :
    a⁻¹ * x * a = (a * a) * conj a x * (a * a) := by
  unfold conj
  calc a⁻¹ * x * a
      = ((a * a) * a) * x * (a⁻¹ * (a * a)) := by
          rw [← exp4_inv_eq_mul3 a]
          have ha : a⁻¹ * (a * a) = a := by
            rw [← mul_assoc, mul_left_inv, one_mul]
          rw [ha]
    _ = (a * a) * (a * x * a⁻¹) * (a * a) := by simp only [mul_assoc]

/-- Same identity written with `conj a⁻¹`. -/
theorem sanov_conj_ainv_eq_sq_conj (a x : G) :
    conj a⁻¹ x = (a * a) * conj a x * (a * a) := by
  unfold conj
  rw [inv_inv]
  exact sanov_ainv_mul_a_eq_sq_conj a x

/-- When `a²` commutes with `x`, `conj a⁻¹ x = conj a x`. -/
theorem sanov_conj_ainv_eq_conj_of_central_sq {a x : G} (hc : (a * a) * x = x * (a * a)) :
    conj a⁻¹ x = conj a x := by
  have h1 : conj a (conj a x) = x := sanov_conj_involution_of_central_sq hc
  calc conj a⁻¹ x
      = conj a⁻¹ (conj a (conj a x)) := by rw [h1]
    _ = conj (a⁻¹ * a) (conj a x) := by rw [conj_comp]
    _ = conj 1 (conj a x) := by rw [mul_left_inv]
    _ = conj a x := conj_id (conj a x)

/-- **General Left-Coset 3-to-1 Collapse Identity**:
    For ALL `a, b, c : G` in ANY exponent-4 group:
    `a * b * a * c * a = b⁻¹ * a⁻¹ * b⁻¹ * (a⁻¹ * (b⁻¹ * c) * a)`. -/
theorem sanov_same_left_coset_collapse (a b c : G) :
    a * b * a * c * a = b⁻¹ * a⁻¹ * b⁻¹ * (a⁻¹ * (b⁻¹ * c) * a) := by
  calc a * b * a * c * a
      = (a * b * a) * c * a := by simp only [mul_assoc]
    _ = (b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹) * c * a := by rw [sanov_aba a b]
    _ = b⁻¹ * a⁻¹ * b⁻¹ * (a⁻¹ * (b⁻¹ * c) * a) := by simp only [mul_assoc]

/-- Positive-`a` form of the general left-coset 3-to-1 collapse:
    `a * b * a * c * a = (b⁻¹ * a²) * a * (b⁻¹ * (a² * conj a (b⁻¹ * c) * a²))`. -/
theorem sanov_same_left_coset_collapse_pos (a b c : G) :
    a * b * a * c * a =
      (b⁻¹ * (a * a)) * a * (b⁻¹ * ((a * a) * conj a (b⁻¹ * c) * (a * a))) := by
  rw [sanov_same_left_coset_collapse a b c, sanov_ainv_mul_a_eq_sq_conj a (b⁻¹ * c)]
  rw [exp4_inv_eq_mul3 a]
  simp only [mul_assoc]

/-- **Length-Dropping (-2) Left-Coset Collapse on `evalAlt`**:
    Whenever `b⁻¹ * c ∈ normInter H a`, `evalAlt a h0 (b :: c :: h2 :: hs)` collapses
    strictly by 2 in `a`-length with all factors remaining in `H`! -/
theorem sanov_evalAlt_left_coset_collapse (a h0 b c h2 : G) (hs : List G) :
    evalAlt a h0 (b :: c :: h2 :: hs) =
      evalAlt a (h0 * (b⁻¹ * (a * a)))
        ((b⁻¹ * ((a * a) * conj a (b⁻¹ * c) * (a * a)) * h2) :: hs) := by
  simp only [evalAlt]
  calc h0 * a * (b * a * (c * a * evalAlt a h2 hs))
      = h0 * (a * b * a * c * a) * evalAlt a h2 hs := by simp only [mul_assoc]
    _ = h0 * ((b⁻¹ * (a * a)) * a * (b⁻¹ * ((a * a) * conj a (b⁻¹ * c) * (a * a)))) *
          evalAlt a h2 hs := by rw [sanov_same_left_coset_collapse_pos a b c]
    _ = (h0 * (b⁻¹ * (a * a))) * a *
          ((b⁻¹ * ((a * a) * conj a (b⁻¹ * c) * (a * a))) * evalAlt a h2 hs) := by
          simp only [mul_assoc]
    _ = (h0 * (b⁻¹ * (a * a))) * a *
          evalAlt a (b⁻¹ * ((a * a) * conj a (b⁻¹ * c) * (a * a)) * h2) hs := by
          rw [evalAlt_mul_left]

/-- A tail list `hs` is **coset-reduced** relative to `N = normInter H a` if:
    - no middle element lies in `N`, and
    - no two adjacent middle elements lie in the same left coset of `N` (`b⁻¹ * c ∉ N`). -/
def isCosetReduced (H : Subgrp G) (a : G) : List G → Prop
  | [] => True
  | [_] => True
  | b :: c :: hs =>
      ¬(normInter H a).carrier b ∧
      (match hs with
       | [] => True
       | _ :: _ => ¬(normInter H a).carrier (b⁻¹ * c)) ∧
      isCosetReduced H a (c :: hs)

/-- **General Left-Coset Reduction Theorem**:
    For ANY subgroup `H` with `a^2 ∈ H`, every alternating word `evalAlt a h0 hs`
    equals a **coset-reduced** word `evalAlt a h0' hs'` with `h0' ∈ H`, `hs' ⊆ H`,
    and `hs'.length ≤ hs.length`! -/
theorem sanov_reduce_to_coset_reduced {H : Subgrp G} {a : G} (ha2 : H.carrier (a * a))
    (h0 : G) (hs : List G)
    (hh0 : H.carrier h0) (hhs : ∀ h ∈ hs, H.carrier h) :
    ∃ (h0' : G) (hs' : List G),
      H.carrier h0' ∧ (∀ h ∈ hs', H.carrier h) ∧
      hs'.length ≤ hs.length ∧ isCosetReduced H a hs' ∧
      evalAlt a h0 hs = evalAlt a h0' hs' := by
  have main : ∀ (n : Nat) (h0 : G) (l : List G), l.length ≤ n →
      H.carrier h0 → (∀ h ∈ l, H.carrier h) →
      ∃ (h0' : G) (hs' : List G),
        H.carrier h0' ∧ (∀ h ∈ hs', H.carrier h) ∧
        hs'.length ≤ l.length ∧ isCosetReduced H a hs' ∧
        evalAlt a h0 l = evalAlt a h0' hs' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro h0 l hlen_n hh0 hhs
      match l with
      | [] => exact ⟨h0, [], hh0, (fun _ hm => nomatch hm), Nat.le_refl _, trivial, rfl⟩
      | [h1] => exact ⟨h0, [h1], hh0, hhs, Nat.le_refl _, trivial, rfl⟩
      | b :: c :: rest =>
        have hb : H.carrier b := hhs b (by simp)
        have hc : H.carrier c := hhs c (by simp)
        have hrest : ∀ h ∈ rest, H.carrier h := fun h hm => hhs h (by simp [hm])
        by_cases hbN : (normInter H a).carrier b
        · -- `b ∈ N`, collapse `a * b * a` by -2!
          have heq := sanov_collapse_conj_middle a h0 b c rest
          rcases ih rest.length (by simp at hlen_n; omega)
            (h0 * (conj a b * (a * a)) * c) rest (Nat.le_refl _)
            (H.mul_mem (H.mul_mem hh0 (H.mul_mem hbN.2 ha2)) hc) hrest
            with ⟨r0, rs, hr0, hrs, hlen, hred, heq2⟩
          exact ⟨r0, rs, hr0, hrs, by simp at hlen ⊢; omega, hred, heq.trans heq2⟩
        · match rest with
          | [] =>
            exact ⟨h0, [b, c], hh0, hhs, Nat.le_refl _, ⟨hbN, trivial, trivial⟩, rfl⟩
          | h2 :: rest' =>
            have hh2 : H.carrier h2 := hrest h2 (by simp)
            have hrest' : ∀ h ∈ rest', H.carrier h := fun h hm => hrest h (by simp [hm])
            by_cases hbcN : (normInter H a).carrier (b⁻¹ * c)
            · -- `b⁻¹ * c ∈ N`, collapse `a * b * a * c * a` by -2!
              have hmid_mem : H.carrier (b⁻¹ * ((a * a) * conj a (b⁻¹ * c) * (a * a)) * h2) :=
                H.mul_mem
                  (H.mul_mem (H.inv_mem hb)
                    (H.mul_mem (H.mul_mem ha2 hbcN.2) ha2))
                  hh2
              have heq := sanov_evalAlt_left_coset_collapse a h0 b c h2 rest'
              rcases ih ((b⁻¹ * ((a * a) * conj a (b⁻¹ * c) * (a * a)) * h2) :: rest').length
                (by simp at hlen_n ⊢; omega)
                (h0 * (b⁻¹ * (a * a)))
                ((b⁻¹ * ((a * a) * conj a (b⁻¹ * c) * (a * a)) * h2) :: rest')
                (Nat.le_refl _)
                (H.mul_mem hh0 (H.mul_mem (H.inv_mem hb) ha2))
                (by intro h hm; simp only [List.mem_cons] at hm
                    rcases hm with rfl | hm
                    · exact hmid_mem
                    · exact hrest' h hm)
                with ⟨r0, rs, hr0, hrs, hlen, hred, heq2⟩
              exact ⟨r0, rs, hr0, hrs, by simp at hlen ⊢; omega, hred, heq.trans heq2⟩
            · -- Reduce the tail `h2 :: rest'` with head `c`
              rcases ih (h2 :: rest').length (by simp at hlen_n ⊢; omega)
                c (h2 :: rest') (Nat.le_refl _) hc hrest
                with ⟨r0, rs, hr0, hrs, hlen, hred, heq⟩
              have hrew : evalAlt a h0 (b :: c :: h2 :: rest') = evalAlt a h0 (b :: r0 :: rs) := by
                change h0 * a * (b * a * evalAlt a c (h2 :: rest')) =
                  h0 * a * (b * a * evalAlt a r0 rs)
                rw [heq]
              by_cases hshr : rs.length < (h2 :: rest').length
              · rcases ih (b :: r0 :: rs).length (by simp at hlen_n hshr ⊢; omega)
                  h0 (b :: r0 :: rs) (Nat.le_refl _) hh0
                  (by intro h hm; simp only [List.mem_cons] at hm
                      rcases hm with rfl | rfl | hm
                      · exact hb
                      · exact hr0
                      · exact hrs h hm)
                  with ⟨s0, ss, hs0, hss, hlen2, hred2, heq2⟩
                exact ⟨s0, ss, hs0, hss, by simp at hlen2 hshr ⊢; omega, hred2, hrew.trans heq2⟩
              · cases rs with
                | nil => simp at hshr
                | cons r1 rs' =>
                  have hr1 : H.carrier r1 := hrs r1 (by simp)
                  have hrs' : ∀ h ∈ rs', H.carrier h := fun h hm => hrs h (by simp [hm])
                  by_cases hr0N : (normInter H a).carrier r0
                  · have hcol : evalAlt a h0 (b :: r0 :: r1 :: rs') =
                        h0 * a * evalAlt a (b * (conj a r0 * (a * a)) * r1) rs' := by
                      change h0 * a * evalAlt a b (r0 :: r1 :: rs') = _
                      rw [sanov_collapse_conj_middle a b r0 r1 rs']
                    rcases ih ((b * (conj a r0 * (a * a)) * r1) :: rs').length
                      (by simp at hlen_n hlen ⊢; omega)
                      h0 ((b * (conj a r0 * (a * a)) * r1) :: rs') (Nat.le_refl _) hh0
                      (by intro h hm; simp only [List.mem_cons] at hm
                          rcases hm with rfl | hm
                          · exact H.mul_mem (H.mul_mem hb (H.mul_mem hr0N.2 ha2)) hr1
                          · exact hrs' h hm)
                      with ⟨s0, ss, hs0, hss, hlen2, hred2, heq2⟩
                    exact ⟨s0, ss, hs0, hss, by simp at hlen hlen2 ⊢; omega, hred2,
                      (hrew.trans hcol).trans heq2⟩
                  · by_cases hbr0N : (normInter H a).carrier (b⁻¹ * r0)
                    · have hmid_mem : H.carrier (b⁻¹ * ((a * a) * conj a (b⁻¹ * r0) * (a * a)) * r1) :=
                        H.mul_mem
                          (H.mul_mem (H.inv_mem hb)
                            (H.mul_mem (H.mul_mem ha2 hbr0N.2) ha2))
                          hr1
                      have hcol := sanov_evalAlt_left_coset_collapse a h0 b r0 r1 rs'
                      rcases ih ((b⁻¹ * ((a * a) * conj a (b⁻¹ * r0) * (a * a)) * r1) :: rs').length
                        (by simp at hlen_n hlen ⊢; omega)
                        (h0 * (b⁻¹ * (a * a)))
                        ((b⁻¹ * ((a * a) * conj a (b⁻¹ * r0) * (a * a)) * r1) :: rs')
                        (Nat.le_refl _)
                        (H.mul_mem hh0 (H.mul_mem (H.inv_mem hb) ha2))
                        (by intro h hm; simp only [List.mem_cons] at hm
                            rcases hm with rfl | hm
                            · exact hmid_mem
                            · exact hrs' h hm)
                        with ⟨s0, ss, hs0, hss, hlen2, hred2, heq2⟩
                      exact ⟨s0, ss, hs0, hss, by simp at hlen hlen2 ⊢; omega, hred2,
                        (hrew.trans hcol).trans heq2⟩
                    · -- Check `r0` vs `r1` when `rs'` is nonempty
                      cases rs' with
                      | nil =>
                        refine ⟨h0, [b, r0, r1], hh0, ?_, by simp at hlen ⊢, ?_, hrew⟩
                        · intro h hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                          rcases hm with rfl | rfl | rfl
                          · exact hb
                          · exact hr0
                          · exact hr1
                        · exact ⟨hbN, hbr0N, ⟨hr0N, trivial, trivial⟩⟩
                      | cons r2 rs'' =>
                        have hr2 : H.carrier r2 := hrs' r2 (by simp)
                        have hrs'' : ∀ h ∈ rs'', H.carrier h := fun h hm => hrs' h (by simp [hm])
                        by_cases hr0r1N : (normInter H a).carrier (r0⁻¹ * r1)
                        · have hmid_mem : H.carrier (r0⁻¹ * ((a * a) * conj a (r0⁻¹ * r1) * (a * a)) * r2) :=
                            H.mul_mem
                              (H.mul_mem (H.inv_mem hr0)
                                (H.mul_mem (H.mul_mem ha2 hr0r1N.2) ha2))
                              hr2
                          have hcol : evalAlt a h0 (b :: r0 :: r1 :: r2 :: rs'') =
                              h0 * a * evalAlt a (b * (r0⁻¹ * (a * a)))
                                ((r0⁻¹ * ((a * a) * conj a (r0⁻¹ * r1) * (a * a)) * r2) :: rs'') := by
                            change h0 * a * evalAlt a b (r0 :: r1 :: r2 :: rs'') = _
                            rw [sanov_evalAlt_left_coset_collapse a b r0 r1 r2 rs'']
                          rcases ih ((b * (r0⁻¹ * (a * a))) ::
                            (r0⁻¹ * ((a * a) * conj a (r0⁻¹ * r1) * (a * a)) * r2) :: rs'').length
                            (by simp at hlen_n hlen ⊢; omega)
                            h0 ((b * (r0⁻¹ * (a * a))) ::
                              (r0⁻¹ * ((a * a) * conj a (r0⁻¹ * r1) * (a * a)) * r2) :: rs'')
                            (Nat.le_refl _) hh0
                            (by intro h hm; simp only [List.mem_cons] at hm
                                rcases hm with rfl | rfl | hm
                                · exact H.mul_mem hb (H.mul_mem (H.inv_mem hr0) ha2)
                                · exact hmid_mem
                                · exact hrs'' h hm)
                            with ⟨s0, ss, hs0, hss, hlen2, hred2, heq2⟩
                          exact ⟨s0, ss, hs0, hss, by simp at hlen hlen2 ⊢; omega, hred2,
                            (hrew.trans hcol).trans heq2⟩
                        · refine ⟨h0, b :: r0 :: r1 :: r2 :: rs'', hh0, ?_, by simp at hlen ⊢; omega, ?_, hrew⟩
                          · intro h hm; simp only [List.mem_cons] at hm
                            rcases hm with rfl | rfl | rfl | rfl | hm
                            · exact hb
                            · exact hr0
                            · exact hr1
                            · exact hr2
                            · exact hrs'' h hm
                          · exact ⟨hbN, hbr0N, ⟨hr0N, hr0r1N, hred⟩⟩
  exact main hs.length h0 hs (Nat.le_refl _) hh0 hhs

end CosetCollapse

end BurnsideFiniteness

/-
  SanovAltWords.lean - Core Sanov (1940) alternating-word collapse laws and
  reduction to Sanov-reduced normal form for ⟨H, a⟩ with a^2 ∈ H.
  Pure Lean 4.37.0 kernel-verified (no Mathlib, zero sorry, zero native_decide).

  Proves:
  1. `sanov_ahaha_collapse`: for ALL a, h in any exponent-4 group,
       a * h * a * h * a = h⁻¹ * a⁻¹ * h⁻¹ = (h⁻¹ * a^2) * a * h⁻¹
     (reduces 3 occurrences of `a` down to 1!).
  2. `sanov_ahaha_sq_collapse`:
       a * h * a * (h * a^2) * a = (h⁻¹ * a^2) * a * (h⁻¹ * a^2)
     (also reduces 3 occurrences of `a` down to 1!).
  3. `sanov_collapse_sq_middle`, `sanov_collapse_same_middle`,
     `sanov_collapse_same_sq_middle`: length-dropping (-2) rewrites on `evalAlt`.
  4. `sanov_collapse_normalizer_middle`: if `conj a h ∈ H`, `a * h * a ∈ H`,
     dropping any middle element of `H ∩ a⁻¹ H a` by 2.
  5. `isSanovReduced` + `sanov_reduce_to_reduced`: every alternating word in
     `⟨H, a⟩` reduces to a Sanov-reduced word of no greater length (strong induction).
  6. `sanov_ext_of_order_le_2`: COMPLETE finiteness theorem for `⟨H, a⟩` whenever
     `|H| ≤ 2` and `a^2 ∈ H` (covers both `D_8` when `a^2 = 1` AND `Q_8` when `a^2 = h`,
     proving `|⟨H, a⟩| ≤ 8` in pure Lean 4!).
-/
import CoreGroup
import Exp4
import SanovStep

namespace BurnsideFiniteness

section AltWordCollapse
variable {G : Type u} [Exp4Group G]

/-- **Sanov's Core 3-to-1 Collapse Identity**:
    In ANY exponent-4 group, for ALL `a, h : G`:
    `a * h * a * h * a = h⁻¹ * a⁻¹ * h⁻¹`. -/
theorem sanov_ahaha_collapse (a h : G) :
    a * h * a * h * a = h⁻¹ * a⁻¹ * h⁻¹ := by
  calc a * h * a * h * a
      = (a * h * a) * h * a := by simp only [mul_assoc]
    _ = (h⁻¹ * a⁻¹ * h⁻¹ * a⁻¹ * h⁻¹) * h * a := by rw [sanov_aba a h]
    _ = h⁻¹ * a⁻¹ * h⁻¹ * a⁻¹ * (h⁻¹ * h) * a := by simp only [mul_assoc]
    _ = h⁻¹ * a⁻¹ * h⁻¹ * (a⁻¹ * a) := by rw [mul_left_inv, mul_one]; simp only [mul_assoc]
    _ = h⁻¹ * a⁻¹ * h⁻¹ := by rw [mul_left_inv, mul_one]

/-- Same collapse expressed with positive `a` using `a⁻¹ = a^2 * a`. -/
theorem sanov_ahaha_collapse_pos (a h : G) :
    a * h * a * h * a = (h⁻¹ * (a * a)) * a * h⁻¹ := by
  rw [sanov_ahaha_collapse a h, exp4_inv_eq_mul3 a]
  simp only [mul_assoc]

/-- **Sanov's Square-Shifted 3-to-1 Collapse Identity**:
    `a * h * a * (h * a^2) * a = h⁻¹ * a⁻¹ * h⁻¹ * a^2`. -/
theorem sanov_ahaha_sq_collapse (a h : G) :
    a * h * a * (h * (a * a)) * a = h⁻¹ * a⁻¹ * h⁻¹ * (a * a) := by
  calc a * h * a * (h * (a * a)) * a
      = (a * h * a * h * a) * (a * a) := by simp only [mul_assoc]
    _ = (h⁻¹ * a⁻¹ * h⁻¹) * (a * a) := by rw [sanov_ahaha_collapse a h]

/-- Same square-shifted collapse expressed with positive `a`. -/
theorem sanov_ahaha_sq_collapse_pos (a h : G) :
    a * h * a * (h * (a * a)) * a = (h⁻¹ * (a * a)) * a * (h⁻¹ * (a * a)) := by
  rw [sanov_ahaha_sq_collapse a h, exp4_inv_eq_mul3 a]
  simp only [mul_assoc]

/-- **Collapse Rule (middle = `a^2`)**: `a * a^2 * a = a^4 = 1`, dropping length by 2. -/
theorem sanov_collapse_sq_middle (a h0 h2 : G) (hs : List G) :
    evalAlt a h0 ((a * a) :: h2 :: hs) = evalAlt a (h0 * h2) hs := by
  simp only [evalAlt]
  calc h0 * a * (a * a * a * evalAlt a h2 hs)
      = h0 * (a * a * a * a) * evalAlt a h2 hs := by simp only [mul_assoc]
    _ = h0 * 1 * evalAlt a h2 hs := by rw [exp4_mul4 a]
    _ = h0 * evalAlt a h2 hs := by rw [mul_one]
    _ = evalAlt a (h0 * h2) hs := by rw [evalAlt_mul_left]

/-- **Collapse Rule (repeated adjacent middle `h, h`)**:
    `evalAlt a h0 (h :: h :: h2 :: hs)` drops length by **2**! -/
theorem sanov_collapse_same_middle (a h0 h h2 : G) (hs : List G) :
    evalAlt a h0 (h :: h :: h2 :: hs) =
      evalAlt a (h0 * (h⁻¹ * (a * a))) ((h⁻¹ * h2) :: hs) := by
  simp only [evalAlt]
  calc h0 * a * (h * a * (h * a * evalAlt a h2 hs))
      = h0 * (a * h * a * h * a) * evalAlt a h2 hs := by simp only [mul_assoc]
    _ = h0 * ((h⁻¹ * (a * a)) * a * h⁻¹) * evalAlt a h2 hs := by
          rw [sanov_ahaha_collapse_pos a h]
    _ = (h0 * (h⁻¹ * (a * a))) * a * (h⁻¹ * evalAlt a h2 hs) := by simp only [mul_assoc]
    _ = (h0 * (h⁻¹ * (a * a))) * a * evalAlt a (h⁻¹ * h2) hs := by
          rw [evalAlt_mul_left]

/-- **Collapse Rule (adjacent middle `h, h * a^2`)**:
    `evalAlt a h0 (h :: (h * a^2) :: h2 :: hs)` drops length by **2**! -/
theorem sanov_collapse_same_sq_middle (a h0 h h2 : G) (hs : List G) :
    evalAlt a h0 (h :: (h * (a * a)) :: h2 :: hs) =
      evalAlt a (h0 * (h⁻¹ * (a * a))) ((h⁻¹ * (a * a) * h2) :: hs) := by
  simp only [evalAlt]
  calc h0 * a * (h * a * ((h * (a * a)) * a * evalAlt a h2 hs))
      = h0 * (a * h * a * (h * (a * a)) * a) * evalAlt a h2 hs := by simp only [mul_assoc]
    _ = h0 * ((h⁻¹ * (a * a)) * a * (h⁻¹ * (a * a))) * evalAlt a h2 hs := by
          rw [sanov_ahaha_sq_collapse_pos a h]
    _ = (h0 * (h⁻¹ * (a * a))) * a * ((h⁻¹ * (a * a)) * evalAlt a h2 hs) := by
          simp only [mul_assoc]
    _ = (h0 * (h⁻¹ * (a * a))) * a * evalAlt a (h⁻¹ * (a * a) * h2) hs := by
          rw [evalAlt_mul_left]

/-- **Collapse Rule (middle element in `H ∩ a⁻¹ H a`)**:
    If `conj a h ∈ H`, then `a * h * a = conj a h * a^2 ∈ H`, dropping length by **2**! -/
theorem sanov_collapse_conj_middle (a h0 h h2 : G) (hs : List G) :
    evalAlt a h0 (h :: h2 :: hs) =
      evalAlt a (h0 * (conj a h * (a * a)) * h2) hs := by
  simp only [evalAlt]
  have hrew : a * h * a = conj a h * (a * a) := by
    unfold conj
    calc a * h * a
        = a * h * (1 * a) := by rw [one_mul]
      _ = a * h * ((a⁻¹ * a) * a) := by rw [mul_left_inv]
      _ = a * h * a⁻¹ * (a * a) := by simp only [mul_assoc]
  calc h0 * a * (h * a * evalAlt a h2 hs)
      = h0 * (a * h * a) * evalAlt a h2 hs := by simp only [mul_assoc]
    _ = h0 * (conj a h * (a * a)) * evalAlt a h2 hs := by rw [hrew]
    _ = evalAlt a (h0 * (conj a h * (a * a)) * h2) hs := by
          rw [evalAlt_mul_left]

/-- A tail list `hs` of `H`-elements in `evalAlt a h0 hs` is **Sanov-reduced** if:
    - no middle element equals `1` or `a * a`, and
    - no two adjacent middle elements are equal or differ by right-multiplication by `a * a`. -/
def isSanovReduced (a : G) : List G → Prop
  | [] => True
  | [_] => True
  | h1 :: h2 :: hs =>
      h1 ≠ 1 ∧ h1 ≠ a * a ∧
      (match hs with
       | [] => True
       | _ :: _ => h1 ≠ h2 ∧ h2 ≠ h1 * (a * a)) ∧
      isSanovReduced a (h2 :: hs)

/-- **Sanov Reduction Theorem**:
    For ANY subgroup `H` with `a^2 ∈ H` (using classical decidability),
    every alternating word `evalAlt a h0 hs` with `h0 ∈ H` and `hs ⊆ H`
    equals a **Sanov-reduced** word `evalAlt a h0' hs'` with `h0' ∈ H`, `hs' ⊆ H`,
    and `hs'.length ≤ hs.length`. -/
theorem sanov_reduce_to_reduced {H : Subgrp G} {a : G} (ha2 : H.carrier (a * a))
    (h0 : G) (hs : List G)
    (hh0 : H.carrier h0) (hhs : ∀ h ∈ hs, H.carrier h) :
    ∃ (h0' : G) (hs' : List G),
      H.carrier h0' ∧ (∀ h ∈ hs', H.carrier h) ∧
      hs'.length ≤ hs.length ∧ isSanovReduced a hs' ∧
      evalAlt a h0 hs = evalAlt a h0' hs' := by
  have main : ∀ (n : Nat) (h0 : G) (l : List G), l.length ≤ n →
      H.carrier h0 → (∀ h ∈ l, H.carrier h) →
      ∃ (h0' : G) (hs' : List G),
        H.carrier h0' ∧ (∀ h ∈ hs', H.carrier h) ∧
        hs'.length ≤ l.length ∧ isSanovReduced a hs' ∧
        evalAlt a h0 l = evalAlt a h0' hs' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro h0 l hlen_n hh0 hhs
      match l with
      | [] => exact ⟨h0, [], hh0, (fun _ hm => nomatch hm), Nat.le_refl _, trivial, rfl⟩
      | [h1] => exact ⟨h0, [h1], hh0, hhs, Nat.le_refl _, trivial, rfl⟩
      | h1 :: h2 :: rest =>
        have hh1 : H.carrier h1 := hhs h1 (by simp)
        have hh2 : H.carrier h2 := hhs h2 (by simp)
        have hrest : ∀ h ∈ rest, H.carrier h := fun h hm => hhs h (by simp [hm])
        by_cases h1_eq_1 : h1 = 1
        · subst h1_eq_1
          have hsub := ih rest.length (by simp at hlen_n; omega)
            (h0 * (a * a) * h2) rest (Nat.le_refl _) (H.mul_mem (H.mul_mem hh0 ha2) hh2) hrest
          rcases hsub with ⟨r0, rs, hr0, hrs, hlen, hred, heq⟩
          refine ⟨r0, rs, hr0, hrs, by simp at hlen ⊢; omega, hred, ?_⟩
          rw [sanov_collapse_one a h0 h2 rest, heq]
        · by_cases h1_eq_sq : h1 = a * a
          · subst h1_eq_sq
            have hsub := ih rest.length (by simp at hlen_n; omega)
              (h0 * h2) rest (Nat.le_refl _) (H.mul_mem hh0 hh2) hrest
            rcases hsub with ⟨r0, rs, hr0, hrs, hlen, hred, heq⟩
            refine ⟨r0, rs, hr0, hrs, by simp at hlen ⊢; omega, hred, ?_⟩
            rw [sanov_collapse_sq_middle a h0 h2 rest, heq]
          · match rest with
            | [] =>
              exact ⟨h0, [h1, h2], hh0, hhs, Nat.le_refl _,
                ⟨h1_eq_1, h1_eq_sq, trivial, trivial⟩, rfl⟩
            | h3 :: rest' =>
              have hh3 : H.carrier h3 := hrest h3 (by simp)
              have hrest' : ∀ h ∈ rest', H.carrier h := fun h hm => hrest h (by simp [hm])
              -- First reduce the tail `h2 :: h3 :: rest'` as a word with head `h1`?
              -- No: recurse on `(1, h2 :: h3 :: rest')`? Wait: `h2` is the head of `h2 :: h3 :: rest'`!
              -- Even simpler: pull `h0 * a * h1` outside and recurse on `h2` and `h3 :: rest'`!
              -- Wait: if we first check collisions on `h1, h2` and then call `ih` on `h2 :: h3 :: rest'`
              -- with `h0 := 1`, we get `r0, rs` with `evalAlt a 1 (h2 :: h3 :: rest') = evalAlt a r0 rs`,
              -- which preserves `a * (h2 :: h3 :: rest')` via `r0` — only when `r0 = 1`?
              -- Use `main` on `h1 :: h2 :: h3 :: rest'` with head `1`? No, check `isSanovReduced` directly!
              by_cases h12 : h1 = h2
              · subst h12
                have htail_mem : ∀ h ∈ (h1⁻¹ * h3) :: rest', H.carrier h := by
                  intro h hm
                  simp only [List.mem_cons] at hm
                  rcases hm with rfl | hm
                  · exact H.mul_mem (H.inv_mem hh1) hh3
                  · exact hrest' h hm
                have hsub := ih (((h1⁻¹ * h3) :: rest').length) (by simp at hlen_n ⊢; omega)
                  (h0 * (h1⁻¹ * (a * a))) ((h1⁻¹ * h3) :: rest') (Nat.le_refl _)
                  (H.mul_mem hh0 (H.mul_mem (H.inv_mem hh1) ha2)) htail_mem
                rcases hsub with ⟨r0, rs, hr0, hrs, hlen, hred, heq⟩
                refine ⟨r0, rs, hr0, hrs, by simp at hlen ⊢; omega, hred, ?_⟩
                rw [sanov_collapse_same_middle a h0 h1 h3 rest', heq]
              · by_cases h2_sq : h2 = h1 * (a * a)
                · subst h2_sq
                  have htail_mem : ∀ h ∈ (h1⁻¹ * (a * a) * h3) :: rest', H.carrier h := by
                    intro h hm
                    simp only [List.mem_cons] at hm
                    rcases hm with rfl | hm
                    · exact H.mul_mem (H.mul_mem (H.inv_mem hh1) ha2) hh3
                    · exact hrest' h hm
                  have hsub := ih (((h1⁻¹ * (a * a) * h3) :: rest').length) (by simp at hlen_n ⊢; omega)
                    (h0 * (h1⁻¹ * (a * a))) ((h1⁻¹ * (a * a) * h3) :: rest') (Nat.le_refl _)
                    (H.mul_mem hh0 (H.mul_mem (H.inv_mem hh1) ha2)) htail_mem
                  rcases hsub with ⟨r0, rs, hr0, hrs, hlen, hred, heq⟩
                  refine ⟨r0, rs, hr0, hrs, by simp at hlen ⊢; omega, hred, ?_⟩
                  rw [sanov_collapse_same_sq_middle a h0 h1 h3 rest', heq]
                · -- Reduce the tail `h3 :: rest'` with head `h2`
                  have htail_sub := ih (h3 :: rest').length (by simp at hlen_n ⊢; omega)
                    h2 (h3 :: rest') (Nat.le_refl _) hh2 hrest
                  rcases htail_sub with ⟨r0, rs, hr0, hrs, hlen, hred, heq⟩
                  -- `evalAlt a h0 (h1 :: h2 :: h3 :: rest') = evalAlt a h0 (h1 :: r0 :: rs)`
                  have hrew : evalAlt a h0 (h1 :: h2 :: h3 :: rest') = evalAlt a h0 (h1 :: r0 :: rs) := by
                    change h0 * a * (h1 * a * evalAlt a h2 (h3 :: rest')) =
                      h0 * a * (h1 * a * evalAlt a r0 rs)
                    rw [heq]
                  -- Check if the tail strictly shrank
                  by_cases hshr : rs.length < (h3 :: rest').length
                  · have hnew_mem : ∀ h ∈ h1 :: r0 :: rs, H.carrier h := by
                      intro h hm
                      simp only [List.mem_cons] at hm
                      rcases hm with rfl | rfl | hm
                      · exact hh1
                      · exact hr0
                      · exact hrs h hm
                    have hsub2 := ih (h1 :: r0 :: rs).length (by simp at hlen_n hshr ⊢; omega)
                      h0 (h1 :: r0 :: rs) (Nat.le_refl _) hh0 hnew_mem
                    rcases hsub2 with ⟨s0, ss, hs0, hss, hlen2, hred2, heq2⟩
                    refine ⟨s0, ss, hs0, hss, by simp at hlen2 hshr ⊢; omega, hred2, ?_⟩
                    rw [hrew, heq2]
                  · -- Tail did not shrink, so `rs.length = (h3 :: rest').length ≥ 1`.
                    -- Check `r0` against `1, a*a, h1, h1*a*a`, and `rs.head`.
                    cases rs with
                    | nil => simp at hshr
                    | cons r1 rs' =>
                      have hr1 : H.carrier r1 := hrs r1 (by simp)
                      have hrs' : ∀ h ∈ rs', H.carrier h := fun h hm => hrs h (by simp [hm])
                      have hnew_len : (h1 :: r0 :: r1 :: rs').length ≤ (h1 :: h2 :: h3 :: rest').length := by
                        simp at hlen ⊢; omega
                      by_cases hr0_1 : r0 = 1
                      · subst r0
                        have hsub2 := ih rs'.length (by simp at hlen_n hlen ⊢; omega)
                          (h1 * (a * a) * r1) rs' (Nat.le_refl _)
                          (H.mul_mem (H.mul_mem hh1 ha2) hr1) hrs'
                        rcases hsub2 with ⟨s0, ss, hs0, hss, hlen2, hred2, heq2⟩
                        have hnew_mem : ∀ h ∈ s0 :: ss, H.carrier h := by
                          intro h hm; simp only [List.mem_cons] at hm
                          rcases hm with rfl | hm; exact hs0; exact hss h hm
                        have hsub3 := ih (s0 :: ss).length (by simp at hlen_n hlen hlen2 ⊢; omega)
                          h0 (s0 :: ss) (Nat.le_refl _) hh0 hnew_mem
                        rcases hsub3 with ⟨t0, ts, ht0, hts, hlen3, hred3, heq3⟩
                        refine ⟨t0, ts, ht0, hts, by simp at hlen hlen2 hlen3 ⊢; omega, hred3, ?_⟩
                        rw [hrew]
                        change h0 * a * evalAlt a h1 (1 :: r1 :: rs') = evalAlt a t0 ts
                        rw [sanov_collapse_one a h1 r1 rs', heq2]
                        exact heq3
                      · by_cases hr0_sq : r0 = a * a
                        · subst r0
                          have hsub2 := ih rs'.length (by simp at hlen_n hlen ⊢; omega)
                            (h1 * r1) rs' (Nat.le_refl _) (H.mul_mem hh1 hr1) hrs'
                          rcases hsub2 with ⟨s0, ss, hs0, hss, hlen2, hred2, heq2⟩
                          have hnew_mem : ∀ h ∈ s0 :: ss, H.carrier h := by
                            intro h hm; simp only [List.mem_cons] at hm
                            rcases hm with rfl | hm; exact hs0; exact hss h hm
                          have hsub3 := ih (s0 :: ss).length (by simp at hlen_n hlen hlen2 ⊢; omega)
                            h0 (s0 :: ss) (Nat.le_refl _) hh0 hnew_mem
                          rcases hsub3 with ⟨t0, ts, ht0, hts, hlen3, hred3, heq3⟩
                          refine ⟨t0, ts, ht0, hts, by simp at hlen hlen2 hlen3 ⊢; omega, hred3, ?_⟩
                          rw [hrew]
                          change h0 * a * evalAlt a h1 ((a * a) :: r1 :: rs') = evalAlt a t0 ts
                          rw [sanov_collapse_sq_middle a h1 r1 rs', heq2]
                          exact heq3
                        · by_cases h1r0 : h1 = r0
                          · subst r0
                            have htail2 : ∀ h ∈ (h1⁻¹ * r1) :: rs', H.carrier h := by
                              intro h hm; simp only [List.mem_cons] at hm
                              rcases hm with rfl | hm; exact H.mul_mem (H.inv_mem hh1) hr1; exact hrs' h hm
                            have hsub2 := ih (((h1⁻¹ * r1) :: rs').length) (by simp at hlen_n hlen ⊢; omega)
                              (h0 * (h1⁻¹ * (a * a))) ((h1⁻¹ * r1) :: rs') (Nat.le_refl _)
                              (H.mul_mem hh0 (H.mul_mem (H.inv_mem hh1) ha2)) htail2
                            rcases hsub2 with ⟨s0, ss, hs0, hss, hlen2, hred2, heq2⟩
                            refine ⟨s0, ss, hs0, hss, by simp at hlen hlen2 ⊢; omega, hred2, ?_⟩
                            rw [hrew, sanov_collapse_same_middle a h0 h1 r1 rs', heq2]
                          · by_cases hr0_h1sq : r0 = h1 * (a * a)
                            · subst r0
                              have htail2 : ∀ h ∈ (h1⁻¹ * (a * a) * r1) :: rs', H.carrier h := by
                                intro h hm; simp only [List.mem_cons] at hm
                                rcases hm with rfl | hm
                                · exact H.mul_mem (H.mul_mem (H.inv_mem hh1) ha2) hr1
                                · exact hrs' h hm
                              have hsub2 := ih (((h1⁻¹ * (a * a) * r1) :: rs').length)
                                (by simp at hlen_n hlen ⊢; omega)
                                (h0 * (h1⁻¹ * (a * a))) ((h1⁻¹ * (a * a) * r1) :: rs') (Nat.le_refl _)
                                (H.mul_mem hh0 (H.mul_mem (H.inv_mem hh1) ha2)) htail2
                              rcases hsub2 with ⟨s0, ss, hs0, hss, hlen2, hred2, heq2⟩
                              refine ⟨s0, ss, hs0, hss, by simp at hlen hlen2 ⊢; omega, hred2, ?_⟩
                              rw [hrew, sanov_collapse_same_sq_middle a h0 h1 r1 rs', heq2]
                            · -- Also check `r0` vs `r1` if `rs'` is nonempty
                              cases rs' with
                              | nil =>
                                refine ⟨h0, [h1, r0, r1], hh0, ?_, hnew_len, ?_, hrew⟩
                                · intro h hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                  rcases hm with rfl | rfl | rfl
                                  · exact hh1
                                  · exact hr0
                                  · exact hr1
                                · exact ⟨h1_eq_1, h1_eq_sq, ⟨h1r0, hr0_h1sq⟩,
                                    ⟨hr0_1, hr0_sq, trivial, trivial⟩⟩
                              | cons r2 rs'' =>
                                have hr2 : H.carrier r2 := hrs' r2 (by simp)
                                have hrs'' : ∀ h ∈ rs'', H.carrier h := fun h hm => hrs' h (by simp [hm])
                                by_cases hr0r1 : r0 = r1
                                · subst r1
                                  have htail2 : ∀ h ∈ (r0⁻¹ * r2) :: rs'', H.carrier h := by
                                    intro h hm; simp only [List.mem_cons] at hm
                                    rcases hm with rfl | hm; exact H.mul_mem (H.inv_mem hr0) hr2; exact hrs'' h hm
                                  have hcol2 : evalAlt a h0 (h1 :: r0 :: r0 :: r2 :: rs'') =
                                      h0 * a * evalAlt a (h1 * (r0⁻¹ * (a * a))) ((r0⁻¹ * r2) :: rs'') := by
                                    change h0 * a * evalAlt a h1 (r0 :: r0 :: r2 :: rs'') = _
                                    rw [sanov_collapse_same_middle a h1 r0 r2 rs'']
                                  have hsub_fix := ih ((h1 * (r0⁻¹ * (a * a))) :: (r0⁻¹ * r2) :: rs'').length
                                    (by simp at hlen_n hlen ⊢; omega)
                                    h0 ((h1 * (r0⁻¹ * (a * a))) :: (r0⁻¹ * r2) :: rs'') (Nat.le_refl _) hh0
                                    (by intro h hm; simp only [List.mem_cons] at hm
                                        rcases hm with rfl | rfl | hm
                                        · exact H.mul_mem hh1 (H.mul_mem (H.inv_mem hr0) ha2)
                                        · exact H.mul_mem (H.inv_mem hr0) hr2
                                        · exact hrs'' h hm)
                                  rcases hsub_fix with ⟨t0, ts, ht0, hts, hlen3, hred3, heq3⟩
                                  refine ⟨t0, ts, ht0, hts, by simp at hlen hlen3 ⊢; omega, hred3, ?_⟩
                                  rw [hrew, hcol2]
                                  exact heq3
                                · by_cases hr1_sq : r1 = r0 * (a * a)
                                  · subst r1
                                    have hcol2 : evalAlt a h0 (h1 :: r0 :: (r0 * (a * a)) :: r2 :: rs'') =
                                        h0 * a * evalAlt a (h1 * (r0⁻¹ * (a * a))) ((r0⁻¹ * (a * a) * r2) :: rs'') := by
                                      change h0 * a * evalAlt a h1 (r0 :: (r0 * (a * a)) :: r2 :: rs'') = _
                                      rw [sanov_collapse_same_sq_middle a h1 r0 r2 rs'']
                                    have hsub_fix := ih ((h1 * (r0⁻¹ * (a * a))) :: (r0⁻¹ * (a * a) * r2) :: rs'').length
                                      (by simp at hlen_n hlen ⊢; omega)
                                      h0 ((h1 * (r0⁻¹ * (a * a))) :: (r0⁻¹ * (a * a) * r2) :: rs'') (Nat.le_refl _) hh0
                                      (by intro h hm; simp only [List.mem_cons] at hm
                                          rcases hm with rfl | rfl | hm
                                          · exact H.mul_mem hh1 (H.mul_mem (H.inv_mem hr0) ha2)
                                          · exact H.mul_mem (H.mul_mem (H.inv_mem hr0) ha2) hr2
                                          · exact hrs'' h hm)
                                    rcases hsub_fix with ⟨t0, ts, ht0, hts, hlen3, hred3, heq3⟩
                                    refine ⟨t0, ts, ht0, hts, by simp at hlen hlen3 ⊢; omega, hred3, ?_⟩
                                    rw [hrew, hcol2]
                                    exact heq3
                                  · -- `h1 :: r0 :: r1 :: r2 :: rs''` is genuinely Sanov-reduced!
                                    refine ⟨h0, h1 :: r0 :: r1 :: r2 :: rs'', hh0, ?_, hnew_len, ?_, hrew⟩
                                    · intro h hm; simp only [List.mem_cons] at hm
                                      rcases hm with rfl | rfl | rfl | rfl | hm
                                      · exact hh1
                                      · exact hr0
                                      · exact hr1
                                      · exact hr2
                                      · exact hrs'' h hm
                                    · exact ⟨h1_eq_1, h1_eq_sq, ⟨h1r0, hr0_h1sq⟩,
                                        ⟨hr0_1, hr0_sq, ⟨hr0r1, hr1_sq⟩, hred⟩⟩
  exact main hs.length h0 hs (Nat.le_refl _) hh0 hhs

/-- **Corollary: Every Sanov-reduced word over a subgroup `H` of order `≤ 2`
    has length `≤ 2`!**
    (Generalizes `SanovD8.lean` to cover **both** `D_8` when `a^2 = 1` AND
    the quaternion group `Q_8` when `a^2 = h`!) -/
theorem sanov_reduced_len_le_2_of_order_2 {H : Subgrp G} {a h : G}
    (hH2 : ∀ x : G, H.carrier x → x = 1 ∨ x = h)
    (hs : List G) (hhs : ∀ x ∈ hs, H.carrier x)
    (hred : isSanovReduced a hs) :
    hs.length ≤ 2 := by
  match hs with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | h1 :: h2 :: h3 :: rest =>
    have hh1 : h1 = 1 ∨ h1 = h := hH2 h1 (hhs h1 (by simp))
    have hh2 : h2 = 1 ∨ h2 = h := hH2 h2 (hhs h2 (by simp))
    rcases hred with ⟨h1_ne1, _, ⟨h1_ne2, _⟩, hred2⟩
    have h1_eq : h1 = h := by
      rcases hh1 with rfl | h1h
      · exact absurd rfl h1_ne1
      · exact h1h
    rcases hred2 with ⟨h2_ne1, _, _, _⟩
    have h2_eq : h2 = h := by
      rcases hh2 with rfl | h2h
      · exact absurd rfl h2_ne1
      · exact h2h
    exact absurd (h1_eq.trans h2_eq.symm) h1_ne2

/-- **Explicit 8-element cover for ANY Sanov extension `⟨H, a⟩` with `|H| ≤ 2` and `a^2 ∈ H`!**
    Covers BOTH `D_8` (`a^2 = 1`) and `Q_8` (`a^2 = h`) in one unified theorem. -/
def ext2Cover (a h : G) : List G :=
  [1, h, a, a * h, h * a, h * a * h, a * h * a, h * a * h * a]

theorem ext2Cover_length (a h : G) : (ext2Cover a h).length = 8 := rfl

theorem sanov_ext_of_order_le_2 {H : Subgrp G} {a h : G}
    (ha2 : H.carrier (a * a))
    (hH2 : ∀ x : G, H.carrier x → x = 1 ∨ x = h)
    (hh : H.carrier h)
    (x : G) (hx : (sanovExtSubgroup H a ha2).carrier x) :
    x ∈ ext2Cover a h := by
  have hh2 : h * h = 1 := by
    rcases hH2 (h * h) (H.mul_mem hh hh) with h1 | hself
    · exact h1
    · have : h = 1 := mul_left_cancel (a := h) (by rw [mul_one, hself])
      rw [this, one_mul]
  have hhi : h⁻¹ = h := (inv_eq_of_mul_eq_one hh2).symm
  have h_ahah : a * h * a * h = h * a * h * a ∨ a * h * a * h = h := by
    rcases hH2 (a * a) ha2 with ha1 | hah
    · left
      have hai : a⁻¹ = a := (inv_eq_of_mul_eq_one ha1).symm
      have hs := sanov_abab a h
      rw [hai, hhi] at hs
      exact hs
    · right
      have hcomm : a * h = h * a := by
        rw [← hah]; simp only [mul_assoc]
      calc a * h * a * h
          = a * (h * a) * h := by simp only [mul_assoc]
        _ = a * (a * h) * h := by rw [← hcomm]
        _ = (a * a) * (h * h) := by simp only [mul_assoc]
        _ = h * 1 := by rw [hah, hh2]
        _ = h := by rw [mul_one]
  rcases hx with ⟨h0, hs, hh0, hhs, rfl⟩
  rcases sanov_reduce_to_reduced ha2 h0 hs hh0 hhs with ⟨r0, rs, hr0, hrs, _, hred, heq⟩
  rw [heq]
  have hlen : rs.length ≤ 2 := sanov_reduced_len_le_2_of_order_2 hH2 rs hrs hred
  have hr0_cases := hH2 r0 hr0
  match rs with
  | [] =>
    rcases hr0_cases with rfl | rfl <;> simp [evalAlt, ext2Cover]
  | [r1] =>
    have hr1_cases := hH2 r1 (hrs r1 (by simp))
    rcases hr0_cases with rfl | rfl <;> rcases hr1_cases with rfl | rfl <;>
      simp [evalAlt, ext2Cover, one_mul, mul_one, mul_assoc]
  | [r1, r2] =>
    have hr1_cases := hH2 r1 (hrs r1 (by simp))
    have hr2_cases := hH2 r2 (hrs r2 (by simp))
    rcases hred with ⟨hr1_ne1, _, _, _⟩
    have hr1_eq : r1 = h := by
      rcases hr1_cases with rfl | r1h
      · exact absurd rfl hr1_ne1
      · exact r1h
    subst r1
    rcases hr0_cases with hr0_1 | hr0_h <;> rcases hr2_cases with hr2_1 | hr2_h
    · rw [hr0_1, hr2_1]; simp [evalAlt, ext2Cover, one_mul, mul_one, mul_assoc]
    · rw [hr0_1, hr2_h]
      rcases h_ahah with h1 | h2
      · have hval : evalAlt a 1 [h, h] = h * a * h * a := by
          simp only [evalAlt, one_mul]
          simpa only [mul_assoc] using h1
        rw [hval]; simp [ext2Cover]
      · have hval : evalAlt a 1 [h, h] = h := by
          simp only [evalAlt, one_mul]
          simpa only [mul_assoc] using h2
        rw [hval]; simp [ext2Cover]
    · rw [hr0_h, hr2_1]; simp [evalAlt, ext2Cover, mul_one, mul_assoc]
    · rw [hr0_h, hr2_h]
      rcases h_ahah with h1 | h2
      · have hval : evalAlt a h [h, h] = a * h * a := by
          calc evalAlt a h [h, h]
              = h * (a * h * a * h) := by simp only [evalAlt, mul_assoc]
            _ = h * (h * a * h * a) := by rw [h1]
            _ = (h * h) * (a * h * a) := by simp only [mul_assoc]
            _ = a * h * a := by rw [hh2, one_mul]
        rw [hval]; simp [ext2Cover]
      · have hval : evalAlt a h [h, h] = 1 := by
          calc evalAlt a h [h, h]
              = h * (a * h * a * h) := by simp only [evalAlt, mul_assoc]
            _ = h * h := by rw [h2]
            _ = 1 := hh2
        rw [hval]; simp [ext2Cover]
  | _ :: _ :: _ :: _ =>
    simp at hlen

end AltWordCollapse

end BurnsideFiniteness

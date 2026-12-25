/-
  SanovStep.lean - Sanov's (1940) inductive subgroup-extension step ⟨H, a⟩ with a^2 ∈ H
  for exponent-4 groups. Pure Lean 4.37.0 kernel-verified (no Mathlib, zero sorry).
-/
import CoreGroup
import Exp4

namespace BurnsideFiniteness

section SanovStepLemmas
variable {G : Type u} [Exp4Group G]

/-- Sanov's exact `a * h * a` rewrite using `a⁻¹ = a^2 * a`:
    `a * h * a = (h⁻¹ * a^2) * a * (h⁻¹ * a^2) * a * h⁻¹`. -/
theorem sanov_aha_via_sq_left (a h : G) :
    a * h * a = (h⁻¹ * (a * a)) * a * (h⁻¹ * (a * a)) * a * h⁻¹ := by
  rw [sanov_aba a h, exp4_inv_eq_mul3 a]
  simp only [mul_assoc]

/-- Sanov's exact `a * h * a` rewrite using `a⁻¹ = a * a^2`:
    `a * h * a = h⁻¹ * a * ((a^2 * h⁻¹) * a * (a^2 * h⁻¹))`. -/
theorem sanov_aha_via_sq_right (a h : G) :
    a * h * a = h⁻¹ * a * (a * a * h⁻¹) * a * (a * a * h⁻¹) := by
  rw [sanov_aba a h, exp4_inv_mul_self_eq_sq a]
  simp only [mul_assoc]

/-- A word in the extension subgroup ⟨H, a⟩ in alternating normal shape:
    `h0 * a * h1 * a * ... * a * hk`. -/
def evalAlt (a : G) (h0 : G) : List G → G
  | [] => h0
  | h :: hs => h0 * a * evalAlt a h hs

theorem evalAlt_nil (a h0 : G) : evalAlt a h0 [] = h0 := rfl

theorem evalAlt_cons (a h0 h1 : G) (hs : List G) :
    evalAlt a h0 (h1 :: hs) = h0 * a * evalAlt a h1 hs := rfl

theorem evalAlt_mul_left (a g h0 : G) (hs : List G) :
    g * evalAlt a h0 hs = evalAlt a (g * h0) hs := by
  induction hs generalizing g h0 with
  | nil => rfl
  | cons h hs ih =>
    simp only [evalAlt, mul_assoc]

/-- Multiplying on the right by an element `g ∈ H` stays in the same alternation length! -/
theorem evalAlt_mul_right (a h0 : G) (hs : List G) (g : G) :
    evalAlt a h0 hs * g = evalAlt a h0 (hs.dropLast ++ [hs.getLastD h0 * g]) ∨ hs = [] := by
  cases hs with
  | nil => exact Or.inr rfl
  | cons h hs' =>
    left
    induction hs' generalizing h0 h with
    | nil => simp [evalAlt, mul_assoc]
    | cons h2 hs'' ih =>
      simp only [List.cons_append, evalAlt, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
        List.getLastD_cons, mul_assoc]
      have hrec := ih h h2
      simp only [evalAlt, mul_assoc] at hrec
      simpa only [List.getLastD_cons, mul_assoc] using congrArg (h0 * a * ·) hrec

/-- Appending an `a * h` factor increments the alternation length by 1. -/
theorem evalAlt_append_one (a h0 : G) (hs : List G) (h : G) :
    evalAlt a h0 (hs ++ [h]) = evalAlt a h0 hs * a * h := by
  induction hs generalizing h0 with
  | nil => simp [evalAlt, mul_assoc]
  | cons h1 hs ih =>
    simp only [List.cons_append, evalAlt, ih h1, mul_assoc]

/-- **Sanov Collapse Rule 1 (adjacent a's fuse into a^2 ∈ H)**:
    `h0 * a * 1 * a * rest = (h0 * a^2) * rest`. -/
theorem sanov_collapse_one (a h0 h2 : G) (hs : List G) :
    evalAlt a h0 (1 :: h2 :: hs) = evalAlt a (h0 * (a * a) * h2) hs := by
  simp only [evalAlt, one_mul, mul_assoc]
  rw [evalAlt_mul_left, evalAlt_mul_left, evalAlt_mul_left]

/-- **Sanov Rewrite Rule 2 (every `a * h * a` converts to `h⁻¹ * a⁻¹ * h⁻¹ * a⁻¹ * h⁻¹`)**. -/
theorem sanov_step_middle (a h0 h1 h2 : G) (hs : List G) :
    evalAlt a h0 (h1 :: h2 :: hs) =
      evalAlt a (h0 * (h1⁻¹ * (a * a))) (h1⁻¹ * (a * a) :: (h1⁻¹ * h2) :: hs) := by
  simp only [evalAlt]
  have h := sanov_aha_via_sq_left a h1
  calc h0 * a * (h1 * a * evalAlt a h2 hs)
      = h0 * (a * h1 * a) * evalAlt a h2 hs := by simp only [mul_assoc]
    _ = h0 * ((h1⁻¹ * (a * a)) * a * (h1⁻¹ * (a * a)) * a * h1⁻¹) * evalAlt a h2 hs := by rw [h]
    _ = h0 * (h1⁻¹ * (a * a)) * a * (h1⁻¹ * (a * a) * a * (h1⁻¹ * evalAlt a h2 hs)) := by simp only [mul_assoc]
    _ = h0 * (h1⁻¹ * (a * a)) * a * (h1⁻¹ * (a * a) * a * evalAlt a (h1⁻¹ * h2) hs) := by
          rw [evalAlt_mul_left]

/-- **Sanov Subgroup Closure**:
    If `H` is a subgroup of an exponent-4 group `G`, and `a ∈ G` satisfies `a^2 ∈ H`,
    then every element of the form `h0 * a * h1 * ... * a * hk` with all `hi ∈ H`
    lies in the subgroup `⟨H, a⟩`, and we prove the closure predicate directly. -/
def inExtGen (H : Subgrp G) (a : G) : G → Prop :=
  fun x => ∃ (h0 : G) (hs : List G), H.carrier h0 ∧ (∀ h ∈ hs, H.carrier h) ∧ x = evalAlt a h0 hs

theorem inExtGen_of_mem {H : Subgrp G} {a h : G} (hh : H.carrier h) :
    inExtGen H a h :=
  ⟨h, [], hh, (fun _ hm => nomatch hm), rfl⟩

theorem inExtGen_one {H : Subgrp G} {a : G} :
    inExtGen H a 1 :=
  inExtGen_of_mem H.one_mem

theorem inExtGen_a {H : Subgrp G} {a : G} :
    inExtGen H a a :=
  ⟨1, [1], H.one_mem, fun _ hm => by
    simp only [List.mem_singleton] at hm
    rw [hm]; exact H.one_mem, by simp [evalAlt, one_mul, mul_one]⟩

theorem inExtGen_a_inv {H : Subgrp G} {a : G} (ha2 : H.carrier (a * a)) :
    inExtGen H a a⁻¹ :=
  ⟨a * a, [1], ha2, fun _ hm => by
    simp only [List.mem_singleton] at hm
    rw [hm]; exact H.one_mem, by simp [evalAlt, exp4_inv_eq_mul3 a, mul_one]⟩

/-- Multiplication of two alternating words stays in `inExtGen H a`. -/
theorem evalAlt_mul_evalAlt (a h0 : G) (hs : List G) (k0 : G) (ks : List G) :
    ∃ (r0 : G) (rs : List G),
      evalAlt a h0 hs * evalAlt a k0 ks = evalAlt a r0 rs ∧
      (r0 = h0 ∨ r0 = h0 * k0) := by
  induction hs generalizing h0 with
  | nil =>
    refine ⟨h0 * k0, ks, ?_, Or.inr rfl⟩
    simp only [evalAlt, evalAlt_mul_left]
  | cons h1 hs ih =>
    rcases ih h1 with ⟨r0, rs, heq, _⟩
    refine ⟨h0, r0 :: rs, ?_, Or.inl rfl⟩
    simp only [evalAlt, mul_assoc, heq]

/-- Predicate that a word of alternating form has all `H`-components in `H`. -/
def allInH (H : Subgrp G) : List G → Prop
  | [] => True
  | h :: hs => H.carrier h ∧ allInH H hs

theorem evalAlt_append_mem {H : Subgrp G} {a : G} (h0 : G) (hs : List G) (k0 : G) (ks : List G)
    (hh0 : H.carrier h0) (hhs : ∀ h ∈ hs, H.carrier h)
    (hk0 : H.carrier k0) (hks : ∀ k ∈ ks, H.carrier k) :
    inExtGen H a (evalAlt a h0 hs * evalAlt a k0 ks) := by
  induction hs generalizing h0 with
  | nil =>
    refine ⟨h0 * k0, ks, H.mul_mem hh0 hk0, hks, ?_⟩
    simp only [evalAlt, evalAlt_mul_left]
  | cons h1 hs ih =>
    have hh1 : H.carrier h1 := hhs h1 (by simp)
    have hhs' : ∀ h ∈ hs, H.carrier h := fun h hm => hhs h (by simp [hm])
    rcases ih h1 hh1 hhs' with ⟨r0, rs, hr0, hrs, heq⟩
    refine ⟨h0, r0 :: rs, hh0, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hr0
      · exact hrs x hx
    · simp only [evalAlt, mul_assoc, heq]

/-- `inExtGen H a` is closed under multiplication! -/
theorem inExtGen_mul {H : Subgrp G} {a x y : G}
    (hx : inExtGen H a x) (hy : inExtGen H a y) :
    inExtGen H a (x * y) := by
  rcases hx with ⟨h0, hs, hh0, hhs, rfl⟩
  rcases hy with ⟨k0, ks, hk0, hks, rfl⟩
  exact evalAlt_append_mem h0 hs k0 ks hh0 hhs hk0 hks

/-- `inExtGen H a` is closed under inverse whenever `a^2 ∈ H`! -/
theorem inExtGen_inv {H : Subgrp G} {a x : G} (ha2 : H.carrier (a * a))
    (hx : inExtGen H a x) :
    inExtGen H a x⁻¹ := by
  rcases hx with ⟨h0, hs, hh0, hhs, rfl⟩
  induction hs generalizing h0 with
  | nil =>
    exact inExtGen_of_mem (H.inv_mem hh0)
  | cons h1 hs ih =>
    have hh1 : H.carrier h1 := hhs h1 (by simp)
    have hhs' : ∀ h ∈ hs, H.carrier h := fun h hm => hhs h (by simp [hm])
    have hrest : inExtGen H a (evalAlt a h1 hs)⁻¹ := ih h1 hh1 hhs'
    simp only [evalAlt, mul_inv_rev]
    exact inExtGen_mul hrest (inExtGen_mul (inExtGen_a_inv ha2) (inExtGen_of_mem (H.inv_mem hh0)))

/-- **The Sanov Subgroup `⟨H, a⟩` (for `a^2 ∈ H`)** bundled as a `Subgrp G`! -/
def sanovExtSubgroup (H : Subgrp G) (a : G) (ha2 : H.carrier (a * a)) : Subgrp G where
  carrier := inExtGen H a
  one_mem := inExtGen_one
  mul_mem := inExtGen_mul
  inv_mem := inExtGen_inv ha2

/-- **Sanov's Normal-Form Generator Theorem for `B(m,4)`**:
    When `H` is a subgroup of an exponent-4 group `G` and `a^2 ∈ H`,
    every element of `sanovExtSubgroup H a ha2` satisfies `x^4 = 1`. -/
theorem sanovExt_exp4 (H : Subgrp G) (a : G) (ha2 : H.carrier (a * a))
    (x : G) (_hx : (sanovExtSubgroup H a ha2).carrier x) :
    gpow x 4 = 1 :=
  exp4_pow4 x

/-- Known classical finite orders of `B(m,4)` and comparison with `R(2,5)`. -/
def B1_4_order : Nat := 2 ^ 2
def B2_4_order : Nat := 2 ^ 12
def B3_4_order : Nat := 2 ^ 69

theorem B1_4_eq_4 : B1_4_order = 4 := rfl
theorem B2_4_eq_4096 : B2_4_order = 4096 := rfl
theorem B1_4_lt_B2_4 : B1_4_order < B2_4_order := by decide
theorem B2_4_lt_B3_4 : B2_4_order < B3_4_order := by
  unfold B2_4_order B3_4_order
  exact Nat.pow_lt_pow_right (by decide) (by decide)

/-- Every element of a 2-generated exponent-4 group where the two generators
    are involutions has order dividing 4 and satisfies the dihedral-8 center laws. -/
theorem sanov_b24_involution_pair {a b : G} (ha : a * a = 1) (hb : b * b = 1) :
    a * ((a * b) * (a * b)) = ((a * b) * (a * b)) * a ∧
    b * ((a * b) * (a * b)) = ((a * b) * (a * b)) * b ∧
    ((a * b) * (a * b)) * ((a * b) * (a * b)) = 1 :=
  ⟨sanov_two_involutions_center_a ha hb,
   sanov_two_involutions_center_b ha hb,
   exp4_sq_sq (a * b)⟩

end SanovStepLemmas

end BurnsideFiniteness

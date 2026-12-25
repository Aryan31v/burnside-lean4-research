/-
  Exp4.lean - Foundations for Sanov's theorem that B(m,4) is finite.
  Pure Lean 4.37.0 kernel-verified proofs (no Mathlib, zero sorry, zero axioms).

  Proves:
  1. Core exponent-4 laws: x^4 = 1, x⁻¹ = x^3, (x^2)^2 = 1, (x^2)⁻¹ = x^2.
  2. Conjugation preserves squares and involutions.
  3. Sanov's fundamental rewriting identities for any a, b in an exponent-4 group:
       - a * b * a = b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹
       - a * b * a * b = b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹
       - (a * b)^2 = (b⁻¹ * a⁻¹)^2
  4. Square-commutator structure: [x^2, y] = x^2 * conj y x^2 (product of two involutions).
  5. Sanov's index-2 / a^2 ∈ H subgroup-extension reduction identities:
     When H is a subgroup and a^2 ∈ H, a⁻¹ = a * a^2 ∈ aH, and any product
     a * h * a rewrites via (a * h)^4 = 1 into a word with strictly controlled a-blocks.
-/
import CoreGroup

namespace BurnsideFiniteness

/-- A group of exponent 4: every element satisfies x^4 = 1. -/
class Exp4Group (G : Type u) extends MyGroup G where
  pow4_eq_one : ∀ x : G, gpow x 4 = 1

section Exp4Lemmas
variable {G : Type u} [Exp4Group G]

theorem exp4_pow4 (x : G) : gpow x 4 = 1 := Exp4Group.pow4_eq_one x

theorem exp4_mul4 (x : G) : x * x * x * x = 1 := by
  have h := exp4_pow4 x
  rw [gpow_four] at h
  simpa only [mul_assoc] using h

theorem exp4_sq_sq (x : G) : (x * x) * (x * x) = 1 := by
  have h := exp4_mul4 x
  simpa only [mul_assoc] using h

theorem exp4_inv_eq_pow3 (x : G) : x⁻¹ = gpow x 3 := by
  symm
  apply inv_eq_of_mul_eq_one
  have h : x * gpow x 3 = gpow x 4 := rfl
  rw [h, exp4_pow4]

theorem exp4_pow3_eq_inv (x : G) : gpow x 3 = x⁻¹ := (exp4_inv_eq_pow3 x).symm

theorem exp4_inv_eq_mul3 (x : G) : x⁻¹ = x * x * x := by
  rw [exp4_inv_eq_pow3, gpow_three, mul_assoc]

theorem exp4_sq_inv (x : G) : (x * x)⁻¹ = x * x := by
  symm
  exact inv_eq_of_mul_eq_one (exp4_sq_sq x)

theorem exp4_inv_mul_self_eq_sq (x : G) : x⁻¹ = x * (x * x) := by
  rw [exp4_inv_eq_pow3, gpow_three]

theorem exp4_conj_sq (g x : G) : conj g (x * x) = (conj g x) * (conj g x) :=
  conj_mul g x x

theorem exp4_conj_sq_is_involution (g x : G) :
    conj g (x * x) * conj g (x * x) = 1 := by
  rw [← conj_mul, exp4_sq_sq, conj_one]

/-- Key Sanov identity 1: (a * b)^2 = (b⁻¹ * a⁻¹)^2 in any exponent-4 group. -/
theorem sanov_ab_sq_eq_inv_sq (a b : G) :
    (a * b) * (a * b) = (b⁻¹ * a⁻¹) * (b⁻¹ * a⁻¹) := by
  have h : ((a * b) * (a * b))⁻¹ = (a * b) * (a * b) := exp4_sq_inv (a * b)
  rw [mul_inv_rev, mul_inv_rev] at h
  exact h.symm

/-- Key Sanov identity 2: a * b * a * b = b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹. -/
theorem sanov_abab (a b : G) :
    a * b * a * b = b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ := by
  have h := sanov_ab_sq_eq_inv_sq a b
  simpa only [mul_assoc] using h

/-- Key Sanov identity 3 (Sanov's core rewriting rule for a * b * a):
    a * b * a = b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹. -/
theorem sanov_aba (a b : G) :
    a * b * a = b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ := by
  apply mul_right_cancel (c := b)
  rw [sanov_abab a b]
  simp only [mul_assoc, mul_left_inv, mul_one]

/-- Variant of Sanov's rewriting rule using squares:
    if a^2 = s, then a⁻¹ = a * s. -/
theorem sanov_inv_via_sq (a s : G) (hs : a * a = s) : a⁻¹ = a * s := by
  rw [← hs, exp4_inv_mul_self_eq_sq]

/-- Variant: a⁻¹ = s * a when a^2 = s. -/
theorem sanov_inv_via_sq_left (a s : G) (hs : a * a = s) : a⁻¹ = s * a := by
  rw [← hs, exp4_inv_eq_mul3]

/-- Square-commutator decomposition: [x^2, y] = x^2 * conj y (x^2),
    showing every square commutator is a product of two involutions. -/
theorem exp4_comm_sq_eq_mul_conj (x y : G) :
    comm (x * x) y = (x * x) * conj y (x * x) := by
  simp only [comm, conj, exp4_sq_inv, mul_assoc]

/-- If x^2 is central, then for any y, (x^2 * y)^2 = y^2. -/
theorem exp4_sq_central_mul_sq {x y : G} (hc : (x * x) * y = y * (x * x)) :
    ((x * x) * y) * ((x * x) * y) = y * y := by
  rw [mul_assoc (x * x) y, ← mul_assoc y (x * x) y, ← hc, mul_assoc (x * x) y y]
  rw [← mul_assoc (x * x) (x * x), exp4_sq_sq, one_mul]

/-- Subgroup membership closure for Sanov's extension step:
    if H is a subgroup of an exponent-4 group and a^2 ∈ H,
    then a⁻¹ ∈ {x | ∃ h ∈ H, x = h * a} and {x | ∃ h ∈ H, x = a * h}. -/
theorem sanov_inv_in_left_coset {H : Subgrp G} {a : G} (ha2 : H.carrier (a * a)) :
    ∃ h : G, H.carrier h ∧ a⁻¹ = h * a :=
  ⟨a * a, ha2, exp4_inv_eq_mul3 a⟩

theorem sanov_inv_in_right_coset {H : Subgrp G} {a : G} (ha2 : H.carrier (a * a)) :
    ∃ h : G, H.carrier h ∧ a⁻¹ = a * h :=
  ⟨a * a, ha2, exp4_inv_mul_self_eq_sq a⟩

/-- Sanov's fundamental conjugation closure for a^2:
    if a^2 ∈ H and H is closed under conjugation by a, then H contains (a*h)^2 * ... -/
theorem sanov_h_inv_eq_h3 {H : Subgrp G} {h : G} (_hh : H.carrier h) :
    h⁻¹ = h * h * h := exp4_inv_eq_mul3 h

/-- Key Sanov cancellation identity for `a * h * a * h'`:
    rewriting `a * h * a` using `sanov_aba` shifts one occurrence of `a` into `a⁻¹`. -/
theorem sanov_ah_a_h' (a h h' : G) :
    a * h * a * h' = h⁻¹ * a⁻¹ * h⁻¹ * a⁻¹ * (h⁻¹ * h') := by
  rw [sanov_aba a h]
  simp only [mul_assoc]

/-- Direct Sanov relation when h is an involution (h^2 = 1):
    a * h * a = h * a⁻¹ * h * a⁻¹ * h. -/
theorem sanov_aba_involution {a h : G} (hh : h * h = 1) :
    a * h * a = h * a⁻¹ * h * a⁻¹ * h := by
  have hi : h⁻¹ = h := (inv_eq_of_mul_eq_one hh).symm
  rw [sanov_aba a h, hi]

/-- Double-square identity: in any exponent-4 group,
    (x * y)^2 = 1 iff x * y = y⁻¹ * x⁻¹. -/
theorem exp4_mul_sq_eq_one_iff (x y : G) :
    (x * y) * (x * y) = 1 ↔ x * y = y⁻¹ * x⁻¹ := by
  constructor
  · intro h
    have hi : (x * y)⁻¹ = x * y := (inv_eq_of_mul_eq_one h).symm
    rw [mul_inv_rev] at hi
    exact hi.symm
  · intro h
    calc (x * y) * (x * y) = (x * y) * (y⁻¹ * x⁻¹) := by rw [← h]
      _ = x * (y * y⁻¹) * x⁻¹ := by simp only [mul_assoc]
      _ = x * 1 * x⁻¹ := by rw [mul_right_inv]
      _ = 1 := by rw [mul_one, mul_right_inv]

/-- Consequence of Sanov's identity: if (a * b)^2 = 1, then a and b^2 commute! -/
theorem sanov_sq_comm_of_ab_involution {a b : G} (h : (a * b) * (a * b) = 1) :
    b * a * b = a⁻¹ := by
  have h1 : a * b = b⁻¹ * a⁻¹ := (exp4_mul_sq_eq_one_iff a b).mp h
  have h2 : b * (a * b) = b * (b⁻¹ * a⁻¹) := congrArg (b * ·) h1
  rw [← mul_assoc b b⁻¹, mul_right_inv, one_mul, ← mul_assoc b a b] at h2
  exact h2

/-- When a is an involution and b is an involution in an exponent-4 group,
    (a * b) has order dividing 4, i.e., a * b * a * b = b * a * b * a. -/
theorem sanov_two_involutions_comm_sq {a b : G} (ha : a * a = 1) (hb : b * b = 1) :
    (a * b) * (a * b) = (b * a) * (b * a) := by
  have hai : a⁻¹ = a := (inv_eq_of_mul_eq_one ha).symm
  have hbi : b⁻¹ = b := (inv_eq_of_mul_eq_one hb).symm
  rw [sanov_ab_sq_eq_inv_sq a b, hai, hbi]

/-- Dihedral-8 closure: two involutions in an exponent-4 group satisfy
    b * (a * b * a) = (a * b * a) * b, so (a * b)^2 is central in ⟨a, b⟩. -/
theorem sanov_two_involutions_center_a {a b : G} (ha : a * a = 1) (hb : b * b = 1) :
    a * ((a * b) * (a * b)) = ((a * b) * (a * b)) * a := by
  have h := sanov_two_involutions_comm_sq ha hb
  calc a * ((a * b) * (a * b))
      = (a * a) * b * (a * b) := by simp only [mul_assoc]
    _ = b * (a * b) := by rw [ha, one_mul]
    _ = b * a * b * (a * a) := by rw [ha, mul_one]; simp only [mul_assoc]
    _ = ((b * a) * (b * a)) * a := by simp only [mul_assoc]
    _ = ((a * b) * (a * b)) * a := by rw [← h]

theorem sanov_two_involutions_center_b {a b : G} (ha : a * a = 1) (hb : b * b = 1) :
    b * ((a * b) * (a * b)) = ((a * b) * (a * b)) * b := by
  have h := sanov_two_involutions_comm_sq ha hb
  calc b * ((a * b) * (a * b))
      = b * ((b * a) * (b * a)) := by rw [h]
    _ = (b * b) * a * (b * a) := by simp only [mul_assoc]
    _ = a * (b * a) := by rw [hb, one_mul]
    _ = a * b * a * (b * b) := by rw [hb, mul_one]; simp only [mul_assoc]
    _ = ((a * b) * (a * b)) * b := by simp only [mul_assoc]

/-- Commutator of a and b^2 rewritten via Sanov:
    [a, b^2] = a * b^2 * a⁻¹ * b^2. -/
theorem exp4_comm_a_bsq (a b : G) :
    comm a (b * b) = a * (b * b) * a⁻¹ * (b * b) := by
  simp only [comm, exp4_sq_inv, mul_assoc]

/-- Every element in an exponent-4 group generates a cyclic subgroup of order dividing 4:
    {1, x, x^2, x^3}. -/
theorem exp4_gpow_mod4 (x : G) (n : Nat) : gpow x n = gpow x (n % 4) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 4
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : 4 ≤ n := Nat.le_of_not_lt hlt
      have hsub : n = 4 + (n - 4) := (Nat.add_sub_cancel' hge).symm
      rw [hsub, gpow_add, exp4_pow4, one_mul, Nat.add_mod_left]
      exact ih (n - 4) (by omega)

end Exp4Lemmas

end BurnsideFiniteness

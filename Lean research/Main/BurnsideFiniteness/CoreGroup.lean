/-
  CoreGroup.lean - Self-contained group theory foundations in Lean 4.37.0 (no Mathlib, zero sorry).
  Foundation for formalizing Burnside finiteness theorems: B(m,2) and Sanov's B(m,4).
-/

namespace BurnsideFiniteness

class MyGroup (G : Type u) extends Mul G, One G, Inv G where
  mul_assoc : ∀ a b c : G, (a * b) * c = a * (b * c)
  one_mul : ∀ a : G, 1 * a = a
  mul_one : ∀ a : G, a * 1 = a
  mul_left_inv : ∀ a : G, a⁻¹ * a = 1

section BasicLemmas
variable {G : Type u} [MyGroup G]

theorem mul_left_inv (a : G) : a⁻¹ * a = 1 := MyGroup.mul_left_inv a
theorem mul_assoc (a b c : G) : (a * b) * c = a * (b * c) := MyGroup.mul_assoc a b c
theorem one_mul (a : G) : 1 * a = a := MyGroup.one_mul a
theorem mul_one (a : G) : a * 1 = a := MyGroup.mul_one a

theorem mul_left_cancel {a b c : G} (h : a * b = a * c) : b = c := by
  have h1 : a⁻¹ * (a * b) = a⁻¹ * (a * c) := congrArg (a⁻¹ * ·) h
  rw [← mul_assoc, ← mul_assoc, mul_left_inv, one_mul, one_mul] at h1
  exact h1

theorem mul_right_inv (a : G) : a * a⁻¹ = 1 := by
  apply mul_left_cancel (a := a⁻¹)
  rw [← mul_assoc, mul_left_inv, one_mul, mul_one]

theorem mul_right_cancel {a b c : G} (h : a * c = b * c) : a = b := by
  have h1 : (a * c) * c⁻¹ = (b * c) * c⁻¹ := congrArg (· * c⁻¹) h
  rw [mul_assoc, mul_assoc, mul_right_inv, mul_one, mul_one] at h1
  exact h1

theorem inv_eq_of_mul_eq_one {a b : G} (h : a * b = 1) : b = a⁻¹ := by
  apply mul_left_cancel (a := a)
  rw [h, mul_right_inv]

theorem eq_inv_of_mul_eq_one {a b : G} (h : a * b = 1) : a = b⁻¹ := by
  apply mul_right_cancel (c := b)
  rw [h, mul_left_inv]

theorem inv_inv (a : G) : (a⁻¹)⁻¹ = a := by
  symm
  exact inv_eq_of_mul_eq_one (mul_left_inv a)

theorem inv_one : (1 : G)⁻¹ = 1 := by
  symm
  exact inv_eq_of_mul_eq_one (mul_one (1 : G))

theorem mul_inv_rev (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one
  rw [mul_assoc, ← mul_assoc b, mul_right_inv, one_mul, mul_right_inv]

/-- Natural number power on a group. -/
def gpow (a : G) : Nat → G
  | 0 => 1
  | n + 1 => a * gpow a n

theorem gpow_zero (a : G) : gpow a 0 = 1 := rfl
theorem gpow_one (a : G) : gpow a 1 = a := mul_one a
theorem gpow_two (a : G) : gpow a 2 = a * a := by simp [gpow, mul_one]
theorem gpow_three (a : G) : gpow a 3 = a * (a * a) := by simp [gpow, mul_one]
theorem gpow_four (a : G) : gpow a 4 = a * (a * (a * a)) := by simp [gpow, mul_one]

theorem gpow_add (a : G) (m n : Nat) : gpow a (m + n) = gpow a m * gpow a n := by
  induction m with
  | zero => simp [gpow, one_mul]
  | succ m ih =>
    rw [Nat.succ_add, gpow, ih, ← mul_assoc, gpow]

theorem gpow_succ_right (a : G) (n : Nat) : gpow a (n + 1) = gpow a n * a := by
  rw [gpow_add, gpow_one]

theorem gpow_one_base (n : Nat) : gpow (1 : G) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gpow, ih, one_mul]

/-- Conjugation: conj g x = g * x * g⁻¹. -/
def conj (g x : G) : G := g * x * g⁻¹

theorem conj_one (g : G) : conj g 1 = 1 := by
  simp [conj, mul_one, mul_right_inv]

theorem conj_mul (g x y : G) : conj g (x * y) = conj g x * conj g y := by
  unfold conj
  calc g * (x * y) * g⁻¹
      = g * x * (g⁻¹ * g) * y * g⁻¹ := by rw [mul_left_inv, mul_one]; simp only [mul_assoc]
    _ = g * x * g⁻¹ * (g * y * g⁻¹) := by simp only [mul_assoc]

theorem conj_inv (g x : G) : conj g x⁻¹ = (conj g x)⁻¹ := by
  simp only [conj, mul_inv_rev, inv_inv, mul_assoc]

theorem conj_pow (g x : G) (n : Nat) : conj g (gpow x n) = gpow (conj g x) n := by
  induction n with
  | zero => exact conj_one g
  | succ n ih =>
    rw [gpow, conj_mul, ih, gpow]

theorem conj_comp (g h x : G) : conj g (conj h x) = conj (g * h) x := by
  simp only [conj, mul_inv_rev, mul_assoc]

theorem conj_id (x : G) : conj 1 x = x := by
  simp [conj, one_mul, inv_one, mul_one]

/-- Commutator: comm x y = x * y * x⁻¹ * y⁻¹. -/
def comm (x y : G) : G := x * y * x⁻¹ * y⁻¹

theorem comm_self (x : G) : comm x x = 1 := by
  simp only [comm]
  rw [mul_assoc x x x⁻¹, mul_right_inv, mul_one, mul_right_inv]

theorem comm_one_left (y : G) : comm 1 y = 1 := by
  simp [comm, one_mul, inv_one, mul_one, mul_right_inv]

theorem comm_one_right (x : G) : comm x 1 = 1 := by
  simp [comm, mul_one, inv_one, mul_right_inv]

theorem comm_inv (x y : G) : (comm x y)⁻¹ = comm y x := by
  simp only [comm, mul_inv_rev, inv_inv, mul_assoc]

theorem mul_comm_of_comm_eq_one {x y : G} (h : comm x y = 1) : x * y = y * x := by
  have h1 : x * y * x⁻¹ * y⁻¹ * (y * x) = 1 * (y * x) := congrArg (· * (y * x)) h
  rw [one_mul] at h1
  rw [mul_assoc (x * y * x⁻¹) y⁻¹, ← mul_assoc y⁻¹ y x, mul_left_inv, one_mul] at h1
  rw [mul_assoc (x * y) x⁻¹ x, mul_left_inv, mul_one] at h1
  exact h1

theorem comm_eq_one_of_mul_comm {x y : G} (h : x * y = y * x) : comm x y = 1 := by
  simp only [comm]
  rw [h, mul_assoc y x x⁻¹, mul_right_inv, mul_one, mul_right_inv]

theorem comm_eq_one_iff (x y : G) : comm x y = 1 ↔ x * y = y * x :=
  ⟨mul_comm_of_comm_eq_one, comm_eq_one_of_mul_comm⟩

theorem mul_eq_comm_mul (x y : G) : x * y = comm x y * (y * x) := by
  simp only [comm]
  rw [mul_assoc (x * y * x⁻¹) y⁻¹, ← mul_assoc y⁻¹ y x, mul_left_inv, one_mul]
  rw [mul_assoc (x * y) x⁻¹ x, mul_left_inv, mul_one]

/-- A subgroup predicate closed under 1, multiplication, and inverse. -/
structure Subgrp (G : Type u) [MyGroup G] where
  carrier : G → Prop
  one_mem : carrier 1
  mul_mem : ∀ {a b : G}, carrier a → carrier b → carrier (a * b)
  inv_mem : ∀ {a : G}, carrier a → carrier a⁻¹

theorem Subgrp.pow_mem {H : Subgrp G} {a : G} (ha : H.carrier a) (n : Nat) :
    H.carrier (gpow a n) := by
  induction n with
  | zero => exact H.one_mem
  | succ n ih => exact H.mul_mem ha ih

theorem Subgrp.conj_mem {H : Subgrp G} {g x : G} (hg : H.carrier g) (hx : H.carrier x) :
    H.carrier (conj g x) :=
  H.mul_mem (H.mul_mem hg hx) (H.inv_mem hg)

theorem Subgrp.comm_mem {H : Subgrp G} {x y : G} (hx : H.carrier x) (hy : H.carrier y) :
    H.carrier (comm x y) :=
  H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)

end BasicLemmas

end BurnsideFiniteness

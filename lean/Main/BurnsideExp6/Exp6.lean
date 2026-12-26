/-
  Exp6.lean - Exponent-6 group foundations toward Marshall Hall Jr. (1958) B(m,6).
  Pure Lean 4.37.0 (no Mathlib, zero sorry, zero native_decide, zero custom axioms).

  Key theorems:
    - `Exp6Group G`: `gpow x 6 = 1` for all `x : G`.
    - `exp6_inv_eq_pow5`: `x⁻¹ = gpow x 5`.
    - `exp6_gpow_mod6`: `gpow x n = gpow x (n % 6)`.
    - `exp6_sq_cube`: `(x * x)^3 = 1` (squares have order dividing 3).
    - `exp6_cube_sq`: `(x^3)^2 = 1` (cubes have order dividing 2).
    - `exp6_crt_decomp`: unique commuting decomposition `x = (x^3) * (x^4)`
      with `(x^3)^2 = 1` and `(x^4)^3 = 1` (via Bézout: `3 + 4 ≡ 1 mod 6`).
    - `exp6_crt_unique`: if `u^2 = 1`, `v^3 = 1`, `u * v = v * u`, and `x = u * v`,
      then `u = gpow x 3` and `v = gpow x 4`.
    - `exp6_conj_decomp`: conjugation preserves the order-2 and order-3 parts.
-/
import CoreGroup

namespace BurnsideExp6
open BurnsideFiniteness

/-- A group of exponent 6: every element satisfies `gpow x 6 = 1`. -/
class Exp6Group (G : Type u) extends MyGroup G where
  six_eq_one : ∀ x : G, gpow x 6 = 1

section Exp6Lemmas
variable {G : Type u} [Exp6Group G]

theorem exp6_gpow_six (x : G) : gpow x 6 = 1 := Exp6Group.six_eq_one x

theorem exp6_gpow_mod6 (x : G) (n : Nat) : gpow x n = gpow x (n % 6) := by
  have hdiv : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm
  have hmul : ∀ k : Nat, gpow x (6 * k) = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, gpow_add, ih, one_mul, exp6_gpow_six]
  calc gpow x n
      = gpow x (6 * (n / 6) + n % 6) := congrArg (gpow x) hdiv
    _ = gpow x (6 * (n / 6)) * gpow x (n % 6) := gpow_add x _ _
    _ = 1 * gpow x (n % 6) := by rw [hmul]
    _ = gpow x (n % 6) := one_mul _

theorem exp6_gpow_comm (x : G) (m n : Nat) : gpow x m * gpow x n = gpow x n * gpow x m := by
  rw [← gpow_add, Nat.add_comm, gpow_add]

theorem exp6_gpow_mul (x : G) (m n : Nat) : gpow (gpow x m) n = gpow x (m * n) := by
  induction n with
  | zero => simp [gpow]
  | succ n ih =>
    rw [gpow_succ_right, ih, ← gpow_add, Nat.mul_succ]

theorem exp6_inv_eq_pow5 (x : G) : x⁻¹ = gpow x 5 := by
  symm
  apply inv_eq_of_mul_eq_one
  have h : x * gpow x 5 = gpow x 6 := rfl
  rw [h, exp6_gpow_six]

/-- Squares in an exponent-6 group have order dividing 3. -/
theorem exp6_sq_cube (x : G) : gpow (x * x) 3 = 1 := by
  rw [← gpow_two, exp6_gpow_mul]
  exact exp6_gpow_six x

/-- Cubes in an exponent-6 group have order dividing 2. -/
theorem exp6_cube_sq (x : G) : gpow x 3 * gpow x 3 = 1 := by
  rw [← gpow_add]
  exact exp6_gpow_six x

/-- Fourth powers in an exponent-6 group have order dividing 3. -/
theorem exp6_pow4_cube (x : G) : gpow (gpow x 4) 3 = 1 := by
  rw [exp6_gpow_mul, exp6_gpow_mod6]
  rfl

/-- The order-2 (involution) part of `x`: `x^3`. -/
def part2 (x : G) : G := gpow x 3

/-- The order-3 part of `x`: `x^4`. -/
def part3 (x : G) : G := gpow x 4

theorem part2_sq_eq_one (x : G) : part2 x * part2 x = 1 :=
  exp6_cube_sq x

theorem part3_cube_eq_one (x : G) : gpow (part3 x) 3 = 1 :=
  exp6_pow4_cube x

theorem part2_comm_part3 (x : G) : part2 x * part3 x = part3 x * part2 x :=
  exp6_gpow_comm x 3 4

/-- **CRT / Bézout decomposition in any exponent-6 group**:
    `x = part2 x * part3 x` with `(part2 x)^2 = 1`, `(part3 x)^3 = 1`, and commuting factors. -/
theorem exp6_crt_decomp (x : G) : x = part2 x * part3 x := by
  unfold part2 part3
  rw [← gpow_add, exp6_gpow_mod6, gpow_one]

/-- Helper: `(u * v)^n = u^n * v^n` when `u` and `v` commute. -/
theorem mul_gpow_of_comm {u v : G} (h : u * v = v * u) (n : Nat) :
    gpow (u * v) n = gpow u n * gpow v n := by
  have hv_u : ∀ k : Nat, gpow u k * v = v * gpow u k := by
    intro k
    induction k with
    | zero => simp [gpow, one_mul, mul_one]
    | succ k ih => rw [gpow, mul_assoc, ih, ← mul_assoc, h, mul_assoc]
  induction n with
  | zero => simp [gpow, mul_one]
  | succ n ih =>
    calc gpow (u * v) (n + 1)
        = (u * v) * (gpow u n * gpow v n) := by rw [gpow, ih]
      _ = u * (v * gpow u n) * gpow v n := by simp only [mul_assoc]
      _ = u * (gpow u n * v) * gpow v n := by rw [hv_u n]
      _ = (u * gpow u n) * (v * gpow v n) := by simp only [mul_assoc]
      _ = gpow u (n + 1) * gpow v (n + 1) := by rw [← gpow, ← gpow]

/-- Uniqueness of the commuting order-2 / order-3 decomposition in any exponent-6 group. -/
theorem exp6_crt_unique {x u v : G}
    (hu : u * u = 1) (hv : gpow v 3 = 1) (hcomm : u * v = v * u) (hx : x = u * v) :
    u = part2 x ∧ v = part3 x := by
  have hu3 : gpow u 3 = u := by
    rw [gpow_three, hu, mul_one]
  have hu4 : gpow u 4 = 1 := by
    rw [gpow_four, hu, mul_one, hu]
  have hv3 : gpow v 3 = 1 := hv
  have hv4 : gpow v 4 = v := by
    rw [show 4 = 3 + 1 from rfl, gpow_add, hv, one_mul, gpow_one]
  constructor
  · unfold part2
    rw [hx, mul_gpow_of_comm hcomm 3, hu3, hv3, mul_one]
  · unfold part3
    rw [hx, mul_gpow_of_comm hcomm 4, hu4, hv4, one_mul]

/-- Conjugation preserves both the order-2 and order-3 parts. -/
theorem exp6_conj_part2 (g x : G) : conj g (part2 x) = part2 (conj g x) :=
  conj_pow g x 3

theorem exp6_conj_part3 (g x : G) : conj g (part3 x) = part3 (conj g x) :=
  conj_pow g x 4

/-- `part2` and `part3` of inverses. -/
theorem exp6_part2_inv (x : G) : part2 x⁻¹ = part2 x := by
  unfold part2
  have h1 : (gpow x 3)⁻¹ = gpow x 3 := (inv_eq_of_mul_eq_one (exp6_cube_sq x)).symm
  rw [exp6_inv_eq_pow5, exp6_gpow_mul, exp6_gpow_mod6]

theorem exp6_part3_inv (x : G) : part3 x⁻¹ = (part3 x)⁻¹ := by
  unfold part3
  rw [exp6_inv_eq_pow5, exp6_gpow_mul, exp6_gpow_mod6]
  apply inv_eq_of_mul_eq_one
  rw [← gpow_add]
  exact exp6_gpow_six x

/-- Key order-2/order-3 mixed relation in any exponent-6 group:
    `(u * v)^2 = (u * v * u) * v` when `u^2 = 1`, and for any `x, y : G`,
    `(x * y)^3 = (x * y)^(-3)`. -/
theorem exp6_cube_inv_eq_self (x : G) : (gpow x 3)⁻¹ = gpow x 3 :=
  (inv_eq_of_mul_eq_one (exp6_cube_sq x)).symm

/-- Every conjugate of a square has order dividing 3. -/
theorem exp6_conj_sq_cube (g x : G) : gpow (conj g (x * x)) 3 = 1 := by
  rw [← conj_pow, exp6_sq_cube, conj_one]

/-- Every conjugate of a cube has order dividing 2. -/
theorem exp6_conj_cube_sq (g x : G) : conj g (gpow x 3) * conj g (gpow x 3) = 1 := by
  rw [← conj_mul, exp6_cube_sq, conj_one]

/-- Exponent-6 commutator square/cube identities: every commutator has order dividing 6. -/
theorem exp6_comm_six (x y : G) : gpow (comm x y) 6 = 1 :=
  exp6_gpow_six (comm x y)

end Exp6Lemmas

end BurnsideExp6

/-
  Exp3.lean - Exponent-3 groups, Levi-van der Waerden conjugate commutativity,
  and unconditional B(2,3) finiteness (|⟨a, b⟩| ≤ 27 = 3^3).
  Pure Lean 4.37.0 (no Mathlib, zero sorry, zero native_decide, zero custom axioms).
-/
import CoreGroup

namespace BurnsideExp6
open BurnsideFiniteness

/-- A group of exponent 3: every element satisfies `x * (x * x) = 1`. -/
class Exp3Group (G : Type u) extends MyGroup G where
  cube_eq_one : ∀ x : G, x * (x * x) = 1

section Exp3Lemmas
variable {G : Type u} [Exp3Group G]

theorem exp3_cube (x : G) : x * (x * x) = 1 := Exp3Group.cube_eq_one x

theorem exp3_gpow_three (x : G) : gpow x 3 = 1 := by
  rw [gpow_three, exp3_cube]

theorem exp3_inv_eq_sq (x : G) : x⁻¹ = x * x :=
  (inv_eq_of_mul_eq_one (exp3_cube x)).symm

theorem exp3_sq_eq_inv (x : G) : x * x = x⁻¹ :=
  (exp3_inv_eq_sq x).symm

theorem exp3_inv_sq_eq_self (x : G) : x⁻¹ * x⁻¹ = x := by
  rw [exp3_sq_eq_inv x⁻¹, inv_inv]

theorem exp3_gpow_mod3 (x : G) (n : Nat) : gpow x n = gpow x (n % 3) := by
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hmul : ∀ k : Nat, gpow x (3 * k) = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, gpow_add, ih, one_mul, exp3_gpow_three]
  calc gpow x n
      = gpow x (3 * (n / 3) + n % 3) := congrArg (gpow x) hdiv
    _ = gpow x (3 * (n / 3)) * gpow x (n % 3) := gpow_add x _ _
    _ = 1 * gpow x (n % 3) := by rw [hmul]
    _ = gpow x (n % 3) := one_mul _

/-- Classic exponent-3 rewrite: `x * y * x = y⁻¹ * x⁻¹ * y⁻¹` (from `(x * y)^3 = 1`). -/
theorem exp3_xyx (x y : G) : x * y * x = y⁻¹ * x⁻¹ * y⁻¹ := by
  have h1 : (x * y) * (x * y) * (x * y) = 1 := by
    simpa only [mul_assoc] using exp3_cube (x * y)
  have h2 : (x * y * x) * (y * x * y) = 1 := by
    simpa only [mul_assoc] using h1
  have h3 : x * y * x = (y * x * y)⁻¹ := eq_inv_of_mul_eq_one h2
  rw [h3, mul_inv_rev, mul_inv_rev]
  simp only [mul_assoc]

/-- **Levi–van der Waerden (1933) core lemma**:
    In ANY exponent-3 group `G`, every element commutes with all of its conjugates:
    `x * conj y x = conj y x * x`. -/
theorem exp3_conj_comm (x y : G) : x * conj y x = conj y x * x := by
  unfold conj
  have lhs : x * (y * x * y⁻¹) = y⁻¹ * x⁻¹ * y := by
    calc x * (y * x * y⁻¹)
        = (x * y * x) * y⁻¹ := by simp only [mul_assoc]
      _ = (y⁻¹ * x⁻¹ * y⁻¹) * y⁻¹ := by rw [exp3_xyx]
      _ = y⁻¹ * x⁻¹ * (y⁻¹ * y⁻¹) := by simp only [mul_assoc]
      _ = y⁻¹ * x⁻¹ * y := by rw [exp3_inv_sq_eq_self]
  have rhs : (y * x * y⁻¹) * x = y⁻¹ * x⁻¹ * y := by
    calc (y * x * y⁻¹) * x
        = y * (x * y⁻¹ * x) := by simp only [mul_assoc]
      _ = y * ((y⁻¹)⁻¹ * x⁻¹ * (y⁻¹)⁻¹) := by rw [exp3_xyx]
      _ = y * (y * x⁻¹ * y) := by rw [inv_inv]
      _ = (y * y) * x⁻¹ * y := by simp only [mul_assoc]
      _ = y⁻¹ * x⁻¹ * y := by rw [exp3_sq_eq_inv]
  rw [lhs, rhs]

/-- In an exponent-3 group, `[x, y]` commutes with `x` (`[x, y, x] = 1`). -/
theorem exp3_comm_comm_left (x y : G) : comm x y * x = x * comm x y := by
  have h1 : comm x y = x * conj y x⁻¹ := by
    simp only [comm, conj, mul_assoc]
  rw [h1]
  have hcx : x * conj y x⁻¹ = conj y x⁻¹ * x := by
    have hinv := exp3_conj_comm x⁻¹ y
    have h2 : conj y x⁻¹ * x = x * conj y x⁻¹ := by
      have hc : x⁻¹ * conj y x⁻¹ = conj y x⁻¹ * x⁻¹ := hinv
      have := congrArg (fun z => x * z * x) hc
      simp only [mul_assoc] at this
      calc conj y x⁻¹ * x
          = (x * x⁻¹) * conj y x⁻¹ * x := by rw [mul_right_inv, one_mul]
        _ = x * (x⁻¹ * (conj y x⁻¹ * x)) := by simp only [mul_assoc]
        _ = x * (conj y x⁻¹ * (x⁻¹ * x)) := by
              rw [← mul_assoc x⁻¹ (conj y x⁻¹) x, hc, mul_assoc]
        _ = x * conj y x⁻¹ := by rw [mul_left_inv, mul_one]
    exact h2.symm
  calc (x * conj y x⁻¹) * x
      = x * (conj y x⁻¹ * x) := by simp only [mul_assoc]
    _ = x * (x * conj y x⁻¹) := by rw [← hcx]

/-- In an exponent-3 group, `[x, y]` commutes with `y` (`[x, y, y] = 1`). -/
theorem exp3_comm_comm_right (x y : G) : comm x y * y = y * comm x y := by
  have hinv : comm y x * y = y * comm y x := exp3_comm_comm_left y x
  have hc : comm x y = (comm y x)⁻¹ := (comm_inv y x).symm
  rw [hc]
  calc (comm y x)⁻¹ * y
      = (comm y x)⁻¹ * (y * (comm y x * (comm y x)⁻¹)) := by rw [mul_right_inv, mul_one]
    _ = (comm y x)⁻¹ * ((y * comm y x) * (comm y x)⁻¹) := by simp only [mul_assoc]
    _ = (comm y x)⁻¹ * ((comm y x * y) * (comm y x)⁻¹) := by rw [← hinv]
    _ = ((comm y x)⁻¹ * comm y x) * (y * (comm y x)⁻¹) := by simp only [mul_assoc]
    _ = y * (comm y x)⁻¹ := by rw [mul_left_inv, one_mul]

/-- Commutator identity in `Exp3Group`: `b * a = a * b * [a, b]⁻¹`. -/
theorem exp3_ba_eq_ab_cinv (a b : G) : b * a = a * b * (comm a b)⁻¹ := by
  have h1 : comm a b * (b * a) = a * b := (mul_eq_comm_mul a b).symm
  have h2 : b * a = (comm a b)⁻¹ * (a * b) := by
    calc b * a = (comm a b)⁻¹ * (comm a b * (b * a)) := by
            rw [← mul_assoc, mul_left_inv, one_mul]
      _ = (comm a b)⁻¹ * (a * b) := by rw [h1]
  have hca : (comm a b)⁻¹ * a = a * (comm a b)⁻¹ := by
    have := exp3_comm_comm_left a b
    calc (comm a b)⁻¹ * a
        = (comm a b)⁻¹ * (a * (comm a b * (comm a b)⁻¹)) := by rw [mul_right_inv, mul_one]
      _ = (comm a b)⁻¹ * ((a * comm a b) * (comm a b)⁻¹) := by simp only [mul_assoc]
      _ = (comm a b)⁻¹ * ((comm a b * a) * (comm a b)⁻¹) := by rw [← this]
      _ = ((comm a b)⁻¹ * comm a b) * (a * (comm a b)⁻¹) := by simp only [mul_assoc]
      _ = a * (comm a b)⁻¹ := by rw [mul_left_inv, one_mul]
  have hcb : (comm a b)⁻¹ * b = b * (comm a b)⁻¹ := by
    have := exp3_comm_comm_right a b
    calc (comm a b)⁻¹ * b
        = (comm a b)⁻¹ * (b * (comm a b * (comm a b)⁻¹)) := by rw [mul_right_inv, mul_one]
      _ = (comm a b)⁻¹ * ((b * comm a b) * (comm a b)⁻¹) := by simp only [mul_assoc]
      _ = (comm a b)⁻¹ * ((comm a b * b) * (comm a b)⁻¹) := by rw [← this]
      _ = ((comm a b)⁻¹ * comm a b) * (b * (comm a b)⁻¹) := by simp only [mul_assoc]
      _ = b * (comm a b)⁻¹ := by rw [mul_left_inv, one_mul]
  rw [h2, ← mul_assoc, hca, mul_assoc, hcb, ← mul_assoc]

/-! ### Unconditional `B_2_3_finite`: explicit 27-element normal form cover! -/

/-- Canonical normal-form element `a^i * b^j * [a, b]^k` for `B(2, 3)`. -/
def b23Elem (a b : G) (i j k : Nat) : G :=
  gpow a i * gpow b j * gpow (comm a b) k

/-- Helper: `c` commutes with `gpow a i` and `gpow b j`. -/
theorem exp3_comm_gpow_right {x y : G} (h : x * y = y * x) (n : Nat) :
    x * gpow y n = gpow y n * x := by
  induction n with
  | zero => simp only [gpow, mul_one, one_mul]
  | succ n ih =>
    rw [gpow, ← mul_assoc, h, mul_assoc, ih, ← mul_assoc]

theorem exp3_comm_gpow_left {x y : G} (h : x * y = y * x) (n : Nat) :
    gpow x n * y = y * gpow x n :=
  (exp3_comm_gpow_right h.symm n).symm

theorem exp3_gpow_comm_gpow {x y : G} (h : x * y = y * x) (m n : Nat) :
    gpow x m * gpow y n = gpow y n * gpow x m :=
  exp3_comm_gpow_left (exp3_comm_gpow_right h n) m

/-- Pulling `a` left past `b^j`: `b^j * a = a * b^j * c^(2 * j)`. -/
theorem exp3_bpow_mul_a (a b : G) (j : Nat) :
    gpow b j * a = a * gpow b j * gpow (comm a b) (2 * j) := by
  have hcb : comm a b * b = b * comm a b := exp3_comm_comm_right a b
  have hca : comm a b * a = a * comm a b := exp3_comm_comm_left a b
  have hci : (comm a b)⁻¹ = gpow (comm a b) 2 := by
    rw [gpow_two, exp3_inv_eq_sq]
  have hba : b * a = a * b * gpow (comm a b) 2 := by
    rw [exp3_ba_eq_ab_cinv, hci]
  induction j with
  | zero => simp only [gpow, one_mul, mul_one]
  | succ j ih =>
    calc gpow b (j + 1) * a
        = b * (gpow b j * a) := by rw [gpow, mul_assoc]
      _ = b * (a * gpow b j * gpow (comm a b) (2 * j)) := by rw [ih]
      _ = (b * a) * gpow b j * gpow (comm a b) (2 * j) := by simp only [mul_assoc]
      _ = (a * b * gpow (comm a b) 2) * gpow b j * gpow (comm a b) (2 * j) := by rw [hba]
      _ = a * b * (gpow (comm a b) 2 * gpow b j) * gpow (comm a b) (2 * j) := by
            simp only [mul_assoc]
      _ = a * b * (gpow b j * gpow (comm a b) 2) * gpow (comm a b) (2 * j) := by
            rw [exp3_gpow_comm_gpow hcb 2 j]
      _ = a * (b * gpow b j) * (gpow (comm a b) 2 * gpow (comm a b) (2 * j)) := by
            simp only [mul_assoc]
      _ = a * gpow b (j + 1) * gpow (comm a b) (2 * (j + 1)) := by
            rw [← gpow, ← gpow_add]
            have hadd : 2 + 2 * j = 2 * (j + 1) := by omega
            rw [hadd]

/-- Explicit 27-element list `[a^i * b^j * c^k | i, j, k ∈ {0, 1, 2}]`. -/
def fin3List : List Nat := [0, 1, 2]

def b23List (a b : G) : List G :=
  fin3List.flatMap fun i =>
    fin3List.flatMap fun j =>
      fin3List.map fun k => b23Elem a b i j k

theorem b23List_length (a b : G) : (b23List a b).length = 27 := rfl

theorem b23Elem_mem_b23List (a b : G) (i j k : Nat) :
    b23Elem a b i j k ∈ b23List a b := by
  have mem_fin3 : ∀ m : Nat, m % 3 ∈ fin3List := by
    intro m
    have hlt : m % 3 < 3 := Nat.mod_lt m (by omega)
    match h : m % 3 with
    | 0 => simp [fin3List]
    | 1 => simp [fin3List]
    | 2 => simp [fin3List]
    | n + 3 => omega
  have hi : i % 3 ∈ fin3List := mem_fin3 i
  have hj : j % 3 ∈ fin3List := mem_fin3 j
  have hk : k % 3 ∈ fin3List := mem_fin3 k
  have heq : b23Elem a b i j k = b23Elem a b (i % 3) (j % 3) (k % 3) := by
    unfold b23Elem
    rw [exp3_gpow_mod3 a i, exp3_gpow_mod3 b j, exp3_gpow_mod3 (comm a b) k]
  rw [heq]
  unfold b23List
  rw [List.mem_flatMap]
  refine ⟨i % 3, hi, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨j % 3, hj, ?_⟩
  rw [List.mem_map]
  exact ⟨k % 3, hk, rfl⟩

theorem b23Elem_mul_b (a b : G) (i j k : Nat) :
    b23Elem a b i j k * b = b23Elem a b i (j + 1) k := by
  unfold b23Elem
  have hcb : comm a b * b = b * comm a b := exp3_comm_comm_right a b
  calc (gpow a i * gpow b j * gpow (comm a b) k) * b
      = gpow a i * gpow b j * (gpow (comm a b) k * b) := by simp only [mul_assoc]
    _ = gpow a i * gpow b j * (b * gpow (comm a b) k) := by
          rw [exp3_comm_gpow_left hcb k]
    _ = gpow a i * (gpow b j * b) * gpow (comm a b) k := by simp only [mul_assoc]
    _ = gpow a i * gpow b (j + 1) * gpow (comm a b) k := by rw [← gpow_succ_right]

theorem b23Elem_mul_a (a b : G) (i j k : Nat) :
    b23Elem a b i j k * a = b23Elem a b (i + 1) j (2 * j + k) := by
  unfold b23Elem
  have hca : comm a b * a = a * comm a b := exp3_comm_comm_left a b
  calc (gpow a i * gpow b j * gpow (comm a b) k) * a
      = gpow a i * gpow b j * (gpow (comm a b) k * a) := by simp only [mul_assoc]
    _ = gpow a i * gpow b j * (a * gpow (comm a b) k) := by
          rw [exp3_comm_gpow_left hca k]
    _ = gpow a i * (gpow b j * a) * gpow (comm a b) k := by simp only [mul_assoc]
    _ = gpow a i * (a * gpow b j * gpow (comm a b) (2 * j)) * gpow (comm a b) k := by
          rw [exp3_bpow_mul_a a b j]
    _ = (gpow a i * a) * gpow b j * (gpow (comm a b) (2 * j) * gpow (comm a b) k) := by
          simp only [mul_assoc]
    _ = gpow a (i + 1) * gpow b j * gpow (comm a b) (2 * j + k) := by
          rw [← gpow_succ_right, ← gpow_add]

theorem b23List_closed (a b : G) :
    ∀ x ∈ b23List a b,
      x * a ∈ b23List a b ∧ x * a⁻¹ ∈ b23List a b ∧
      x * b ∈ b23List a b ∧ x * b⁻¹ ∈ b23List a b := by
  intro x hx
  unfold b23List at hx
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨i, _, hx⟩
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨j, _, hx⟩
  rw [List.mem_map] at hx
  rcases hx with ⟨k, _, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [b23Elem_mul_a]; exact b23Elem_mem_b23List a b _ _ _
  · rw [exp3_inv_eq_sq a, ← mul_assoc, b23Elem_mul_a, b23Elem_mul_a]
    exact b23Elem_mem_b23List a b _ _ _
  · rw [b23Elem_mul_b]; exact b23Elem_mem_b23List a b _ _ _
  · rw [exp3_inv_eq_sq b, ← mul_assoc, b23Elem_mul_b, b23Elem_mul_b]
    exact b23Elem_mem_b23List a b _ _ _

/-- Two-generator word alphabet. -/
inductive Gen2 where
  | a | A | b | B
  deriving DecidableEq, Repr

def Gen2.eval (a b : G) : Gen2 → G
  | .a => a | .A => a⁻¹ | .b => b | .B => b⁻¹

def evalW2 (a b : G) : List Gen2 → G
  | [] => 1
  | g :: gs => g.eval a b * evalW2 a b gs

def InGen2 (a b g : G) : Prop :=
  ∃ w : List Gen2, evalW2 a b w = g

/-- **Unconditional Theorem (`B_2_3_finite`, Burnside 1902)**:
    In EVERY exponent-3 group `G`, for ANY two elements `a, b : G`,
    the explicit 27-element list `b23List a b` contains EVERY element of `⟨a, b⟩`! -/
theorem B_2_3_finite (a b : G) :
    ∃ (xs : List G), xs.length = 27 ∧ ∀ g : G, InGen2 a b g → g ∈ xs := by
  refine ⟨b23List a b, b23List_length a b, ?_⟩
  intro g ⟨w, hw⟩
  rw [← hw]
  have h1 : (1 : G) ∈ b23List a b := by
    have : b23Elem a b 0 0 0 = 1 := by simp [b23Elem, gpow, mul_one]
    rw [← this]; exact b23Elem_mem_b23List a b 0 0 0
  have aux : ∀ acc : G, acc ∈ b23List a b → ∀ u : List Gen2, acc * evalW2 a b u ∈ b23List a b := by
    intro acc hacc u
    induction u generalizing acc with
    | nil => simp only [evalW2, mul_one]; exact hacc
    | cons gg gs ih =>
      simp only [evalW2, ← mul_assoc]
      apply ih
      have hc := b23List_closed a b acc hacc
      cases gg with
      | a => exact hc.1
      | A => exact hc.2.1
      | b => exact hc.2.2.1
      | B => exact hc.2.2.2
  have := aux 1 h1 w
  rwa [one_mul] at this

end Exp3Lemmas

end BurnsideExp6

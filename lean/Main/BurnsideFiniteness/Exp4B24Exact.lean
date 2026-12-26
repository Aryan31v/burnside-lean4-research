/-
  Exp4B24Exact.lean - Exact Non-Modular Center Identities in Exponent-4 Groups!
  Pure Lean 4.37.0 (no Mathlib, zero sorry, zero native_decide, zero custom axioms).

  Key exact theorems (valid DIRECTLY in `G`, with NO quotient / NO `mod γ_7`!):
  1. `exp4_inv_comm_sq_order2`: if `x^2 = 1`, then `[x, y]^2` has order dividing 2.
  2. `exp4_involution_comm_conj_sq`: if `x^2 = 1`, then `x` commutes with `conj (y * y) x`.
  3. **`exp4_involution_comm_sq_comm_left`**: if `x^2 = 1`, then **`[x, y]^2` commutes with `x`**!
  4. **`exp4_involution_comm_sq_comm_right`**: if `x^2 = 1`, then **`[x, y]^2` commutes with `y`**!
  5. **`exp4_inv_comm_ysq_comm_y`**: if `x^2 = 1`, then **`[[x, y^2], y] = [x, y]^2`**!
  6. Consequences for `cca := [a^2, b]^2` and `ccb := [b^2, a]^2` in ANY exponent-4 group `G`:
     - `exp4_comm_d8z_b_eq_cca`: `[[a^2, b^2], b] = [a^2, b]^2`
     - `exp4_comm_d8z_a_eq_ccb`: `[[b^2, a^2], a] = [b^2, a]^2`
     - `exp4_cca_sq_eq_one`, `exp4_cca_comm_asq`, `exp4_cca_comm_b`
     - `exp4_ccb_sq_eq_one`, `exp4_ccb_comm_bsq`, `exp4_ccb_comm_a`
     - `exp4_conj_cca_eq_comm_asq_ab`: `conj a [a^2, b]^2 = [a^2, a * b]^2`
     - `exp4_cca_comm_a_iff`: `[cca, a] = 1 ↔ [a^2, a * b]^2 = [a^2, b]^2`!
-/
import CoreGroup
import Exp4

namespace BurnsideFiniteness

section ExactInvolutionCenter
variable {G : Type u} [Exp4Group G]

private theorem inv_of_sq_one {x : G} (hx : x * x = 1) : x⁻¹ = x :=
  (inv_eq_of_mul_eq_one hx).symm

private theorem conj_sq_one {x : G} (hx : x * x = 1) (g : G) :
    conj g x * conj g x = 1 := by
  rw [← conj_mul, hx, conj_one]

private theorem conj_mul_eq (g h : G) : conj g h * g = g * h := by
  unfold conj
  calc g * h * g⁻¹ * g = g * h * (g⁻¹ * g) := by simp only [mul_assoc]
    _ = g * h := by rw [mul_left_inv, mul_one]

/-- Two involutions in an exponent-4 group commute whenever their product has order 2. -/
private theorem comm_of_sq_one {u v : G} (hu : u * u = 1) (hv : v * v = 1)
    (huv : (u * v) * (u * v) = 1) : u * v = v * u := by
  have h1 : u * v = (u * v)⁻¹ := (inv_of_sq_one huv).symm
  rw [mul_inv_rev, inv_of_sq_one hu, inv_of_sq_one hv] at h1
  exact h1

/-- If `x^2 = 1`, then `x` commutes with `y^2 * x * y⁻²`. -/
theorem exp4_involution_comm_conj_sq {x y : G} (hx : x * x = 1) :
    x * conj (y * y) x = conj (y * y) x * x := by
  have hy2 : (y * y) * (y * y) = 1 := exp4_sq_sq y
  have hy2i : (y * y)⁻¹ = y * y := inv_of_sq_one hy2
  have hx2 : conj (y * y) x * conj (y * y) x = 1 := conj_sq_one hx (y * y)
  have hprod : x * conj (y * y) x = (x * (y * y)) * (x * (y * y)) := by
    unfold conj; rw [hy2i]; simp only [mul_assoc]
  have hsq : (x * conj (y * y) x) * (x * conj (y * y) x) = 1 := by
    rw [hprod]; exact exp4_sq_sq (x * (y * y))
  exact comm_of_sq_one hx hx2 hsq

/-- Helper: `[x, y] = x * conj y x` when `x^2 = 1`. -/
theorem exp4_comm_eq_mul_conj {x y : G} (hx : x * x = 1) :
    comm x y = x * conj y x := by
  unfold comm conj
  rw [inv_of_sq_one hx]
  simp only [mul_assoc]

/-- **`[x, y]^2` has order dividing 2** whenever `x^2 = 1` (exact in `G`!). -/
theorem exp4_inv_comm_sq_order2 {x y : G} (_hx : x * x = 1) :
    (comm x y * comm x y) * (comm x y * comm x y) = 1 :=
  exp4_sq_sq (comm x y)

/-- **`exp4_involution_comm_sq_comm_left`**:
    If `x^2 = 1`, then **`[x, y]^2` commutes with `x`** (exact in `G`!). -/
theorem exp4_involution_comm_sq_comm_left {x y : G} (hx : x * x = 1) :
    (comm x y * comm x y) * x = x * (comm x y * comm x y) := by
  rw [exp4_comm_eq_mul_conj hx]
  let v := conj y x
  have hv : v * v = 1 := conj_sq_one hx y
  have hinv_x : x⁻¹ = x := inv_of_sq_one hx
  have hinv_v : v⁻¹ = v := inv_of_sq_one hv
  have hstep : x * ((x * v) * (x * v)) * x = (v * x) * (v * x) := by
    calc x * ((x * v) * (x * v)) * x
        = (x * x) * v * x * v * x := by simp only [mul_assoc]
      _ = (v * x) * (v * x) := by rw [hx, one_mul]; simp only [mul_assoc]
  have hinv_eq : (x * v) * (x * v) = (v * x) * (v * x) := by
    have h1 : (x * v) * (x * v) = ((x * v) * (x * v))⁻¹ :=
      (inv_of_sq_one (exp4_sq_sq (x * v))).symm
    rw [mul_inv_rev, mul_inv_rev, hinv_v, hinv_x] at h1
    simpa only [mul_assoc] using h1
  change ((x * v) * (x * v)) * x = x * ((x * v) * (x * v))
  calc ((x * v) * (x * v)) * x
      = (x * x) * (((x * v) * (x * v)) * x) := by rw [hx, one_mul]
    _ = x * (x * ((x * v) * (x * v)) * x) := by simp only [mul_assoc]
    _ = x * ((v * x) * (v * x)) := by rw [hstep]
    _ = x * ((x * v) * (x * v)) := by rw [← hinv_eq]

/-- Helper: product of the four `y`-conjugates of `x` equals `1` when `(x * y)^4 = y^4 = 1`. -/
private theorem four_conj_prod_eq_one (x y : G) :
    x * conj y x * conj (y * y) x * conj (y * y * y) x = 1 := by
  have hy4 : y * y * y * y = 1 := by simpa only [mul_assoc] using exp4_sq_sq y
  have hxy4 : (x * y) * (x * y) * ((x * y) * (x * y)) = 1 := exp4_sq_sq (x * y)
  have hcan1 : y⁻¹ * (y * y) = y := by
    rw [← mul_assoc, mul_left_inv, one_mul]
  have hcan2 : (y⁻¹ * y⁻¹) * (y * (y * y)) = y := by
    calc (y⁻¹ * y⁻¹) * (y * (y * y))
        = y⁻¹ * (y⁻¹ * y) * (y * y) := by simp only [mul_assoc]
      _ = y⁻¹ * (y * y) := by rw [mul_left_inv, mul_one]
      _ = y := hcan1
  have h1 : x * conj y x * conj (y * y) x * conj (y * y * y) x =
      x * y * x * y * x * y * x * (y⁻¹ * y⁻¹ * y⁻¹) := by
    have hstep1 : x * conj y x * conj (y * y) x =
        x * y * x * y * x * (y⁻¹ * y⁻¹) := by
      unfold conj; simp only [mul_inv_rev, mul_assoc]
      congr 1; congr 1; congr 1
      rw [← mul_assoc y⁻¹ y, mul_left_inv, one_mul]
    rw [hstep1]
    unfold conj; simp only [mul_inv_rev, mul_assoc]
    congr 1; congr 1; congr 1; congr 1; congr 1
    rw [← mul_assoc y⁻¹ y, mul_left_inv, one_mul, ← mul_assoc y⁻¹ y, mul_left_inv, one_mul]
  rw [h1]
  have h2 : x * y * x * y * x * y * x * (y⁻¹ * y⁻¹ * y⁻¹) =
      (x * y) * (x * y) * ((x * y) * (x * y)) * (y * y * y * y)⁻¹ := by
    simp only [mul_inv_rev, mul_assoc]
    rw [show y * (y⁻¹ * (y⁻¹ * (y⁻¹ * y⁻¹))) = y⁻¹ * (y⁻¹ * y⁻¹) by
          rw [← mul_assoc y y⁻¹, mul_right_inv, one_mul]]
  rw [h2, hxy4, hy4, inv_one, mul_one]

/-- **4-line Miracle Theorem (`exp4_involution_comm_sq_comm_right`)**:
    In ANY exponent-4 group `G`, if `x^2 = 1`, then **`[x, y]^2` commutes with `y`** (EXACT in `G`!)! -/
theorem exp4_involution_comm_sq_comm_right {x y : G} (hx : x * x = 1) :
    (comm x y * comm x y) * y = y * (comm x y * comm x y) := by
  let x0 := x
  let x1 := conj y x
  let x2 := conj (y * y) x
  let x3 := conj (y * y * y) x
  have hx0 : x0 * x0 = 1 := hx
  have hx1 : x1 * x1 = 1 := conj_sq_one hx y
  have hx2 : x2 * x2 = 1 := conj_sq_one hx (y * y)
  have hx3 : x3 * x3 = 1 := conj_sq_one hx (y * y * y)
  have h02 : x0 * x2 = x2 * x0 := exp4_involution_comm_conj_sq hx
  have h13 : x1 * x3 = x3 * x1 := by
    have := congrArg (conj y) h02
    simp only [conj_mul] at this
    change conj y x * conj y (conj (y * y) x) = conj y (conj (y * y) x) * conj y x at this
    rw [conj_comp y (y * y) x, ← mul_assoc] at this
    exact this
  have hprod1 : x0 * x1 * x2 * x3 = 1 := four_conj_prod_eq_one x y
  have h01_32 : x0 * x1 = x3 * x2 := by
    have hmul : (x0 * x1) * (x2 * x3) = 1 := by simpa only [mul_assoc] using hprod1
    calc x0 * x1 = (x0 * x1) * ((x2 * x3) * (x3 * x2)) := by
            rw [show (x2 * x3) * (x3 * x2) = 1 by
              calc (x2 * x3) * (x3 * x2) = x2 * (x3 * x3) * x2 := by simp only [mul_assoc]
                _ = x2 * x2 := by rw [hx3, mul_one]
                _ = 1 := hx2]
            rw [mul_one]
      _ = ((x0 * x1) * (x2 * x3)) * (x3 * x2) := by simp only [mul_assoc]
      _ = x3 * x2 := by rw [hmul, one_mul]
  have h12_03 : x1 * x2 = x0 * x3 := by
    have h1 : x0 * (x1 * x2) * x3 = 1 := by simpa only [mul_assoc] using hprod1
    calc x1 * x2
        = (x0 * x0) * (x1 * x2) * (x3 * x3) := by rw [hx0, hx3, one_mul, mul_one]
      _ = x0 * (x0 * (x1 * x2) * x3) * x3 := by simp only [mul_assoc]
      _ = x0 * x3 := by rw [h1, mul_one]
  have hsq_eq : (x0 * x1) * (x0 * x1) = (x1 * x2) * (x1 * x2) := by
    calc (x0 * x1) * (x0 * x1)
        = (x0 * x1) * (x3 * x2) := by rw [h01_32]
      _ = x0 * (x1 * x3) * x2 := by simp only [mul_assoc]
      _ = x0 * (x3 * x1) * x2 := by rw [h13]
      _ = (x0 * x3) * (x1 * x2) := by simp only [mul_assoc]
      _ = (x1 * x2) * (x1 * x2) := by rw [h12_03]
  have hconj : conj y ((x0 * x1) * (x0 * x1)) = (x1 * x2) * (x1 * x2) := by
    simp only [conj_mul]
    change (conj y x * conj y (conj y x)) * (conj y x * conj y (conj y x)) = (x1 * x2) * (x1 * x2)
    rw [conj_comp y y x]
  have hcomm_fix : conj y (comm x y * comm x y) = comm x y * comm x y := by
    rw [exp4_comm_eq_mul_conj hx]
    change conj y ((x0 * x1) * (x0 * x1)) = (x0 * x1) * (x0 * x1)
    rw [hconj, hsq_eq]
  have hmul : conj y (comm x y * comm x y) * y = y * (comm x y * comm x y) :=
    conj_mul_eq y (comm x y * comm x y)
  rw [hcomm_fix] at hmul
  exact hmul

/-- **3-line Miracle Theorem (`exp4_inv_comm_ysq_comm_y`)**:
    In ANY exponent-4 group `G`, if `x^2 = 1`, then **`[[x, y^2], y] = [x, y]^2`** (EXACT in `G`!)! -/
theorem exp4_inv_comm_ysq_comm_y {x y : G} (hx : x * x = 1) :
    comm (comm x (y * y)) y = comm x y * comm x y := by
  let x0 := x
  let x1 := conj y x
  let x2 := conj (y * y) x
  let x3 := conj (y * y * y) x
  have hx0 : x0 * x0 = 1 := hx
  have hx1 : x1 * x1 = 1 := conj_sq_one hx y
  have hx2 : x2 * x2 = 1 := conj_sq_one hx (y * y)
  have hx3 : x3 * x3 = 1 := conj_sq_one hx (y * y * y)
  have h02 : x0 * x2 = x2 * x0 := exp4_involution_comm_conj_sq hx
  have h13 : x1 * x3 = x3 * x1 := by
    have := congrArg (conj y) h02
    simp only [conj_mul] at this
    change conj y x * conj y (conj (y * y) x) = conj y (conj (y * y) x) * conj y x at this
    rw [conj_comp y (y * y) x, ← mul_assoc] at this
    exact this
  have h02_sq : (x0 * x2) * (x0 * x2) = 1 := by
    calc (x0 * x2) * (x0 * x2)
        = x0 * (x2 * x0) * x2 := by simp only [mul_assoc]
      _ = x0 * (x0 * x2) * x2 := by rw [h02]
      _ = (x0 * x0) * (x2 * x2) := by simp only [mul_assoc]
      _ = 1 := by rw [hx0, hx2, one_mul]
  have hprod1 : x0 * x1 * x2 * x3 = 1 := four_conj_prod_eq_one x y
  have h23_10 : x2 * x3 = x1 * x0 := by
    have hmul : (x0 * x1) * (x2 * x3) = 1 := by simpa only [mul_assoc] using hprod1
    calc x2 * x3
        = ((x1 * x0) * (x0 * x1)) * (x2 * x3) := by
            rw [show (x1 * x0) * (x0 * x1) = 1 by
              calc (x1 * x0) * (x0 * x1) = x1 * (x0 * x0) * x1 := by simp only [mul_assoc]
                _ = x1 * x1 := by rw [hx0, mul_one]
                _ = 1 := hx1]
            rw [one_mul]
      _ = (x1 * x0) * ((x0 * x1) * (x2 * x3)) := by simp only [mul_assoc]
      _ = x1 * x0 := by rw [hmul, mul_one]
  rw [exp4_comm_eq_mul_conj hx]
  have hcy2 : comm x (y * y) = x0 * x2 := exp4_comm_eq_mul_conj hx
  rw [show comm (x * conj (y * y) x) y = comm (x0 * x2) y from rfl]
  rw [exp4_comm_eq_mul_conj h02_sq, conj_mul]
  have hcj2 : conj y x2 = x3 := by
    change conj y (conj (y * y) x) = conj (y * y * y) x
    rw [conj_comp y (y * y) x, ← mul_assoc]
  rw [hcj2]
  rw [show comm x y = x0 * x1 from exp4_comm_eq_mul_conj hx]
  change (x0 * x2) * (x1 * x3) = (x0 * x1) * (x0 * x1)
  calc (x0 * x2) * (x1 * x3)
      = x0 * x2 * (x3 * x1) := by rw [h13]
    _ = x0 * (x2 * x3) * x1 := by simp only [mul_assoc]
    _ = x0 * (x1 * x0) * x1 := by rw [h23_10]
    _ = (x0 * x1) * (x0 * x1) := by simp only [mul_assoc]

/-- **Exact `D_8` bridge**: `[[a^2, b^2], b] = [a^2, b]^2` (EXACT in `G`!)! -/
theorem exp4_comm_d8z_b_eq_cca (a b : G) :
    comm (comm (a * a) (b * b)) b = comm (a * a) b * comm (a * a) b :=
  exp4_inv_comm_ysq_comm_y (exp4_sq_sq a)

/-- **Exact `D_8` bridge (symmetric)**: `[[b^2, a^2], a] = [b^2, a]^2` (EXACT in `G`!)! -/
theorem exp4_comm_d8z_a_eq_ccb (a b : G) :
    comm (comm (b * b) (a * a)) a = comm (b * b) a * comm (b * b) a :=
  exp4_inv_comm_ysq_comm_y (exp4_sq_sq b)

/-- **Exact consequences for `cca := [a^2, b]^2` and `ccb := [b^2, a]^2` in `G`!** -/
theorem exp4_cca_sq_eq_one (a b : G) :
    (comm (a * a) b * comm (a * a) b) * (comm (a * a) b * comm (a * a) b) = 1 :=
  exp4_inv_comm_sq_order2 (exp4_sq_sq a)

theorem exp4_cca_comm_asq (a b : G) :
    (comm (a * a) b * comm (a * a) b) * (a * a) = (a * a) * (comm (a * a) b * comm (a * a) b) :=
  exp4_involution_comm_sq_comm_left (exp4_sq_sq a)

theorem exp4_cca_comm_b (a b : G) :
    (comm (a * a) b * comm (a * a) b) * b = b * (comm (a * a) b * comm (a * a) b) :=
  exp4_involution_comm_sq_comm_right (exp4_sq_sq a)

theorem exp4_ccb_sq_eq_one (a b : G) :
    (comm (b * b) a * comm (b * b) a) * (comm (b * b) a * comm (b * b) a) = 1 :=
  exp4_cca_sq_eq_one b a

theorem exp4_ccb_comm_bsq (a b : G) :
    (comm (b * b) a * comm (b * b) a) * (b * b) = (b * b) * (comm (b * b) a * comm (b * b) a) :=
  exp4_cca_comm_asq b a

theorem exp4_ccb_comm_a (a b : G) :
    (comm (b * b) a * comm (b * b) a) * a = a * (comm (b * b) a * comm (b * b) a) :=
  exp4_cca_comm_b b a

/-- Exact conjugation formula: `conj a ([a^2, b]^2) = [a^2, a * b]^2`. -/
theorem exp4_conj_cca_eq_comm_asq_ab (a b : G) :
    conj a (comm (a * a) b * comm (a * a) b) = comm (a * a) (a * b) * comm (a * a) (a * b) := by
  have ha2 : (a * a) * (a * a) = 1 := exp4_sq_sq a
  have h1 : conj a (comm (a * a) b) = comm (a * a) (a * b) := by
    rw [exp4_comm_eq_mul_conj ha2, exp4_comm_eq_mul_conj ha2, conj_mul]
    rw [← conj_comp a b (a * a)]
    have hfix : conj a (a * a) = a * a := by
      unfold conj
      calc a * (a * a) * a⁻¹ = (a * a) * (a * a⁻¹) := by simp only [mul_assoc]
        _ = a * a := by rw [mul_right_inv, mul_one]
    rw [hfix]
  rw [conj_mul, h1]

/-- **`[cca, a] = 1 ↔ [a^2, a * b]^2 = [a^2, b]^2`** (exact in `G`!). -/
theorem exp4_cca_comm_a_iff (a b : G) :
    (comm (a * a) b * comm (a * a) b) * a = a * (comm (a * a) b * comm (a * a) b) ↔
    comm (a * a) (a * b) * comm (a * a) (a * b) = comm (a * a) b * comm (a * a) b := by
  rw [← exp4_conj_cca_eq_comm_asq_ab a b]
  have h := conj_mul_eq a (comm (a * a) b * comm (a * a) b)
  constructor
  · intro heq
    have : conj a (comm (a * a) b * comm (a * a) b) * a = (comm (a * a) b * comm (a * a) b) * a := by
      rw [h, heq]
    exact mul_right_cancel this
  · intro heq
    rw [← h, heq]

end ExactInvolutionCenter

end BurnsideFiniteness

/-
  Exp3Class3.lean - Levi-van der Waerden (1933) / Levi (1942) Class-3 Theorem
  for Exponent-3 Groups:
    - Every element commutes with all its conjugates, and all conjugates of `x`
      pairwise commute (`exp3_conj_pairwise_comm`).
    - `comm x⁻¹ y = (comm x y)⁻¹` and `comm x y⁻¹ = (comm x y)⁻¹`.
    - `comm (comm x y) (comm x z) = 1` (exact in `G`!).
    - Every triple commutator `t(x, y, z) := comm (comm x y) z` commutes with
      `x`, `y`, and `z` (exact in `G`!).
    - Skew-symmetry: `comm (comm x y) z = (comm (comm x z) y)⁻¹` (exact in `G`!).
    - Full centrality: `comm (comm x y) z` commutes with EVERY `w : G`
      (`γ_4(G) = {1}`, nilpotency class ≤ 3)!
  Pure Lean 4.37.0 (no Mathlib, zero sorry, zero native_decide, zero custom axioms).
-/
import CoreGroup
import Exp3

namespace BurnsideExp6
open BurnsideFiniteness

section Exp3Class3Lemmas
variable {G : Type u} [Exp3Group G]

/-- In an exponent-3 group, `u * u = 1 → u = 1`. -/
theorem exp3_eq_one_of_sq_eq_one {u : G} (h : u * u = 1) : u = 1 := by
  have hc := exp3_cube u
  rw [h, mul_one] at hc
  exact hc

/-- Commutator expansion in the right slot: `comm x (y * z) = comm x y * conj y (comm x z)`. -/
theorem comm_mul_right_eq (x y z : G) :
    comm x (y * z) = comm x y * conj y (comm x z) := by
  unfold comm conj
  calc x * (y * z) * x⁻¹ * (y * z)⁻¹
      = x * y * (z * x⁻¹ * z⁻¹) * y⁻¹ := by simp only [mul_inv_rev, mul_assoc]
    _ = x * y * 1 * (z * x⁻¹ * z⁻¹) * y⁻¹ := by rw [mul_one]
    _ = x * y * (x⁻¹ * x) * (z * x⁻¹ * z⁻¹) * y⁻¹ := by rw [mul_left_inv]
    _ = x * y * x⁻¹ * 1 * x * (z * x⁻¹ * z⁻¹) * y⁻¹ := by rw [mul_one]; simp only [mul_assoc]
    _ = x * y * x⁻¹ * (y⁻¹ * y) * x * (z * x⁻¹ * z⁻¹) * y⁻¹ := by rw [mul_left_inv]
    _ = x * y * x⁻¹ * y⁻¹ * (y * (x * z * x⁻¹ * z⁻¹) * y⁻¹) := by simp only [mul_assoc]

/-- Commutator expansion in the left slot: `comm (x * y) z = conj x (comm y z) * comm x z`. -/
theorem comm_mul_left_eq (x y z : G) :
    comm (x * y) z = conj x (comm y z) * comm x z := by
  unfold comm conj
  calc (x * y) * z * (x * y)⁻¹ * z⁻¹
      = x * y * z * y⁻¹ * x⁻¹ * z⁻¹ := by simp only [mul_inv_rev, mul_assoc]
    _ = x * y * z * y⁻¹ * 1 * x⁻¹ * z⁻¹ := by rw [mul_one]
    _ = x * y * z * y⁻¹ * (z⁻¹ * z) * x⁻¹ * z⁻¹ := by rw [mul_left_inv]
    _ = x * y * z * y⁻¹ * z⁻¹ * 1 * z * x⁻¹ * z⁻¹ := by rw [mul_one]; simp only [mul_assoc]
    _ = x * y * z * y⁻¹ * z⁻¹ * (x⁻¹ * x) * z * x⁻¹ * z⁻¹ := by rw [mul_left_inv]
    _ = x * (y * z * y⁻¹ * z⁻¹) * x⁻¹ * (x * z * x⁻¹ * z⁻¹) := by simp only [mul_assoc]

/-- Conjugation formula: `conj y x = (comm x y)⁻¹ * x`. -/
theorem conj_eq_comm_inv_mul (x y : G) :
    conj y x = (comm x y)⁻¹ * x := by
  rw [comm_inv]
  unfold comm conj
  rw [mul_assoc (y * x * y⁻¹) x⁻¹ x, mul_left_inv, mul_one]

/-- Helper: if `u` commutes with `w`, then `u⁻¹` commutes with `w`. -/
theorem mul_comm_inv_left {u w : G} (h : u * w = w * u) : u⁻¹ * w = w * u⁻¹ := by
  calc u⁻¹ * w
      = u⁻¹ * (w * (u * u⁻¹)) := by rw [mul_right_inv, mul_one]
    _ = u⁻¹ * ((w * u) * u⁻¹) := by simp only [mul_assoc]
    _ = u⁻¹ * ((u * w) * u⁻¹) := by rw [← h]
    _ = (u⁻¹ * u) * (w * u⁻¹) := by simp only [mul_assoc]
    _ = w * u⁻¹ := by rw [mul_left_inv, one_mul]

/-- Helper: if `u` commutes with `w`, then `u` commutes with `w⁻¹`. -/
theorem mul_comm_inv_right {u w : G} (h : u * w = w * u) : u * w⁻¹ = w⁻¹ * u :=
  (mul_comm_inv_left h.symm).symm

/-- Helper: if `u` and `v` both commute with `w`, then `u * v` commutes with `w`. -/
theorem mul_comm_mul_left {u v w : G} (hu : u * w = w * u) (hv : v * w = w * v) :
    (u * v) * w = w * (u * v) := by
  rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]

/-- Helper: if `w` commutes with both `u` and `v`, then `w` commutes with `u * v`. -/
theorem mul_comm_mul_right {w u v : G} (hu : w * u = u * w) (hv : w * v = v * w) :
    w * (u * v) = (u * v) * w :=
  (mul_comm_mul_left hu.symm hv.symm).symm

/-- Helper: if `w` commutes with `u` and with `u * v`, then `w` commutes with `v`. -/
theorem mul_comm_of_mul_comm_left {w u v : G} (hu : w * u = u * w)
    (huv : w * (u * v) = (u * v) * w) : w * v = v * w := by
  have hi : w * u⁻¹ = u⁻¹ * w := mul_comm_inv_right hu
  have := mul_comm_mul_right hi huv
  rwa [← mul_assoc u⁻¹ u v, mul_left_inv, one_mul] at this

/-- Helper: if `w` commutes with `u` and `v`, then `w` commutes with `conj u v`. -/
theorem mul_comm_conj {w u v : G} (hu : w * u = u * w) (hv : w * v = v * w) :
    w * conj u v = conj u v * w := by
  unfold conj
  exact mul_comm_mul_right (mul_comm_mul_right hu hv) (mul_comm_inv_right hu)

/-- Helper: if `w` commutes with `u` and `v`, then `w` commutes with `comm u v`. -/
theorem mul_comm_comm {w u v : G} (hu : w * u = u * w) (hv : w * v = v * w) :
    w * comm u v = comm u v * w := by
  unfold comm
  exact mul_comm_mul_right
    (mul_comm_mul_right (mul_comm_mul_right hu hv) (mul_comm_inv_right hu))
    (mul_comm_inv_right hv)

/-- **Key Levi–van der Waerden lemma**: ALL conjugates of `x` pairwise commute! -/
theorem exp3_conj_pairwise_comm (x y z : G) :
    conj y x * conj z x = conj z x * conj y x := by
  have h := congrArg (conj y) (exp3_conj_comm x (y⁻¹ * z))
  simp only [conj_mul] at h
  rw [conj_comp y (y⁻¹ * z) x, ← mul_assoc y y⁻¹ z, mul_right_inv, one_mul] at h
  exact h

/-- `comm x y⁻¹ = (comm x y)⁻¹` (exact in `G`!). -/
theorem exp3_comm_inv_right (x y : G) : comm x y⁻¹ = (comm x y)⁻¹ := by
  have h : comm x y⁻¹ = conj y⁻¹ (comm y x) := by
    unfold comm conj
    calc x * y⁻¹ * x⁻¹ * y⁻¹⁻¹
        = (y⁻¹ * y) * x * y⁻¹ * x⁻¹ * y := by rw [mul_left_inv, one_mul, inv_inv]
      _ = y⁻¹ * (y * x * y⁻¹ * x⁻¹) * (y⁻¹)⁻¹ := by rw [inv_inv]; simp only [mul_assoc]
  rw [h, ← comm_inv y x]
  unfold conj
  have hcy : comm y x * y⁻¹ = y⁻¹ * comm y x :=
    mul_comm_inv_right (exp3_comm_comm_left y x)
  rw [inv_inv, ← hcy, mul_assoc, mul_left_inv, mul_one, inv_inv]

/-- `comm x⁻¹ y = (comm x y)⁻¹` (exact in `G`!). -/
theorem exp3_comm_inv_left (x y : G) : comm x⁻¹ y = (comm x y)⁻¹ := by
  calc comm x⁻¹ y
      = (comm y x⁻¹)⁻¹ := (comm_inv y x⁻¹).symm
    _ = ((comm y x)⁻¹)⁻¹ := by rw [exp3_comm_inv_right]
    _ = comm y x := inv_inv _
    _ = (comm x y)⁻¹ := (comm_inv x y).symm

/-- `comm (comm x y) (comm x z) = 1` (exact in `G`!). -/
theorem exp3_comm_comm_comm_self (x y z : G) :
    comm (comm x y) (comm x z) = 1 := by
  apply comm_eq_one_of_mul_comm
  have hy : comm x y = x * (conj y x)⁻¹ := by
    simp only [comm, conj, mul_inv_rev, inv_inv, mul_assoc]
  have hz : comm x z = x * (conj z x)⁻¹ := by
    simp only [comm, conj, mul_inv_rev, inv_inv, mul_assoc]
  rw [hy, hz]
  have hxy : x * (conj y x)⁻¹ = (conj y x)⁻¹ * x :=
    mul_comm_inv_right (exp3_conj_comm x y)
  have hxz : x * (conj z x)⁻¹ = (conj z x)⁻¹ * x :=
    mul_comm_inv_right (exp3_conj_comm x z)
  have hyz : (conj y x)⁻¹ * (conj z x)⁻¹ = (conj z x)⁻¹ * (conj y x)⁻¹ :=
    mul_comm_inv_left (mul_comm_inv_right (exp3_conj_pairwise_comm x y z))
  calc (x * (conj y x)⁻¹) * (x * (conj z x)⁻¹)
      = x * ((conj y x)⁻¹ * x) * (conj z x)⁻¹ := by simp only [mul_assoc]
    _ = x * (x * (conj y x)⁻¹) * (conj z x)⁻¹ := by rw [← hxy]
    _ = x * x * ((conj y x)⁻¹ * (conj z x)⁻¹) := by simp only [mul_assoc]
    _ = x * x * ((conj z x)⁻¹ * (conj y x)⁻¹) := by rw [hyz]
    _ = x * (x * (conj z x)⁻¹) * (conj y x)⁻¹ := by simp only [mul_assoc]
    _ = x * ((conj z x)⁻¹ * x) * (conj y x)⁻¹ := by rw [hxz]
    _ = (x * (conj z x)⁻¹) * (x * (conj y x)⁻¹) := by simp only [mul_assoc]

/-- **`exp3_triple_comm_left`**: `comm (comm x z) y` commutes with `x` (exact in `G`!). -/
theorem exp3_triple_comm_left (x y z : G) :
    comm (comm x z) y * x = x * comm (comm x z) y := by
  have h_all : x * comm x (y * z) = comm x (y * z) * x :=
    (exp3_comm_comm_left x (y * z)).symm
  rw [comm_mul_right_eq] at h_all
  have h_conj : x * conj y (comm x z) = conj y (comm x z) * x :=
    mul_comm_of_mul_comm_left (exp3_comm_comm_left x y).symm h_all
  rw [conj_eq_comm_inv_mul (comm x z) y] at h_conj
  have h_inv_comm : x * (comm (comm x z) y)⁻¹ = (comm (comm x z) y)⁻¹ * x := by
    have hv : x * comm x z = comm x z * x := (exp3_comm_comm_left x z).symm
    have := mul_comm_mul_right h_conj (mul_comm_inv_right hv)
    rwa [mul_assoc _ (comm x z) (comm x z)⁻¹, mul_right_inv, mul_one] at this
  have h1 := mul_comm_inv_right h_inv_comm
  rw [inv_inv] at h1
  exact h1.symm

/-- **`exp3_triple_comm_right`**: `comm (comm x z) y` commutes with `y` (exact in `G`!). -/
theorem exp3_triple_comm_right (x y z : G) :
    comm (comm x z) y * y = y * comm (comm x z) y :=
  exp3_comm_comm_right (comm x z) y

/-- **`exp3_triple_comm_mid`**: `comm (comm x z) y` commutes with `z` (exact in `G`!). -/
theorem exp3_triple_comm_mid (x y z : G) :
    comm (comm x z) y * z = z * comm (comm x z) y := by
  have h := exp3_triple_comm_left z y x
  rw [show comm z x = (comm x z)⁻¹ from (comm_inv x z).symm, exp3_comm_inv_left] at h
  have h1 := mul_comm_inv_left h
  rw [inv_inv] at h1
  exact h1

/-- **`exp3_triple_skew`**: `comm (comm x y) z = (comm (comm x z) y)⁻¹` (exact in `G`!). -/
theorem exp3_triple_skew (x y z : G) :
    comm (comm x y) z = (comm (comm x z) y)⁻¹ := by
  let u := comm x y
  let v := comm x z
  let t := comm u z
  let s := comm v y
  have htx : t * x = x * t := exp3_triple_comm_left x z y
  have hty : t * y = y * t := exp3_triple_comm_mid x z y
  have htz : t * z = z * t := exp3_triple_comm_right x z y
  have hsx : s * x = x * s := exp3_triple_comm_left x y z
  have hsy : s * y = y * s := exp3_triple_comm_right x y z
  have hsz : s * z = z * s := exp3_triple_comm_mid x y z
  have hsu : s * u = u * s := mul_comm_comm hsx hsy
  have hti_y : t⁻¹ * y = y * t⁻¹ := mul_comm_inv_left hty
  have hsi_z : s⁻¹ * z = z * s⁻¹ := mul_comm_inv_left hsz
  have hsi_y : s⁻¹ * y = y * s⁻¹ := mul_comm_inv_left hsy
  have hsi_u : s⁻¹ * u = u * s⁻¹ := mul_comm_inv_left hsu
  have hsi_v : s⁻¹ * v = v * s⁻¹ := mul_comm_inv_left (exp3_comm_comm_left v y)
  have h_fix : conj (y * z) (comm x (y * z)) = comm x (y * z) := by
    unfold conj
    rw [(exp3_comm_comm_right x (y * z)).symm, mul_assoc, mul_right_inv, mul_one]
  rw [comm_mul_right_eq x y z, conj_eq_comm_inv_mul v y] at h_fix
  change conj (y * z) (u * (s⁻¹ * v)) = u * (s⁻¹ * v) at h_fix
  rw [← conj_comp y z (u * (s⁻¹ * v)), conj_mul, conj_mul, conj_mul, conj_mul] at h_fix
  have hcz_u : conj z u = t⁻¹ * u := conj_eq_comm_inv_mul u z
  have hcz_si : conj z s⁻¹ = s⁻¹ := by
    unfold conj; rw [← hsi_z, mul_assoc, mul_right_inv, mul_one]
  have hcz_v : conj z v = v := by
    unfold conj; rw [(exp3_comm_comm_right x z).symm, mul_assoc, mul_right_inv, mul_one]
  have hcy_ti : conj y t⁻¹ = t⁻¹ := by
    unfold conj; rw [← hti_y, mul_assoc, mul_right_inv, mul_one]
  have hcy_u : conj y u = u := by
    unfold conj; rw [(exp3_comm_comm_right x y).symm, mul_assoc, mul_right_inv, mul_one]
  have hcy_si : conj y s⁻¹ = s⁻¹ := by
    unfold conj; rw [← hsi_y, mul_assoc, mul_right_inv, mul_one]
  have hcy_v : conj y v = s⁻¹ * v := conj_eq_comm_inv_mul v y
  rw [hcz_u, hcz_si, hcz_v, conj_mul, hcy_ti, hcy_u, hcy_si, hcy_v] at h_fix
  have h_lhs : t⁻¹ * u * (s⁻¹ * (s⁻¹ * v)) = (t⁻¹ * s⁻¹) * (u * (s⁻¹ * v)) := by
    calc t⁻¹ * u * (s⁻¹ * (s⁻¹ * v))
        = t⁻¹ * (u * s⁻¹) * (s⁻¹ * v) := by simp only [mul_assoc]
      _ = t⁻¹ * (s⁻¹ * u) * (s⁻¹ * v) := by rw [← hsi_u]
      _ = (t⁻¹ * s⁻¹) * (u * (s⁻¹ * v)) := by simp only [mul_assoc]
  rw [h_lhs] at h_fix
  have h1 : t⁻¹ * s⁻¹ = 1 := by
    apply mul_right_cancel (c := u * (s⁻¹ * v))
    rw [h_fix, one_mul]
  have h2 : t⁻¹ = s := by
    have h3 : s⁻¹ = t⁻¹⁻¹ := inv_eq_of_mul_eq_one h1
    rw [inv_inv] at h3
    have h4 := congrArg (fun z => z⁻¹) h3
    rw [inv_inv] at h4
    exact h4.symm
  have h5 := congrArg (fun z => z⁻¹) h2
  rwa [inv_inv] at h5

/-- **`exp3_triple_cyclic`**: `comm (comm x y) z = comm (comm y z) x` (exact in `G`!). -/
theorem exp3_triple_cyclic (x y z : G) :
    comm (comm x y) z = comm (comm y z) x := by
  calc comm (comm x y) z
      = (comm (comm y x) z)⁻¹ := by
          rw [show comm x y = (comm y x)⁻¹ from (comm_inv y x).symm, exp3_comm_inv_left]
    _ = ((comm (comm y z) x)⁻¹)⁻¹ := by rw [exp3_triple_skew y x z]
    _ = comm (comm y z) x := inv_inv _

/-- The 4-fold left-normed commutator `Q(x, y, z, w) := [[[x, y], z], w]`. -/
private def Q4 (x y z w : G) : G := comm (comm (comm x y) z) w

private theorem Q4_eq_comm_comm (x y z w : G) :
    Q4 x y z w = comm (comm z w) (comm x y) :=
  exp3_triple_cyclic (comm x y) z w

private theorem Q4_swap12 (x y z w : G) :
    Q4 y x z w = (Q4 x y z w)⁻¹ := by
  unfold Q4
  rw [show comm y x = (comm x y)⁻¹ from (comm_inv x y).symm,
      exp3_comm_inv_left, exp3_comm_inv_left]

private theorem Q4_swap23 (x y z w : G) :
    Q4 x z y w = (Q4 x y z w)⁻¹ := by
  unfold Q4
  rw [exp3_triple_skew x z y, exp3_comm_inv_left]

private theorem Q4_swap34 (x y z w : G) :
    Q4 x y w z = (Q4 x y z w)⁻¹ := by
  unfold Q4
  exact exp3_triple_skew (comm x y) w z

/-- **`exp3_triple_central` (Levi–van der Waerden 1933 / Levi 1942)**:
    In ANY exponent-3 group `G`, EVERY 4-fold commutator vanishes:
    `comm (comm (comm x y) z) w = 1`!
    Proof: `Q(x, y, z, w) = [[z, w], [x, y]]` is alternating in `(x, y, z, w)`, so the
    even permutation `(x, y, z, w) ↦ (z, w, x, y)` preserves `Q`, while `comm_inv`
    inverts `[[z, w], [x, y]]`! Thus `Q^2 = 1`, and since `Q^3 = 1`, `Q = 1`! -/
theorem exp3_Q4_eq_one (x y z w : G) :
    comm (comm (comm x y) z) w = 1 := by
  have heven : Q4 z w x y = Q4 x y z w := by
    calc Q4 z w x y
        = (Q4 z x w y)⁻¹ := Q4_swap23 z x w y
      _ = ((Q4 x z w y)⁻¹)⁻¹ := congrArg (fun u => u⁻¹) (Q4_swap12 x z w y)
      _ = Q4 x z w y := inv_inv _
      _ = (Q4 x z y w)⁻¹ := Q4_swap34 x z y w
      _ = ((Q4 x y z w)⁻¹)⁻¹ := congrArg (fun u => u⁻¹) (Q4_swap23 x y z w)
      _ = Q4 x y z w := inv_inv _
  have hinv : Q4 z w x y = (Q4 x y z w)⁻¹ := by
    rw [Q4_eq_comm_comm z w x y, Q4_eq_comm_comm x y z w, comm_inv]
  have hself : Q4 x y z w = (Q4 x y z w)⁻¹ := heven.symm.trans hinv
  have hsq : Q4 x y z w * Q4 x y z w = 1 := by
    calc Q4 x y z w * Q4 x y z w
        = Q4 x y z w * (Q4 x y z w)⁻¹ := by rw [← hself]
      _ = 1 := mul_right_inv _
  exact exp3_eq_one_of_sq_eq_one hsq

/-- **`exp3_triple_central`**: Every triple commutator `[[x, y], z]` is **central** in `G`! -/
theorem exp3_triple_central (x y z w : G) :
    comm (comm x y) z * w = w * comm (comm x y) z :=
  mul_comm_of_comm_eq_one (exp3_Q4_eq_one x y z w)

/-- **`exp3_comm_comm_comm_eq_one`**: Any two commutators commute (`γ_2(G)` is abelian!). -/
theorem exp3_comm_comm_comm_eq_one (x y z w : G) :
    comm (comm x y) (comm z w) = 1 := by
  rw [← Q4_eq_comm_comm z w x y]
  exact exp3_Q4_eq_one z w x y

/-- Multiplicativity of triple commutators in the 3rd slot (now exact in `G`!). -/
theorem exp3_triple_mul_right (x y z1 z2 : G) :
    comm (comm x y) (z1 * z2) = comm (comm x y) z1 * comm (comm x y) z2 := by
  rw [comm_mul_right_eq]
  have hc : conj z1 (comm (comm x y) z2) = comm (comm x y) z2 := by
    unfold conj
    rw [(exp3_triple_central x y z2 z1).symm, mul_assoc, mul_right_inv, mul_one]
  rw [hc]

/-- Full expansion of `comm x (y * z)` in any exponent-3 group (exact in `G`!). -/
theorem exp3_comm_mul_right (x y z : G) :
    comm x (y * z) = comm x y * comm x z * (comm (comm x z) y)⁻¹ := by
  rw [comm_mul_right_eq, conj_eq_comm_inv_mul]
  have h1 : (comm (comm x z) y)⁻¹ * comm x z = comm x z * (comm (comm x z) y)⁻¹ :=
    (exp3_triple_central x z y (comm x z)).symm |> mul_comm_inv_right |> Eq.symm
  rw [h1, mul_assoc]

/-- Full expansion of `comm (x * y) z` in any exponent-3 group (exact in `G`!). -/
theorem exp3_comm_mul_left (x y z : G) :
    comm (x * y) z = comm x z * comm y z * (comm (comm y z) x)⁻¹ := by
  rw [comm_mul_left_eq, conj_eq_comm_inv_mul]
  have h1 : comm y z * comm x z = comm x z * comm y z :=
    mul_comm_of_comm_eq_one (exp3_comm_comm_comm_eq_one y z x z)
  have h2 : (comm (comm y z) x)⁻¹ * (comm y z * comm x z) =
      (comm y z * comm x z) * (comm (comm y z) x)⁻¹ :=
    (exp3_triple_central y z x (comm y z * comm x z)).symm |> mul_comm_inv_right |> Eq.symm
  calc (comm (comm y z) x)⁻¹ * comm y z * comm x z
      = (comm (comm y z) x)⁻¹ * (comm y z * comm x z) := by simp only [mul_assoc]
    _ = (comm y z * comm x z) * (comm (comm y z) x)⁻¹ := h2
    _ = (comm x z * comm y z) * (comm (comm y z) x)⁻¹ := by rw [h1]

/-- Multiplicativity of triple commutators in the 2nd slot. -/
theorem exp3_triple_mul_mid (x y1 y2 z : G) :
    comm (comm x (y1 * y2)) z = comm (comm x y1) z * comm (comm x y2) z := by
  rw [exp3_triple_skew x (y1 * y2) z, exp3_triple_mul_right x z y1 y2, mul_inv_rev]
  have h1 : (comm (comm x z) y2)⁻¹ * (comm (comm x z) y1)⁻¹ =
      (comm (comm x z) y1)⁻¹ * (comm (comm x z) y2)⁻¹ :=
    mul_comm_inv_left (mul_comm_inv_right (exp3_triple_central x z y2 (comm (comm x z) y1)))
  rw [h1, ← exp3_triple_skew x y1 z, ← exp3_triple_skew x y2 z]

/-- Multiplicativity of triple commutators in the 1st slot. -/
theorem exp3_triple_mul_left (x1 x2 y z : G) :
    comm (comm (x1 * x2) y) z = comm (comm x1 y) z * comm (comm x2 y) z := by
  rw [exp3_triple_cyclic (x1 * x2) y z, exp3_triple_mul_right y z x1 x2,
      ← exp3_triple_cyclic x1 y z, ← exp3_triple_cyclic x2 y z]

end Exp3Class3Lemmas

end BurnsideExp6

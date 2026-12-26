/-
  Exp6HallCore.lean - Core Hall (1958) exponent-6 structural theorems:
    1. Two-involution dihedral bound (`|⟨u, v⟩| ≤ 12`).
    2. Unconditional finiteness of `⟨u, t | u² = t³ = 1⟩` in ANY `Exp6Group`
       with explicit 216-element normal-form cover (`exp6_C2_C3_finite_216`),
       via the exact 3-line commutativity proof `[u₀*u₁, u₁*u₂] = 1`!
    3. Fitting-style product `O2(G) * O3(G)`: normal subgroup of `G`,
       nilpotent of class ≤ 3 (`O2_O3_prod_class3`).
    4. Fitting-style finiteness via `G / (O2(G) * O3(G))`
       (`exp6_finite_of_quot_O2_O3_prod_finite`) and one-generator normal
       extension (`exp6_finite_of_normal_plus_one_gen`).
  Pure Lean 4.37.0 (no Mathlib, zero sorry, zero native_decide, zero custom axioms).
-/
import CoreGroup
import Exp2
import Exp3
import Exp3Class3
import Exp3Bm3
import Exp6
import Schreier
import ExtFinite
import Quotient
import Exp6HallRed
import Exp6HallLemmas
import SchreierTree
import O3AndSeries

namespace BurnsideExp6
open BurnsideFiniteness

/-! ## Helpers -/
section LocalHelpers
variable {G : Type u} [Exp6Group G]

private theorem gpow_zero' (x : G) : gpow x 0 = 1 := rfl

private theorem gpow_one' (x : G) : gpow x 1 = x := gpow_one x

private theorem gpow_succ_left (x : G) (n : Nat) : gpow x (n + 1) = x * gpow x n := rfl

private theorem gpow_mod6_lt (x : G) (n : Nat) :
    ∃ k : Nat, k < 6 ∧ gpow x n = gpow x k :=
  ⟨n % 6, Nat.mod_lt n (by omega), exp6_gpow_mod6 x n⟩

private theorem gpow_inv_eq_gpow_sub (x : G) (k : Nat) (hk : k < 6) :
    gpow x⁻¹ k = gpow x ((6 - k) % 6) := by
  rw [exp6_inv_eq_pow5 x, exp6_gpow_mul, exp6_gpow_mod6]
  have hmod : (5 * k) % 6 = (6 - k) % 6 := by omega
  rw [hmod]

private theorem gpow_comm_of_comm {a b : G} (h : a * b = b * a) (m n : Nat) :
    gpow a m * gpow b n = gpow b n * gpow a m := by
  have h1 : ∀ k : Nat, gpow a k * b = b * gpow a k := by
    intro k
    induction k with
    | zero => simp [gpow_zero', one_mul, mul_one]
    | succ k ih =>
      rw [gpow_succ_left, mul_assoc, ih, ← mul_assoc, h, mul_assoc]
  induction n with
  | zero => simp [gpow_zero', one_mul, mul_one]
  | succ n ih =>
    rw [gpow_succ_left, ← mul_assoc, ih, mul_assoc, h1 m, ← mul_assoc]

end LocalHelpers

/-! ## 1. Two-Involution Dihedral Bound (`|⟨u, v⟩| ≤ 12`) -/
section TwoInvolutions
variable {G : Type u} [Exp6Group G]

/-- In any `Exp6Group`, for two involutions `u, v`, `u * (u * v) * u = (u * v)⁻¹`. -/
theorem exp6_involution_inverts_prod {u v : G} (hu : u * u = 1) (hv : v * v = 1) :
    u * (u * v) * u = (u * v)⁻¹ := by
  rw [exp6_involution_mul_inv hu hv, ← mul_assoc u u v, hu, one_mul]

/-- Right-side conjugation of `(u * v)^n` by `u` equals `(u * v)⁻¹ ^ n`. -/
theorem exp6_involution_inverts_gpow {u v : G} (hu : u * u = 1) (hv : v * v = 1) (n : Nat) :
    u * gpow (u * v) n = gpow (u * v)⁻¹ n * u := by
  induction n with
  | zero => rw [gpow_zero', gpow_zero', mul_one, one_mul]
  | succ n ih =>
    have hstep : u * (u * v) = (u * v)⁻¹ * u := by
      have h := exp6_involution_inverts_prod hu hv
      calc u * (u * v)
          = (u * (u * v) * u) * u := by simp only [mul_assoc, hu, mul_one]
        _ = (u * v)⁻¹ * u := by rw [h]
    calc u * gpow (u * v) (n + 1)
        = (u * (u * v)) * gpow (u * v) n := by rw [gpow_succ_left, mul_assoc]
      _ = ((u * v)⁻¹ * u) * gpow (u * v) n := by rw [hstep]
      _ = (u * v)⁻¹ * (u * gpow (u * v) n) := by simp only [mul_assoc]
      _ = (u * v)⁻¹ * (gpow (u * v)⁻¹ n * u) := by rw [ih]
      _ = gpow (u * v)⁻¹ (n + 1) * u := by rw [← mul_assoc, ← gpow_succ_left]

/-- Explicit 12-element covering list for `⟨u, v⟩` when `u² = v² = 1`. -/
def dihedral12Cover (u v : G) : List G :=
  let c := u * v
  [1, c, gpow c 2, gpow c 3, gpow c 4, gpow c 5,
   u, u * c, u * gpow c 2, u * gpow c 3, u * gpow c 4, u * gpow c 5]

theorem dihedral12Cover_length (u v : G) : (dihedral12Cover u v).length = 12 := rfl

/-- **Every pair of involutions in an `Exp6Group` generates a subgroup of size ≤ 12!** -/
theorem exp6_two_involutions_cover {u v : G} (hu : u * u = 1) (hv : v * v = 1)
    {g : G} (hg : InGen [u, v] g) : g ∈ dihedral12Cover u v := by
  let c := u * v
  have hmem_form : ∀ (ε : Bool) (n : Nat),
      (if ε then u * gpow c n else gpow c n) ∈ dihedral12Cover u v := by
    intro ε n
    rcases gpow_mod6_lt c n with ⟨k, hk, hck⟩
    rw [hck]
    have h0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;> cases ε <;>
      simp [dihedral12Cover, gpow_zero', gpow_one']
  have hswap : ∀ n : Nat, gpow c n * u = u * gpow c ((6 - n % 6) % 6) := by
    intro n
    have h1 := exp6_involution_inverts_gpow hu hv n
    have h2 : gpow c n * u = u * gpow c⁻¹ n := by
      have := congrArg (fun z => u * z) h1
      simp only [← mul_assoc, hu, one_mul] at this
      exact this.symm
    rw [h2, exp6_gpow_mod6 c⁻¹ n, gpow_inv_eq_gpow_sub c (n % 6) (Nat.mod_lt _ (by omega))]
  have hnf : ∀ {x : G}, InGen [u, v] x →
      ∃ (ε : Bool) (n : Nat), x = if ε then u * gpow c n else gpow c n := by
    intro x hx
    induction hx with
    | one => exact ⟨false, 0, by simp [gpow_zero']⟩
    | gen hs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨true, 0, by simp [gpow_zero', mul_one]⟩
      · exact ⟨true, 1, by simp [c, gpow_one', ← mul_assoc, hu, one_mul]⟩
    | inv hs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · have hui : u⁻¹ = u := (inv_eq_of_mul_eq_one hu).symm
        exact ⟨true, 0, by simp [hui, gpow_zero', mul_one]⟩
      · have hvi : v⁻¹ = v := (inv_eq_of_mul_eq_one hv).symm
        exact ⟨true, 1, by simp [hvi, c, gpow_one', ← mul_assoc, hu, one_mul]⟩
    | mul _ _ ih1 ih2 =>
      rcases ih1 with ⟨e1, n1, rfl⟩
      rcases ih2 with ⟨e2, n2, rfl⟩
      cases e1 <;> cases e2
      · exact ⟨false, n1 + n2, by simp only [Bool.false_eq_true, ↓reduceIte, ← gpow_add]⟩
      · refine ⟨true, (6 - n1 % 6) % 6 + n2, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← mul_assoc, hswap n1, mul_assoc, ← gpow_add]
      · refine ⟨true, n1 + n2, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, mul_assoc, ← gpow_add]
      · refine ⟨false, (6 - n1 % 6) % 6 + n2, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        calc (u * gpow c n1) * (u * gpow c n2)
            = u * (gpow c n1 * u) * gpow c n2 := by simp only [mul_assoc]
          _ = u * (u * gpow c ((6 - n1 % 6) % 6)) * gpow c n2 := by rw [hswap n1]
          _ = (u * u) * gpow c ((6 - n1 % 6) % 6) * gpow c n2 := by simp only [mul_assoc]
          _ = gpow c ((6 - n1 % 6) % 6 + n2) := by rw [hu, one_mul, ← gpow_add]
  rcases hnf hg with ⟨ε, n, rfl⟩
  exact hmem_form ε n

end TwoInvolutions

/-! ## 2. Unconditional Finiteness of `⟨u, t | u² = t³ = 1⟩` in ANY `Exp6Group` (`≤ 216`) -/
section C2StarC3
variable {G : Type u} [Exp6Group G]

/-- Three conjugate involutions `u₀ = u`, `u₁ = conj t u`, `u₂ = conj (t*t) u` satisfy
    `u₀ * u₁ * u₂ = (u * t)^3`, hence `(u₀ * u₁ * u₂)^2 = 1`! -/
theorem exp6_conj_involution_triple_eq_cube {u t : G} (ht : gpow t 3 = 1) :
    u * conj t u * conj (t * t) u = gpow (u * t) 3 := by
  have ht3 : t * t * t = 1 := by
    have : gpow t 3 = t * t * t := by rw [gpow_three]
    rw [← this, ht]
  have hti : t⁻¹ = t * t := (inv_eq_of_mul_eq_one ht3).symm
  have ht2i : (t * t)⁻¹ = t := (inv_eq_of_mul_eq_one (by rw [mul_assoc]; exact ht3)).symm
  unfold conj
  rw [hti, ht2i, gpow_three]
  simp only [mul_assoc]
  rw [show t * (t * (t * u)) = (t * t * t) * u by simp only [mul_assoc], ht3, one_mul]

/-- **`(u₀ * u₁ * u₂)^2 = 1` for ANY `u² = 1, t³ = 1` in any `Exp6Group`.** -/
theorem exp6_conj_involution_triple_sq {u t : G} (ht : gpow t 3 = 1) :
    (u * conj t u * conj (t * t) u) * (u * conj t u * conj (t * t) u) = 1 := by
  rw [exp6_conj_involution_triple_eq_cube ht]
  exact exp6_cube_sq (u * t)

/-- If three involutions satisfy `(u₀ * u₁ * u₂)^2 = 1`, then
    **`u₀ * u₁` and `u₁ * u₂` commute!** -/
theorem exp6_triple_involutions_comm {u₀ u₁ u₂ : G}
    (h0 : u₀ * u₀ = 1) (h1 : u₁ * u₁ = 1) (h2 : u₂ * u₂ = 1)
    (htrip : (u₀ * u₁ * u₂) * (u₀ * u₁ * u₂) = 1) :
    (u₀ * u₁) * (u₁ * u₂) = (u₁ * u₂) * (u₀ * u₁) := by
  have hu0i : u₀⁻¹ = u₀ := (inv_eq_of_mul_eq_one h0).symm
  have hu1i : u₁⁻¹ = u₁ := (inv_eq_of_mul_eq_one h1).symm
  have hu2i : u₂⁻¹ = u₂ := (inv_eq_of_mul_eq_one h2).symm
  have hrev : u₀ * u₁ * u₂ = u₂ * u₁ * u₀ := by
    have hi : u₀ * u₁ * u₂ = (u₀ * u₁ * u₂)⁻¹ := (inv_eq_of_mul_eq_one htrip).symm
    rw [hi]
    simp only [mul_inv_rev, hu0i, hu1i, hu2i, mul_assoc]
  have hconj0 : u₀ * (u₁ * u₂) * u₀ = u₂ * u₁ := by
    calc u₀ * (u₁ * u₂) * u₀
        = (u₀ * u₁ * u₂) * u₀ := by simp only [mul_assoc]
      _ = (u₂ * u₁ * u₀) * u₀ := by rw [hrev]
      _ = u₂ * u₁ * (u₀ * u₀) := by simp only [mul_assoc]
      _ = u₂ * u₁ := by rw [h0, mul_one]
  have hstep : (u₀ * u₁) * (u₁ * u₂) * (u₁ * u₀) = u₁ * u₂ := by
    calc (u₀ * u₁) * (u₁ * u₂) * (u₁ * u₀)
        = u₀ * ((u₁ * u₁) * u₂ * u₁) * u₀ := by simp only [mul_assoc]
      _ = u₀ * (u₂ * u₁) * u₀ := by rw [h1, one_mul]
      _ = (u₀ * (u₁ * u₂) * u₀)⁻¹ := by
            rw [hconj0, mul_inv_rev, hu1i, hu2i]
            have hinv : (u₂ * u₁)⁻¹ = u₁ * u₂ := by rw [mul_inv_rev, hu1i, hu2i]
            -- use u₀ * u₂ * u₁ * u₀ = (u₀ * u₁ * u₂ * u₀)⁻¹ directly:
            exact (by
              have : (u₀ * (u₁ * u₂) * u₀)⁻¹ = u₀ * (u₂ * u₁) * u₀ := by
                simp only [mul_inv_rev, hu0i, hu1i, hu2i, mul_assoc]
              exact this.symm)
      _ = (u₂ * u₁)⁻¹ := by rw [hconj0]
      _ = u₁ * u₂ := by rw [mul_inv_rev, hu1i, hu2i]
  have hinv_xy : (u₁ * u₀) * (u₀ * u₁) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc u₀ u₀ u₁, h0, one_mul, h1]
  calc (u₀ * u₁) * (u₁ * u₂)
      = ((u₀ * u₁) * (u₁ * u₂) * (u₁ * u₀)) * (u₀ * u₁) := by
          rw [mul_assoc _ (u₁ * u₀) (u₀ * u₁), hinv_xy, mul_one]
    _ = (u₁ * u₂) * (u₀ * u₁) := by rw [hstep]

/-- Explicit 216-element normal-form covering list for `⟨u, t | u² = t³ = 1⟩`. -/
def c2c3Cover (u t : G) : List G :=
  let u₀ := u
  let u₁ := conj t u
  let u₂ := conj (t * t) u
  let x := u₀ * u₁
  let y := u₁ * u₂
  (List.range 6).flatMap fun i =>
    (List.range 6).flatMap fun j =>
      [false, true].flatMap fun ε =>
        (List.range 3).map fun δ =>
          gpow x i * gpow y j * (if ε then u₀ else 1) * gpow t δ

theorem c2c3Cover_length (u t : G) : (c2c3Cover u t).length = 216 := by
  decide +kernel

/-- **Unconditional Finiteness of `⟨u, t | u² = t³ = 1⟩` in ANY `Exp6Group`!**
    Every element of the subgroup generated by an involution `u` and an order-3
    element `t` lies in the explicit 216-element normal-form list `c2c3Cover u t`. -/
theorem exp6_C2_C3_finite_216 {u t : G} (hu : u * u = 1) (ht : gpow t 3 = 1)
    {g : G} (hg : InGen [u, t] g) : g ∈ c2c3Cover u t := by
  let u₀ := u
  let u₁ := conj t u
  let u₂ := conj (t * t) u
  let x := u₀ * u₁
  let y := u₁ * u₂
  have h0 : u₀ * u₀ = 1 := hu
  have h1 : u₁ * u₁ = 1 := by
    change conj t u * conj t u = 1
    rw [← conj_mul, hu, conj_one]
  have h2 : u₂ * u₂ = 1 := by
    change conj (t * t) u * conj (t * t) u = 1
    rw [← conj_mul, hu, conj_one]
  have ht3 : t * t * t = 1 := by
    have : gpow t 3 = t * t * t := by rw [gpow_three]
    rw [← this, ht]
  have hti : t⁻¹ = t * t := (inv_eq_of_mul_eq_one ht3).symm
  have ht2i : (t * t)⁻¹ = t := (inv_eq_of_mul_eq_one (by rw [mul_assoc]; exact ht3)).symm
  have htrip : (u₀ * u₁ * u₂) * (u₀ * u₁ * u₂) = 1 := exp6_conj_involution_triple_sq ht
  have hxy : x * y = y * x := exp6_triple_involutions_comm h0 h1 h2 htrip
  have hu0_x : u₀ * x = x⁻¹ * u₀ := by
    have hxi : x⁻¹ = u₁ * u₀ := exp6_involution_mul_inv h0 h1
    rw [hxi]; simp only [x, ← mul_assoc, h0, one_mul]
  have hu0_y : u₀ * y = y⁻¹ * u₀ := by
    have hrev : u₀ * u₁ * u₂ = u₂ * u₁ * u₀ := by
      have hi := (inv_eq_of_mul_eq_one htrip).symm
      have hu0i : u₀⁻¹ = u₀ := (inv_eq_of_mul_eq_one h0).symm
      have hu1i : u₁⁻¹ = u₁ := (inv_eq_of_mul_eq_one h1).symm
      have hu2i : u₂⁻¹ = u₂ := (inv_eq_of_mul_eq_one h2).symm
      rw [hi]; simp only [mul_inv_rev, hu0i, hu1i, hu2i, mul_assoc]
    have hyi : y⁻¹ = u₂ * u₁ := exp6_involution_mul_inv h1 h2
    rw [hyi]; simpa only [y, mul_assoc] using hrev
  have ht_u0 : t * u₀ = u₀ * x * t := by
    calc t * u₀
        = (t * u₀ * t⁻¹) * t := by simp only [mul_assoc, mul_left_inv, mul_one]
      _ = u₁ * t := rfl
      _ = (u₀ * (u₀ * u₁)) * t := by rw [← mul_assoc u₀ u₀ u₁, h0, one_mul]
      _ = u₀ * x * t := rfl
  have hcu1 : conj t u₁ = u₂ := by
    change t * (t * u * t⁻¹) * t⁻¹ = (t * t) * u * (t * t)⁻¹
    simp only [mul_inv_rev, mul_assoc]
  have hcu2 : conj t u₂ = u₀ := by
    change t * ((t * t) * u * (t * t)⁻¹) * t⁻¹ = u
    rw [ht2i, hti]
    simp only [mul_assoc]
    rw [show t * (t * (t * u)) = (t * t * t) * u by simp only [mul_assoc], ht3, one_mul]
    rw [show t * (t * t) = t * t * t by simp only [mul_assoc], ht3, mul_one]
  have ht_x : t * x = y * t := by
    calc t * x
        = conj t (u₀ * u₁) * t := by unfold conj; simp only [mul_assoc, mul_left_inv, mul_one]
      _ = (conj t u₀ * conj t u₁) * t := by rw [conj_mul]
      _ = (u₁ * u₂) * t := by rw [hcu1]
      _ = y * t := rfl
  have ht_y : t * y = x⁻¹ * y⁻¹ * t := by
    have hxy_prod : x * y = u₀ * u₂ := by
      simp only [x, y, mul_assoc]
      rw [← mul_assoc u₁ u₁ u₂, h1, one_mul]
    have hu2u0 : u₂ * u₀ = x⁻¹ * y⁻¹ := by
      have hi : (x * y)⁻¹ = u₂ * u₀ := by
        rw [hxy_prod]; exact exp6_involution_mul_inv h0 h2
      rw [← hi, mul_inv_rev]
      rw [exp6_inv_eq_pow5 y, exp6_inv_eq_pow5 x]
      exact (gpow_comm_of_comm hxy 5 5).symm
    calc t * y
        = conj t (u₁ * u₂) * t := by unfold conj; simp only [mul_assoc, mul_left_inv, mul_one]
      _ = (conj t u₁ * conj t u₂) * t := by rw [conj_mul]
      _ = (u₂ * u₀) * t := by rw [hcu1, hcu2]
      _ = x⁻¹ * y⁻¹ * t := by rw [hu2u0]
  have hu0_gx : ∀ n : Nat, u₀ * gpow x n = gpow x⁻¹ n * u₀ := by
    intro n; induction n with
    | zero => rw [gpow_zero', gpow_zero', mul_one, one_mul]
    | succ n ih =>
      calc u₀ * gpow x (n + 1)
          = (u₀ * x) * gpow x n := by rw [gpow_succ_left, mul_assoc]
        _ = (x⁻¹ * u₀) * gpow x n := by rw [hu0_x]
        _ = x⁻¹ * (u₀ * gpow x n) := by simp only [mul_assoc]
        _ = x⁻¹ * (gpow x⁻¹ n * u₀) := by rw [ih]
        _ = gpow x⁻¹ (n + 1) * u₀ := by rw [← mul_assoc, ← gpow_succ_left]
  have hu0_gy : ∀ n : Nat, u₀ * gpow y n = gpow y⁻¹ n * u₀ := by
    intro n; induction n with
    | zero => rw [gpow_zero', gpow_zero', mul_one, one_mul]
    | succ n ih =>
      calc u₀ * gpow y (n + 1)
          = (u₀ * y) * gpow y n := by rw [gpow_succ_left, mul_assoc]
        _ = (y⁻¹ * u₀) * gpow y n := by rw [hu0_y]
        _ = y⁻¹ * (u₀ * gpow y n) := by simp only [mul_assoc]
        _ = y⁻¹ * (gpow y⁻¹ n * u₀) := by rw [ih]
        _ = gpow y⁻¹ (n + 1) * u₀ := by rw [← mul_assoc, ← gpow_succ_left]
  have ht_gx : ∀ n : Nat, t * gpow x n = gpow y n * t := by
    intro n; induction n with
    | zero => rw [gpow_zero', gpow_zero', mul_one, one_mul]
    | succ n ih =>
      calc t * gpow x (n + 1)
          = (t * x) * gpow x n := by rw [gpow_succ_left, mul_assoc]
        _ = (y * t) * gpow x n := by rw [ht_x]
        _ = y * (t * gpow x n) := by simp only [mul_assoc]
        _ = y * (gpow y n * t) := by rw [ih]
        _ = gpow y (n + 1) * t := by rw [← mul_assoc, ← gpow_succ_left]
  have ht_gy : ∀ n : Nat, t * gpow y n = gpow (x⁻¹ * y⁻¹) n * t := by
    intro n; induction n with
    | zero => rw [gpow_zero', gpow_zero', mul_one, one_mul]
    | succ n ih =>
      calc t * gpow y (n + 1)
          = (t * y) * gpow y n := by rw [gpow_succ_left, mul_assoc]
        _ = ((x⁻¹ * y⁻¹) * t) * gpow y n := by rw [ht_y]
        _ = (x⁻¹ * y⁻¹) * (t * gpow y n) := by simp only [mul_assoc]
        _ = (x⁻¹ * y⁻¹) * (gpow (x⁻¹ * y⁻¹) n * t) := by rw [ih]
        _ = gpow (x⁻¹ * y⁻¹) (n + 1) * t := by rw [← mul_assoc, ← gpow_succ_left]
  let NF : G → Prop := fun z =>
    ∃ (i j : Nat) (ε : Bool) (δ : Nat),
      z = gpow x i * gpow y j * (if ε then u₀ else 1) * gpow t δ
  have hxy_gx_y : ∀ n : Nat, gpow x n * y = y * gpow x n := by
    intro n; induction n with
    | zero => rw [gpow_zero', one_mul, mul_one]
    | succ n ih => rw [gpow_succ_left, mul_assoc, ih, ← mul_assoc, hxy, mul_assoc]
  have hnf_one : NF 1 := ⟨0, 0, false, 0, by simp [gpow_zero']⟩
  have hnf_mul_x : ∀ {z : G}, NF z → NF (x * z) := by
    rintro z ⟨i, j, ε, δ, rfl⟩
    refine ⟨i + 1, j, ε, δ, ?_⟩
    simp only [gpow_succ_left, mul_assoc]
  have hnf_mul_y : ∀ {z : G}, NF z → NF (y * z) := by
    rintro z ⟨i, j, ε, δ, rfl⟩
    refine ⟨i, j + 1, ε, δ, ?_⟩
    calc y * (gpow x i * gpow y j * (if ε then u₀ else 1) * gpow t δ)
        = (y * gpow x i) * gpow y j * (if ε then u₀ else 1) * gpow t δ := by simp only [mul_assoc]
      _ = (gpow x i * y) * gpow y j * (if ε then u₀ else 1) * gpow t δ := by rw [← hxy_gx_y i]
      _ = gpow x i * (y * gpow y j) * (if ε then u₀ else 1) * gpow t δ := by simp only [mul_assoc]
      _ = gpow x i * gpow y (j + 1) * (if ε then u₀ else 1) * gpow t δ := by rw [gpow_succ_left]
  have hnf_mul_xinv : ∀ {z : G}, NF z → NF (x⁻¹ * z) := by
    intro z hz
    rw [exp6_inv_eq_pow5 x]
    have hpow : ∀ k : Nat, NF (gpow x k * z) := by
      intro k; induction k with
      | zero => simpa [gpow_zero', one_mul] using hz
      | succ k ih => rw [gpow_succ_left, mul_assoc]; exact hnf_mul_x ih
    exact hpow 5
  have hnf_mul_yinv : ∀ {z : G}, NF z → NF (y⁻¹ * z) := by
    intro z hz
    rw [exp6_inv_eq_pow5 y]
    have hpow : ∀ k : Nat, NF (gpow y k * z) := by
      intro k; induction k with
      | zero => simpa [gpow_zero', one_mul] using hz
      | succ k ih => rw [gpow_succ_left, mul_assoc]; exact hnf_mul_y ih
    exact hpow 5
  have hnf_mul_u0 : ∀ {z : G}, NF z → NF (u₀ * z) := by
    rintro z ⟨i, j, ε, δ, rfl⟩
    refine ⟨5 * i, 5 * j, !ε, δ, ?_⟩
    have hgu : u₀ * gpow x i * gpow y j = gpow x (5 * i) * gpow y (5 * j) * u₀ := by
      calc u₀ * gpow x i * gpow y j
          = (gpow x⁻¹ i * u₀) * gpow y j := by rw [hu0_gx i]
        _ = gpow x⁻¹ i * (u₀ * gpow y j) := by simp only [mul_assoc]
        _ = gpow x⁻¹ i * (gpow y⁻¹ j * u₀) := by rw [hu0_gy j]
        _ = gpow x (5 * i) * gpow y (5 * j) * u₀ := by
              rw [exp6_inv_eq_pow5 x, exp6_inv_eq_pow5 y, exp6_gpow_mul, exp6_gpow_mul]
              simp only [mul_assoc]
    have hu_eps : u₀ * (if ε then u₀ else 1) = (if !ε then u₀ else 1) := by
      cases ε <;> simp [h0, mul_one]
    calc u₀ * (gpow x i * gpow y j * (if ε then u₀ else 1) * gpow t δ)
        = (u₀ * gpow x i * gpow y j) * (if ε then u₀ else 1) * gpow t δ := by simp only [mul_assoc]
      _ = (gpow x (5 * i) * gpow y (5 * j) * u₀) * (if ε then u₀ else 1) * gpow t δ := by rw [hgu]
      _ = gpow x (5 * i) * gpow y (5 * j) * (u₀ * (if ε then u₀ else 1)) * gpow t δ := by simp only [mul_assoc]
      _ = gpow x (5 * i) * gpow y (5 * j) * (if !ε then u₀ else 1) * gpow t δ := by rw [hu_eps]
  have hnf_mul_t : ∀ {z : G}, NF z → NF (t * z) := by
    rintro z ⟨i, j, ε, δ, rfl⟩
    have ht_eps : NF (t * ((if ε then u₀ else 1) * gpow t δ)) := by
      cases ε
      · refine ⟨0, 0, false, δ + 1, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, gpow_zero', one_mul, gpow_succ_left]
      · refine ⟨5, 0, true, δ + 1, ?_⟩
        simp only [↓reduceIte, gpow_zero', mul_one, ← exp6_inv_eq_pow5 x, gpow_succ_left]
        calc t * (u₀ * gpow t δ)
            = (t * u₀) * gpow t δ := by simp only [mul_assoc]
          _ = (u₀ * x * t) * gpow t δ := by rw [ht_u0]
          _ = (x⁻¹ * u₀) * (t * gpow t δ) := by rw [hu0_x]; simp only [mul_assoc]
    have hpow_y : ∀ k : Nat, ∀ {w : G}, NF w → NF (gpow y k * w) := by
      intro k; induction k with
      | zero => intro w hw; simpa [gpow_zero', one_mul] using hw
      | succ k ih => intro w hw; rw [gpow_succ_left, mul_assoc]; exact hnf_mul_y (ih hw)
    have hpow_xyi : ∀ k : Nat, ∀ {w : G}, NF w → NF (gpow (x⁻¹ * y⁻¹) k * w) := by
      intro k; induction k with
      | zero => intro w hw; simpa [gpow_zero', one_mul] using hw
      | succ k ih =>
        intro w hw
        rw [gpow_succ_left, mul_assoc, mul_assoc]
        exact hnf_mul_xinv (hnf_mul_yinv (ih hw))
    have hrew : t * (gpow x i * gpow y j * (if ε then u₀ else 1) * gpow t δ) =
        gpow y i * (gpow (x⁻¹ * y⁻¹) j * (t * ((if ε then u₀ else 1) * gpow t δ))) := by
      calc t * (gpow x i * gpow y j * (if ε then u₀ else 1) * gpow t δ)
          = (t * gpow x i) * gpow y j * ((if ε then u₀ else 1) * gpow t δ) := by simp only [mul_assoc]
        _ = (gpow y i * t) * gpow y j * ((if ε then u₀ else 1) * gpow t δ) := by rw [ht_gx i]
        _ = gpow y i * (t * gpow y j) * ((if ε then u₀ else 1) * gpow t δ) := by simp only [mul_assoc]
        _ = gpow y i * (gpow (x⁻¹ * y⁻¹) j * t) * ((if ε then u₀ else 1) * gpow t δ) := by rw [ht_gy j]
        _ = gpow y i * (gpow (x⁻¹ * y⁻¹) j * (t * ((if ε then u₀ else 1) * gpow t δ))) := by simp only [mul_assoc]
    rw [hrew]
    exact hpow_y i (hpow_xyi j ht_eps)
  have hnf_mul_tinv : ∀ {z : G}, NF z → NF (t⁻¹ * z) := by
    intro z hz
    rw [hti, mul_assoc]
    exact hnf_mul_t (hnf_mul_t hz)
  have hnf_mem : ∀ {z : G}, NF z → z ∈ c2c3Cover u t := by
    rintro z ⟨i, j, ε, δ, rfl⟩
    rw [exp6_gpow_mod6 x i, exp6_gpow_mod6 y j]
    have ht_mod : gpow t δ = gpow t (δ % 3) := by
      have hdiv : δ = 3 * (δ / 3) + δ % 3 := (Nat.div_add_mod δ 3).symm
      conv_lhs => rw [hdiv, gpow_add, ← exp6_gpow_mul, ht, gpow_one_base, one_mul]
    rw [ht_mod]
    unfold c2c3Cover
    refine List.mem_flatMap.mpr ⟨i % 6, List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    refine List.mem_flatMap.mpr ⟨j % 6, List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    refine List.mem_flatMap.mpr ⟨ε, by cases ε <;> simp, ?_⟩
    refine List.mem_map.mpr ⟨δ % 3, List.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
  have hnf_gen : ∀ {z : G}, InGen [u, t] z → ∀ {w : G}, NF w → NF (z * w) := by
    intro z hz
    induction hz with
    | one => intro w hw; simpa [one_mul] using hw
    | gen hs =>
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hnf_mul_u0 hw
      · exact hnf_mul_t hw
    | inv hs =>
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · have hui : u⁻¹ = u := (inv_eq_of_mul_eq_one hu).symm
        rw [hui]
        exact hnf_mul_u0 hw
      · exact hnf_mul_tinv hw
    | mul _ _ ih1 ih2 =>
      intro w hw
      rw [mul_assoc]
      exact ih1 (ih2 hw)
  have hg_nf : NF g := by
    have := hnf_gen hg hnf_one
    rwa [mul_one] at this
  exact hnf_mem hg_nf

end C2StarC3

/-! ## 3. Fitting-Style Product `O2(G) * O3(G)` (Class ≤ 3) -/
section O2O3Product
variable {G : Type u} [Exp6Group G]

/-- The normal product `O2(G) * O3(G)` inside any `Exp6Group`. -/
def O2_O3_prod (G : Type u) [Exp6Group G] : NormalSubgrp G where
  carrier z := ∃ x y : G, (O2 G).carrier x ∧ (O3 G).carrier y ∧ z = x * y
  one_mem := ⟨1, 1, (O2 G).one_mem, (O3 G).one_mem, (one_mul 1).symm⟩
  mul_mem := by
    rintro u v ⟨x₁, y₁, hx₁, hy₁, rfl⟩ ⟨x₂, y₂, hx₂, hy₂, rfl⟩
    refine ⟨x₁ * x₂, y₁ * y₂, (O2 G).mul_mem hx₁ hx₂, (O3 G).mul_mem hy₁ hy₂, ?_⟩
    have hsw : y₁ * x₂ = x₂ * y₁ := (O2_O3_comm_eq_one hx₂ hy₁).symm
    calc (x₁ * y₁) * (x₂ * y₂)
        = x₁ * (y₁ * x₂) * y₂ := by simp only [mul_assoc]
      _ = x₁ * (x₂ * y₁) * y₂ := by rw [hsw]
      _ = (x₁ * x₂) * (y₁ * y₂) := by simp only [mul_assoc]
  inv_mem := by
    rintro u ⟨x, y, hx, hy, rfl⟩
    refine ⟨x⁻¹, y⁻¹, (O2 G).inv_mem hx, (O3 G).inv_mem hy, ?_⟩
    rw [mul_inv_rev]
    exact (O2_O3_comm_eq_one ((O2 G).inv_mem hx) ((O3 G).inv_mem hy)).symm
  conj_mem_normal := by
    rintro g u ⟨x, y, hx, hy, rfl⟩
    refine ⟨conj g x, conj g y, (O2 G).conj_mem_normal g hx, (O3 G).conj_mem_normal g hy, ?_⟩
    exact conj_mul g x y

theorem O2_O3_prod_normal :
    ∀ g z : G, (O2_O3_prod G).carrier z → (O2_O3_prod G).carrier (conj g z) :=
  (O2_O3_prod G).conj_mem_normal

/-- **`O2(G) * O3(G)` is nilpotent of class ≤ 3!**
    Every 4-fold commutator in `O2(G) * O3(G)` equals `1`. -/
theorem O2_O3_prod_class3 {a b c d : G}
    (ha : (O2_O3_prod G).carrier a) (hb : (O2_O3_prod G).carrier b)
    (hc : (O2_O3_prod G).carrier c) (hd : (O2_O3_prod G).carrier d) :
    comm (comm (comm a b) c) d = 1 := by
  have hcomm_split : ∀ {x₁ y₁ x₂ y₂ : G},
      (O2 G).carrier x₁ → (O3 G).carrier y₁ →
      (O2 G).carrier x₂ → (O3 G).carrier y₂ →
      comm (x₁ * y₁) (x₂ * y₂) = comm y₁ y₂ := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂
    have h12 : x₁ * x₂ = x₂ * x₁ := O2_abelian hx₁ hx₂
    have hsw : ∀ {p q : G}, (O2 G).carrier p → (O3 G).carrier q → p * q = q * p :=
      fun hp hq => O2_O3_comm_eq_one hp hq
    have hx1i := (O2 G).inv_mem hx₁
    have hx2i := (O2 G).inv_mem hx₂
    have hy1i := (O3 G).inv_mem hy₁
    have hy2i := (O3 G).inv_mem hy₂
    have s1 : y₁ * x₂ = x₂ * y₁ := (hsw hx₂ hy₁).symm
    have s2 : y₁⁻¹ * x₁⁻¹ = x₁⁻¹ * y₁⁻¹ := (hsw hx1i hy1i).symm
    have s3 : y₂⁻¹ * x₂⁻¹ = x₂⁻¹ * y₂⁻¹ := (hsw hx2i hy2i).symm
    have s4 : (y₁ * y₂) * x₁⁻¹ = x₁⁻¹ * (y₁ * y₂) := (hsw hx1i ((O3 G).mul_mem hy₁ hy₂)).symm
    have s5 : ((y₁ * y₂) * y₁⁻¹) * x₂⁻¹ = x₂⁻¹ * ((y₁ * y₂) * y₁⁻¹) :=
      (hsw hx2i ((O3 G).mul_mem ((O3 G).mul_mem hy₁ hy₂) hy1i)).symm
    have hxc : (x₁ * x₂) * (x₁⁻¹ * x₂⁻¹) = 1 := by
      rw [h12]
      calc (x₂ * x₁) * (x₁⁻¹ * x₂⁻¹)
          = x₂ * ((x₁ * x₁⁻¹) * x₂⁻¹) := by simp only [mul_assoc]
        _ = x₂ * x₂⁻¹ := by rw [mul_right_inv, one_mul]
        _ = 1 := mul_right_inv x₂
    change (x₁ * y₁) * (x₂ * y₂) * (x₁ * y₁)⁻¹ * (x₂ * y₂)⁻¹ = y₁ * y₂ * y₁⁻¹ * y₂⁻¹
    rw [mul_inv_rev, mul_inv_rev, s2, s3]
    calc (x₁ * y₁) * (x₂ * y₂) * (x₁⁻¹ * y₁⁻¹) * (x₂⁻¹ * y₂⁻¹)
        = (x₁ * x₂) * (y₁ * y₂) * (x₁⁻¹ * y₁⁻¹) * (x₂⁻¹ * y₂⁻¹) := by
            have : (x₁ * y₁) * (x₂ * y₂) = (x₁ * x₂) * (y₁ * y₂) := by
              calc (x₁ * y₁) * (x₂ * y₂)
                  = x₁ * (y₁ * x₂) * y₂ := by simp only [mul_assoc]
                _ = x₁ * (x₂ * y₁) * y₂ := by rw [s1]
                _ = (x₁ * x₂) * (y₁ * y₂) := by simp only [mul_assoc]
            rw [this]
      _ = (x₁ * x₂) * ((y₁ * y₂) * x₁⁻¹) * y₁⁻¹ * x₂⁻¹ * y₂⁻¹ := by simp only [mul_assoc]
      _ = (x₁ * x₂) * (x₁⁻¹ * (y₁ * y₂)) * y₁⁻¹ * x₂⁻¹ * y₂⁻¹ := by rw [s4]
      _ = ((x₁ * x₂) * x₁⁻¹) * (((y₁ * y₂) * y₁⁻¹) * x₂⁻¹) * y₂⁻¹ := by simp only [mul_assoc]
      _ = ((x₁ * x₂) * x₁⁻¹) * (x₂⁻¹ * ((y₁ * y₂) * y₁⁻¹)) * y₂⁻¹ := by rw [s5]
      _ = ((x₁ * x₂) * (x₁⁻¹ * x₂⁻¹)) * (y₁ * y₂ * y₁⁻¹ * y₂⁻¹) := by simp only [mul_assoc]
      _ = 1 * (y₁ * y₂ * y₁⁻¹ * y₂⁻¹) := by rw [hxc]
      _ = y₁ * y₂ * y₁⁻¹ * y₂⁻¹ := one_mul _
  rcases ha with ⟨xa, ya, hxa, hya, rfl⟩
  rcases hb with ⟨xb, yb, hxb, hyb, rfl⟩
  rcases hc with ⟨xc, yc, hxc, hyc, rfl⟩
  rcases hd with ⟨xd, yd, hxd, hyd, rfl⟩
  have hc1 : (O3 G).carrier (comm ya yb) := by
    change (O3 G).carrier (ya * yb * ya⁻¹ * yb⁻¹)
    exact (O3 G).mul_mem ((O3 G).mul_mem ((O3 G).mul_mem hya hyb) ((O3 G).inv_mem hya)) ((O3 G).inv_mem hyb)
  have hc2 : (O3 G).carrier (comm (comm ya yb) yc) := by
    change (O3 G).carrier (comm ya yb * yc * (comm ya yb)⁻¹ * yc⁻¹)
    exact (O3 G).mul_mem ((O3 G).mul_mem ((O3 G).mul_mem hc1 hyc) ((O3 G).inv_mem hc1)) ((O3 G).inv_mem hyc)
  have step1 : comm (xa * ya) (xb * yb) = comm ya yb := hcomm_split hxa hya hxb hyb
  have step2 : comm (comm ya yb) (xc * yc) = comm (comm ya yb) yc := by
    have := hcomm_split (O2 G).one_mem hc1 hxc hyc
    rwa [one_mul] at this
  have step3 : comm (comm (comm ya yb) yc) (xd * yd) = comm (comm (comm ya yb) yc) yd := by
    have := hcomm_split (O2 G).one_mem hc2 hxd hyd
    rwa [one_mul] at this
  rw [step1, step2, step3]
  exact O3_class3 hya hyb hyc hyd

end O2O3Product

/-! ## 4. Fitting-Product Finiteness & One-Generator Normal Extension -/
section CoreReductions
variable {G : Type u} [Exp6Group G]

attribute [local instance] quotMyGroup

/-- **Fitting-Style Finiteness via `O2(G) * O3(G)`**:
    If `G` is `m`-generated (`m ≥ 1`) and `G / (O2(G) * O3(G))` is finite (covered
    by `qList` of length `Q`), then `G` is unconditionally finite with explicit bound
    `≤ 2^r * 3^(r + C(r,2) + C(r,3)) * Q` where `r = 1 + (m - 1) * Q`! -/
theorem exp6_finite_of_quot_O2_O3_prod_finite
    (gens : List G) (hm : gens.length ≥ 1) (hgen : ∀ g : G, InGen gens g)
    (qList : List (QuotGroup (O2_O3_prod G)))
    (hq : ∀ q : QuotGroup (O2_O3_prod G), q ∈ qList) :
    ∃ L : List G,
      let r := 1 + (gens.length - 1) * qList.length
      L.length ≤ 2 ^ r * 3 ^ (r + choose2 r + choose3 r) * qList.length ∧
      ∀ g : G, g ∈ L := by
  classical
  let P := O2_O3_prod G
  let rt0 := rightTransversalOfQuotCover P qList (hq 1) hq
  have hqCov : ∀ g : G, ∃ q ∈ rt0.reps, P.carrier (g * q⁻¹) :=
    fun g => ⟨rt0.rep g, rt0.rep_mem g, rt0.rep_coset g⟩
  rcases schreier_rank_bound_unconditional gens hm hgen rt0.reps hqCov with
    ⟨S, hSlen, hSsub, hSgen⟩
  rw [rightTransversalOfQuotCover_length] at hSlen
  let s2 : List { x : G // (O2 G).carrier x } :=
    S.attach.map fun p =>
      let h := hSsub p.val p.property
      ⟨Classical.choose h, (Classical.choose_spec (Classical.choose_spec h)).1⟩
  let s3 : List { y : G // (O3 G).carrier y } :=
    S.attach.map fun p =>
      let h := hSsub p.val p.property
      ⟨Classical.choose (Classical.choose_spec h),
       (Classical.choose_spec (Classical.choose_spec h)).2.1⟩
  have hs2_len : s2.length = S.length := by simp [s2, List.length_map, List.length_attach]
  have hs3_len : s3.length = S.length := by simp [s3, List.length_map, List.length_attach]
  letI : Exp2Group { x : G // (O2 G).carrier x } := subgrpExp2Group (O2 G).toSubgrp O2_exp2
  letI : Exp3Group { y : G // (O3 G).carrier y } := subgrpExp3Group (O3 G).toSubgrp O3_exp3
  let L2 : List G := ((allMasks s2.length).map (evalMask s2)).map Subtype.val
  let L3 : List G := (b3Cover s3).map Subtype.val
  let LP : List G := L2.flatMap fun x => L3.map fun y => x * y
  have hLP_len : LP.length = L2.length * L3.length := by
    have hflat : ∀ (xs : List G),
        (xs.flatMap fun x => L3.map fun y => x * y).length = xs.length * L3.length := by
      intro xs; induction xs with
      | nil => simp
      | cons a as ih =>
        simp [List.flatMap_cons, List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]
    exact hflat L2
  have hLP_mem : ∀ z : G, P.carrier z → z ∈ LP := by
    intro z hzP
    have hinS : InGen S z := hSgen z hzP (hgen z)
    have hsplit : ∀ {w : G}, InGen S w →
        ∃ (x : { a : G // (O2 G).carrier a }) (y : { b : G // (O3 G).carrier b }),
          InGen s2 x ∧ InGen s3 y ∧ w = x.val * y.val := by
      intro w hw
      induction hw with
      | one =>
        exact ⟨1, 1, InGen.one, InGen.one, (one_mul 1).symm⟩
      | gen hmem =>
        rename_i g
        have h := hSsub g hmem
        refine ⟨⟨Classical.choose h, (Classical.choose_spec (Classical.choose_spec h)).1⟩,
                ⟨Classical.choose (Classical.choose_spec h),
                 (Classical.choose_spec (Classical.choose_spec h)).2.1⟩,
                InGen.gen ?_, InGen.gen ?_,
                (Classical.choose_spec (Classical.choose_spec h)).2.2⟩
        · exact List.mem_map.mpr ⟨⟨g, hmem⟩, List.mem_attach S ⟨g, hmem⟩, rfl⟩
        · exact List.mem_map.mpr ⟨⟨g, hmem⟩, List.mem_attach S ⟨g, hmem⟩, rfl⟩
      | inv hmem =>
        rename_i g
        have h := hSsub g hmem
        let x0 : { a : G // (O2 G).carrier a } :=
          ⟨Classical.choose h, (Classical.choose_spec (Classical.choose_spec h)).1⟩
        let y0 : { b : G // (O3 G).carrier b } :=
          ⟨Classical.choose (Classical.choose_spec h),
           (Classical.choose_spec (Classical.choose_spec h)).2.1⟩
        have hg_eq : g = x0.val * y0.val := (Classical.choose_spec (Classical.choose_spec h)).2.2
        refine ⟨x0⁻¹, y0⁻¹, InGen.inv ?_, InGen.inv ?_, ?_⟩
        · exact List.mem_map.mpr ⟨⟨g, hmem⟩, List.mem_attach S ⟨g, hmem⟩, rfl⟩
        · exact List.mem_map.mpr ⟨⟨g, hmem⟩, List.mem_attach S ⟨g, hmem⟩, rfl⟩
        · rw [hg_eq, mul_inv_rev]
          exact (O2_O3_comm_eq_one ((O2 G).inv_mem x0.property) ((O3 G).inv_mem y0.property)).symm
      | mul _ _ ih1 ih2 =>
        rcases ih1 with ⟨x1, y1, hx1, hy1, rfl⟩
        rcases ih2 with ⟨x2, y2, hx2, hy2, rfl⟩
        refine ⟨x1 * x2, y1 * y2, InGen.mul hx1 hx2, InGen.mul hy1 hy2, ?_⟩
        have hsw : y1.val * x2.val = x2.val * y1.val :=
          (O2_O3_comm_eq_one x2.property y1.property).symm
        change (x1.val * y1.val) * (x2.val * y2.val) = (x1.val * x2.val) * (y1.val * y2.val)
        calc (x1.val * y1.val) * (x2.val * y2.val)
            = x1.val * (y1.val * x2.val) * y2.val := by simp only [mul_assoc]
          _ = x1.val * (x2.val * y1.val) * y2.val := by rw [hsw]
          _ = (x1.val * x2.val) * (y1.val * y2.val) := by simp only [mul_assoc]
    rcases hsplit hinS with ⟨x, y, hx2, hy3, rfl⟩
    rcases InGen_exists_evalGenList s2 hx2 with ⟨w2, hw2⟩
    rcases InGen_exists_evalGenWord s3 hy3 with ⟨w3, hw3⟩
    have hx_mem : x.val ∈ L2 := by
      have : x ∈ (allMasks s2.length).map (evalMask s2) := by
        rw [← hw2]; exact exp2_B_m_2_finite_bound s2 w2
      exact List.mem_map.mpr ⟨x, this, rfl⟩
    have hy_mem : y.val ∈ L3 := by
      have : y ∈ b3Cover s3 := by
        rw [← hw3]; exact B_m_3_finite_bound s3 w3
      exact List.mem_map.mpr ⟨y, this, rfl⟩
    exact List.mem_flatMap.mpr ⟨x.val, hx_mem, List.mem_map.mpr ⟨y.val, hy_mem, rfl⟩⟩
  rcases ext_finite_card_bound (N := P.toSubgrp) hLP_mem hqCov with ⟨L, hLlen, hLmem⟩
  refine ⟨L, ?_, hLmem⟩
  rw [hLlen, rightTransversalOfQuotCover_length, hLP_len]
  have hL2_len : L2.length = 2 ^ S.length := by simp [L2, List.length_map, allMasks_length, hs2_len]
  have hL3_len : L3.length = 3 ^ (S.length + choose2 S.length + choose3 S.length) := by
    simp [L3, List.length_map, b3Cover_length, hs3_len]
  rw [hL2_len, hL3_len]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul
  · exact pow_le_pow_of_le 2 (by omega) hSlen
  · apply pow_le_pow_of_le 3 (by omega)
    have h2 := choose2_mono hSlen
    have h3 := choose3_mono hSlen
    omega

/-- **One-Generator Normal Extension in `Exp6Group`**:
    If `N ◁ G` is covered by a finite list `L_N` and `G` is generated by `a` together
    with elements of `N`, then `G` is covered by a list of length `L_N.length * 6`! -/
theorem exp6_finite_of_normal_plus_one_gen
    (N : NormalSubgrp G) (L_N : List G) (hLN : ∀ n : G, N.carrier n → n ∈ L_N)
    (a : G) (gens : List G) (hgen : ∀ g : G, InGen gens g)
    (hsub : ∀ s ∈ gens, s = a ∨ N.carrier s) :
    ∃ L : List G, L.length = L_N.length * 6 ∧ ∀ g : G, g ∈ L := by
  let T : List G := [1, a, gpow a 2, gpow a 3, gpow a 4, gpow a 5]
  have hT_mem : ∀ k : Nat, gpow a k ∈ T := by
    intro k
    rcases gpow_mod6_lt a k with ⟨r, hr, hkr⟩
    rw [hkr]
    have h0 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [T, gpow_zero', gpow_one']
  have hcov : ∀ g : G, ∃ t ∈ T, N.carrier (g * t⁻¹) := by
    intro g
    have haux : ∀ {w : G}, InGen gens w → ∃ k : Nat, N.carrier (w * (gpow a k)⁻¹) := by
      intro w hw
      induction hw with
      | one =>
        refine ⟨0, ?_⟩
        rw [gpow_zero', inv_one, mul_one]
        exact N.one_mem
      | gen hs =>
        rename_i s
        rcases hsub s hs with rfl | hn
        · refine ⟨1, ?_⟩
          rw [gpow_one', mul_right_inv]
          exact N.one_mem
        · refine ⟨0, ?_⟩
          rw [gpow_zero', inv_one, mul_one]
          exact hn
      | inv hs =>
        rename_i s
        rcases hsub s hs with rfl | hn
        · refine ⟨5, ?_⟩
          have hinv : (gpow s 5)⁻¹ = s := by
            rw [← exp6_inv_eq_pow5 s, inv_inv]
          rw [hinv, mul_left_inv]
          exact N.one_mem
        · refine ⟨0, ?_⟩
          rw [gpow_zero', inv_one, mul_one]
          exact N.inv_mem hn
      | mul _ _ ih1 ih2 =>
        rename_i x y
        rcases ih1 with ⟨k1, h1⟩
        rcases ih2 with ⟨k2, h2⟩
        refine ⟨k1 + k2, ?_⟩
        have hconj : N.carrier (conj (gpow a k1) (y * (gpow a k2)⁻¹)) :=
          N.conj_mem_normal (gpow a k1) h2
        have hprod : N.carrier ((x * (gpow a k1)⁻¹) * conj (gpow a k1) (y * (gpow a k2)⁻¹)) :=
          N.mul_mem h1 hconj
        have heq : (x * (gpow a k1)⁻¹) * conj (gpow a k1) (y * (gpow a k2)⁻¹) =
            (x * y) * (gpow a (k1 + k2))⁻¹ := by
          unfold conj
          rw [gpow_add, mul_inv_rev]
          simp only [mul_assoc]
          rw [← mul_assoc (gpow a k1)⁻¹ (gpow a k1), mul_left_inv, one_mul]
        rw [heq] at hprod
        exact hprod
    rcases haux (hgen g) with ⟨k, hk⟩
    exact ⟨gpow a k, hT_mem k, hk⟩
  rcases ext_finite_card_bound (N := N.toSubgrp) hLN hcov with ⟨L, hLlen, hLmem⟩
  exact ⟨L, hLlen, hLmem⟩

end CoreReductions
end BurnsideExp6

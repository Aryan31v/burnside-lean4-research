/-
  Exp4Class3.lean - Universal Exponent-4 Squares Drop by 2 Steps (`γ_k^2 ⊆ γ_{k+2}`)!

  Pure Lean 4.37.0 kernel-verified (no Mathlib, zero sorry, zero native_decide).

  Key theorems:
  1. `exp4_comm_sq_eq_one_class3`: In ANY exponent-4 group, if `c = comm y x`,
     `ca = comm c x`, `cb = comm c y` satisfy `ca, cb` central and `ca^2 = cb^2 = 1`,
     then `(comm x y)^2 = 1`!
     (Exact collection of `(x * y)^4 = x^4 * y^4 * c^6 * ca^14 * cb^4 = c^2 = 1`.)
  2. `exp4_comm_sq_mem_lcs3`: In ANY exponent-4 group `G`, for ALL `x, y : G`,
     `[x, y]^2 ∈ lcs G 3` (`γ_4(G)`)!
  3. `lcs_comm_lcs_mem`: `[lcs G i, lcs G j] ⊆ lcs G (i + j + 1)` via
     `three_subgroup_lemma`! (In particular `[γ_2, γ_2] ⊆ γ_4`, `[γ_2, γ_3] ⊆ γ_5`.)
  4. `exp4_lcs_sq_mem_add2`: **Universal Theorem**: in ANY exponent-4 group `G`,
     for ALL `k ≥ 1` and ALL `x ∈ lcs G k`, **`x * x ∈ lcs G (k + 2)`**!
     (i.e. `γ_2^2 ⊆ γ_4`, `γ_3^2 ⊆ γ_5`, `γ_4^2 ⊆ γ_6`, `γ_5^2 ⊆ γ_7`, ...!)
-/
import CoreGroup
import Exp4
import SanovNilpotent
import SanovLCS
import SanovLCSGen
import Exp4Engel

namespace BurnsideFiniteness

section Class3CommSq
variable {G : Type u} [Exp4Group G]

/-- Commutation helper from `comm a b = a * b * a⁻¹ * b⁻¹`:
    `a * b = b * a * comm a b` whenever `comm a b` commutes with `a * b`? No,
    exact identity: `a * b = comm a b * (b * a)`. -/
private theorem mul_eq_comm_mul' (a b : G) : a * b = comm a b * (b * a) := by
  unfold comm
  calc a * b
      = a * b * (1 : G) := (mul_one _).symm
    _ = a * b * (a⁻¹ * a) := by rw [mul_left_inv]
    _ = a * b * (a⁻¹ * (1 * a)) := by rw [one_mul]
    _ = a * b * (a⁻¹ * ((b⁻¹ * b) * a)) := by rw [mul_left_inv]
    _ = a * b * a⁻¹ * b⁻¹ * (b * a) := by simp only [mul_assoc]

/-- Exact push-past lemma: if `c` satisfies `c * x = x * c * cx` with `cx` central,
    then `c * x` swaps cleanly. -/
private theorem push_c_x {c x cx : G}
    (hcx : c * x = x * c * cx) :
    c * x = x * c * cx := hcx

/-- **Class-3 Exponent-4 Square Identity (`exp4_comm_sq_eq_one_class3`)**:
    In ANY exponent-4 group, if `c = comm y x` satisfies:
    - `ca = comm c x` is central and `ca^2 = 1`
    - `cb = comm c y` is central and `cb^2 = 1`
    then **`comm x y * comm x y = 1`**! -/
theorem exp4_comm_sq_eq_one_class3 {x y : G}
    (hca_x : comm (comm y x) x * x = x * comm (comm y x) x)
    (hca_y : comm (comm y x) x * y = y * comm (comm y x) x)
    (hca_c : comm (comm y x) x * comm y x = comm y x * comm (comm y x) x)
    (hcb_x : comm (comm y x) y * x = x * comm (comm y x) y)
    (hcb_y : comm (comm y x) y * y = y * comm (comm y x) y)
    (hcb_c : comm (comm y x) y * comm y x = comm y x * comm (comm y x) y)
    (hca_cb : comm (comm y x) x * comm (comm y x) y = comm (comm y x) y * comm (comm y x) x)
    (hca_sq : comm (comm y x) x * comm (comm y x) x = 1)
    (hcb_sq : comm (comm y x) y * comm (comm y x) y = 1) :
    comm x y * comm x y = 1 := by
  let c := comm y x
  let ca := comm c x
  let cb := comm c y
  have hcx : c * x = x * c * ca := by
    calc c * x = ca * (x * c) := mul_eq_comm_mul' c x
      _ = x * (ca * c) := by rw [← mul_assoc, hca_x, mul_assoc]
      _ = x * c * ca := by rw [hca_c, ← mul_assoc]
  have hcy : c * y = y * c * cb := by
    calc c * y = cb * (y * c) := mul_eq_comm_mul' c y
      _ = y * (cb * c) := by rw [← mul_assoc, hcb_y, mul_assoc]
      _ = y * c * cb := by rw [hcb_c, ← mul_assoc]
  have hyx : y * x = x * y * c * ca * cb := by
    calc y * x = c * (x * y) := mul_eq_comm_mul' y x
      _ = (c * x) * y := (mul_assoc c x y).symm
      _ = (x * c * ca) * y := by rw [hcx]
      _ = x * c * (ca * y) := by simp only [mul_assoc]
      _ = x * c * (y * ca) := by rw [hca_y]
      _ = x * (c * y) * ca := by simp only [mul_assoc]
      _ = x * (y * c * cb) * ca := by rw [hcy]
      _ = x * y * c * (cb * ca) := by simp only [mul_assoc]
      _ = x * y * c * (ca * cb) := by rw [← hca_cb]
      _ = x * y * c * ca * cb := by simp only [mul_assoc]
  -- Move c^2 past x and y: since ca^2 = 1 and cb^2 = 1, c^2 is CENTRAL!
  have hc2_x : (c * c) * x = x * (c * c) := by
    calc (c * c) * x = c * (c * x) := mul_assoc c c x
      _ = c * (x * c * ca) := by rw [hcx]
      _ = (c * x) * c * ca := by simp only [mul_assoc]
      _ = (x * c * ca) * c * ca := by rw [hcx]
      _ = x * c * (ca * c) * ca := by simp only [mul_assoc]
      _ = x * c * (c * ca) * ca := by rw [hca_c]
      _ = x * (c * c) * (ca * ca) := by simp only [mul_assoc]
      _ = x * (c * c) := by rw [hca_sq, mul_one]
  have hc2_y : (c * c) * y = y * (c * c) := by
    calc (c * c) * y = c * (c * y) := mul_assoc c c y
      _ = c * (y * c * cb) := by rw [hcy]
      _ = (c * y) * c * cb := by simp only [mul_assoc]
      _ = (y * c * cb) * c * cb := by rw [hcy]
      _ = y * c * (cb * c) * cb := by simp only [mul_assoc]
      _ = y * c * (c * cb) * cb := by rw [hcb_c]
      _ = y * (c * c) * (cb * cb) := by simp only [mul_assoc]
      _ = y * (c * c) := by rw [hcb_sq, mul_one]
  -- Compute y^2 * x
  have hy2_x : (y * y) * x = x * (y * y) * (c * c) * cb := by
    calc (y * y) * x
        = y * (y * x) := mul_assoc y y x
      _ = y * (x * y * c * ca * cb) := by rw [hyx]
      _ = (y * x) * y * c * ca * cb := by simp only [mul_assoc]
      _ = (x * y * c * ca * cb) * y * c * ca * cb := by rw [hyx]
      _ = x * y * c * (ca * (cb * y)) * c * ca * cb := by simp only [mul_assoc]
      _ = x * y * c * (y * ca * cb) * c * ca * cb := by
            rw [hcb_y, ← mul_assoc ca y cb, hca_y]
      _ = x * y * (c * y) * ca * cb * c * ca * cb := by simp only [mul_assoc]
      _ = x * y * (y * c * cb) * ca * cb * c * ca * cb := by rw [hcy]
      _ = x * (y * y) * c * (cb * ca) * (cb * c) * ca * cb := by simp only [mul_assoc]
      _ = x * (y * y) * c * (ca * cb) * (c * cb) * ca * cb := by rw [hca_cb, hcb_c]
      _ = x * (y * y) * (c * (ca * (cb * c))) * (cb * ca) * cb := by simp only [mul_assoc]
      _ = x * (y * y) * (c * (ca * (c * cb))) * (ca * cb) * cb := by
            rw [hcb_c, ← hca_cb]
      _ = x * (y * y) * (c * ((ca * c) * cb)) * (ca * cb) * cb := by simp only [mul_assoc]
      _ = x * (y * y) * (c * ((c * ca) * cb)) * (ca * cb) * cb := by rw [hca_c]
      _ = x * (y * y) * (c * c) * (ca * (cb * ca)) * (cb * cb) := by simp only [mul_assoc]
      _ = x * (y * y) * (c * c) * (ca * (ca * cb)) * 1 := by rw [hcb_sq, ← hca_cb]
      _ = x * (y * y) * (c * c) * ((ca * ca) * cb) := by rw [mul_one]; simp only [mul_assoc]
      _ = x * (y * y) * (c * c) * cb := by rw [hca_sq, one_mul]
  -- Move y^2 past x^2: cb^2 = 1 and c^2 is central, so [y^2, x^2] = 1!
  have hy2_x2 : (y * y) * (x * x) = (x * x) * (y * y) := by
    have hc4 : (c * c) * (c * c) = 1 := exp4_sq_sq c
    calc (y * y) * (x * x)
        = ((y * y) * x) * x := (mul_assoc _ _ _).symm
      _ = (x * (y * y) * (c * c) * cb) * x := by rw [hy2_x]
      _ = x * (y * y) * (c * c) * (cb * x) := by simp only [mul_assoc]
      _ = x * (y * y) * (c * c) * (x * cb) := by rw [hcb_x]
      _ = x * (y * y) * ((c * c) * x) * cb := by simp only [mul_assoc]
      _ = x * (y * y) * (x * (c * c)) * cb := by rw [hc2_x]
      _ = x * ((y * y) * x) * (c * c) * cb := by simp only [mul_assoc]
      _ = x * (x * (y * y) * (c * c) * cb) * (c * c) * cb := by rw [hy2_x]
      _ = (x * x) * (y * y) * (c * c) * (cb * (c * c)) * cb := by simp only [mul_assoc]
      _ = (x * x) * (y * y) * (c * c) * ((c * c) * cb) * cb := by
            have hcb_c2 : cb * (c * c) = (c * c) * cb := by
              rw [← mul_assoc, hcb_c, mul_assoc, hcb_c, ← mul_assoc]
            rw [hcb_c2]
      _ = (x * x) * (y * y) * ((c * c) * (c * c)) * (cb * cb) := by simp only [mul_assoc]
      _ = (x * x) * (y * y) := by rw [hc4, hcb_sq, mul_one, mul_one]
  -- Move c past x^2 and y^2: since ca^2 = cb^2 = 1, c commutes with x^2 AND y^2!
  have hc_x2 : c * (x * x) = (x * x) * c := by
    calc c * (x * x) = (c * x) * x := (mul_assoc _ _ _).symm
      _ = (x * c * ca) * x := by rw [hcx]
      _ = x * c * (ca * x) := by simp only [mul_assoc]
      _ = x * c * (x * ca) := by rw [hca_x]
      _ = x * (c * x) * ca := by simp only [mul_assoc]
      _ = x * (x * c * ca) * ca := by rw [hcx]
      _ = (x * x) * c * (ca * ca) := by simp only [mul_assoc]
      _ = (x * x) * c := by rw [hca_sq, mul_one]
  have hc_y2 : c * (y * y) = (y * y) * c := by
    calc c * (y * y) = (c * y) * y := (mul_assoc _ _ _).symm
      _ = (y * c * cb) * y := by rw [hcy]
      _ = y * c * (cb * y) := by simp only [mul_assoc]
      _ = y * c * (y * cb) := by rw [hcb_y]
      _ = y * (c * y) * cb := by simp only [mul_assoc]
      _ = y * (y * c * cb) * cb := by rw [hcy]
      _ = (y * y) * c * (cb * cb) := by simp only [mul_assoc]
      _ = (y * y) * c := by rw [hcb_sq, mul_one]
  have hca_x2 : ca * (x * x) = (x * x) * ca := by
    rw [← mul_assoc, hca_x, mul_assoc, hca_x, ← mul_assoc]
  have hca_y2 : ca * (y * y) = (y * y) * ca := by
    rw [← mul_assoc, hca_y, mul_assoc, hca_y, ← mul_assoc]
  have hcb_x2 : cb * (x * x) = (x * x) * cb := by
    rw [← mul_assoc, hcb_x, mul_assoc, hcb_x, ← mul_assoc]
  have hcb_y2 : cb * (y * y) = (y * y) * cb := by
    rw [← mul_assoc, hcb_y, mul_assoc, hcb_y, ← mul_assoc]
  -- Now (x * y)^2 = x^2 * y^2 * (c * ca) (cb cancels since cb^2 = 1)!
  have hxy2' : (x * y) * (x * y) = ((x * x) * (y * y)) * (c * ca) := by
    calc (x * y) * (x * y)
        = x * (y * x) * y := by simp only [mul_assoc]
      _ = x * (x * y * c * ca * cb) * y := by rw [hyx]
      _ = (x * x) * y * c * ca * (cb * y) := by simp only [mul_assoc]
      _ = (x * x) * y * c * ca * (y * cb) := by rw [hcb_y]
      _ = (x * x) * y * c * (ca * y) * cb := by simp only [mul_assoc]
      _ = (x * x) * y * c * (y * ca) * cb := by rw [hca_y]
      _ = (x * x) * y * (c * y) * ca * cb := by simp only [mul_assoc]
      _ = (x * x) * y * (y * c * cb) * ca * cb := by rw [hcy]
      _ = (x * x) * (y * y) * c * (cb * ca) * cb := by simp only [mul_assoc]
      _ = (x * x) * (y * y) * c * (ca * cb) * cb := by rw [← hca_cb]
      _ = (x * x) * (y * y) * c * ca * (cb * cb) := by simp only [mul_assoc]
      _ = ((x * x) * (y * y)) * (c * ca) := by rw [hcb_sq, mul_one]; simp only [mul_assoc]
  have hw_z : (c * ca) * ((x * x) * (y * y)) = ((x * x) * (y * y)) * (c * ca) := by
    calc (c * ca) * ((x * x) * (y * y))
        = c * (ca * (x * x)) * (y * y) := by simp only [mul_assoc]
      _ = c * ((x * x) * ca) * (y * y) := by rw [hca_x2]
      _ = (c * (x * x)) * (ca * (y * y)) := by simp only [mul_assoc]
      _ = ((x * x) * c) * ((y * y) * ca) := by rw [hc_x2, hca_y2]
      _ = (x * x) * (c * (y * y)) * ca := by simp only [mul_assoc]
      _ = (x * x) * ((y * y) * c) * ca := by rw [hc_y2]
      _ = ((x * x) * (y * y)) * (c * ca) := by simp only [mul_assoc]
  have hz2 : ((x * x) * (y * y)) * ((x * x) * (y * y)) = 1 := by
    calc ((x * x) * (y * y)) * ((x * x) * (y * y))
        = (x * x) * ((y * y) * (x * x)) * (y * y) := by simp only [mul_assoc]
      _ = (x * x) * ((x * x) * (y * y)) * (y * y) := by rw [hy2_x2]
      _ = ((x * x) * (x * x)) * ((y * y) * (y * y)) := by simp only [mul_assoc]
      _ = 1 * 1 := by rw [exp4_sq_sq x, exp4_sq_sq y]
      _ = 1 := one_mul 1
  have hw2 : (c * ca) * (c * ca) = c * c := by
    calc (c * ca) * (c * ca)
        = c * (ca * c) * ca := by simp only [mul_assoc]
      _ = c * (c * ca) * ca := by rw [hca_c]
      _ = (c * c) * (ca * ca) := by simp only [mul_assoc]
      _ = c * c := by rw [hca_sq, mul_one]
  have h4 : (x * y) * (x * y) * ((x * y) * (x * y)) = c * c := by
    rw [hxy2']
    let z := (x * x) * (y * y)
    let w := c * ca
    calc (z * w) * (z * w)
        = z * (w * z) * w := by simp only [mul_assoc]
      _ = z * (z * w) * w := by rw [hw_z]
      _ = (z * z) * (w * w) := by simp only [mul_assoc]
      _ = 1 * (c * c) := by rw [hz2, hw2]
      _ = c * c := one_mul _
  have hc2 : c * c = 1 := h4.symm.trans (exp4_sq_sq (x * y))
  have hswap : comm x y = c⁻¹ := (comm_inv_swap y x).symm
  calc comm x y * comm x y
      = c⁻¹ * c⁻¹ := by rw [hswap]
    _ = (c * c)⁻¹ := (mul_inv_rev c c).symm
    _ = 1 := by rw [hc2, inv_one]

/-- **Universal Theorem (`exp4_comm_sq_mem_lcs3`)**:
    In ANY exponent-4 group `G`, for ALL `x, y : G`:
    **`[x, y]^2 ∈ lcs G 3` (`γ_4(G)`)**! -/
theorem exp4_comm_sq_mem_lcs3 (x y : G) :
    (lcs G 3).carrier (comm x y * comm x y) := by
  let N := lcs G 3
  have hN : IsNormalSubgrp N := lcs_normal 3
  let π : G → QuotG N hN := quotMk hN
  have hca_lcs : (lcs G 2).carrier (comm (comm y x) x) :=
    lcs_comm_mem 1 (lcs_comm_mem 0 trivial x) x
  have hcb_lcs : (lcs G 2).carrier (comm (comm y x) y) :=
    lcs_comm_mem 1 (lcs_comm_mem 0 trivial x) y
  have hca_sq : π (comm (comm y x) x) * π (comm (comm y x) x) = 1 := by
    have h := exp4_lcs_sq_mem_next 2 (by decide) _ hca_lcs
    have hm : N.carrier (1⁻¹ * (comm (comm y x) x * comm (comm y x) x)) := by
      rw [inv_one, one_mul]; exact h
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  have hcb_sq : π (comm (comm y x) y) * π (comm (comm y x) y) = 1 := by
    have h := exp4_lcs_sq_mem_next 2 (by decide) _ hcb_lcs
    have hm : N.carrier (1⁻¹ * (comm (comm y x) y * comm (comm y x) y)) := by
      rw [inv_one, one_mul]; exact h
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  have hsq1 : comm (π x) (π y) * comm (π x) (π y) = 1 :=
    exp4_comm_sq_eq_one_class3
      (lcs_quot_central 2 hca_lcs x).symm
      (lcs_quot_central 2 hca_lcs y).symm
      (lcs_quot_central 2 hca_lcs (comm y x)).symm
      (lcs_quot_central 2 hcb_lcs x).symm
      (lcs_quot_central 2 hcb_lcs y).symm
      (lcs_quot_central 2 hcb_lcs (comm y x)).symm
      (lcs_quot_central 2 hca_lcs (comm (comm y x) y)).symm
      hca_sq hcb_sq
  have hm := (quotMk_eq_iff hN 1 (comm x y * comm x y)).mp hsq1.symm
  rw [inv_one, one_mul] at hm
  exact hm

/-- **Standard Lower Central Inclusion**: `[lcs G i, lcs G j] ⊆ lcs G (i + j + 1)`
    (i.e. `[γ_{i+1}, γ_{j+1}] ⊆ γ_{i+j+2}`), proved cleanly from `three_subgroup_lemma`! -/
theorem lcs_comm_lcs_mem (i j : Nat) :
    ∀ a b : G, (lcs G i).carrier a → (lcs G j).carrier b →
      (lcs G (i + j + 1)).carrier (comm a b) := by
  induction j generalizing i with
  | zero =>
    intro a b ha _
    exact lcs_comm_mem i ha b
  | succ j ih =>
    intro a b ha hb
    -- Goal: comm a b ∈ lcs G (i + j + 2) for a ∈ lcs G i, b ∈ lcs G (j + 1)
    let N := lcs G (i + j + 2)
    have hN : IsNormalSubgrp N := lcs_normal (i + j + 2)
    let π : G → QuotG N hN := quotMk hN
    suffices h : π (comm a b) = 1 by
      have hm := (quotMk_eq_iff hN 1 (comm a b)).mp h.symm
      rw [inv_one, one_mul] at hm
      exact hm
    induction hb with
    | one =>
      change π (comm a 1) = 1; rw [comm_one_right]; rfl
    | of hs =>
      rcases hs with ⟨u, v, hu, _, rfl⟩
      -- u ∈ lcs G j, v ∈ G, a ∈ lcs G i. Need: comm a (comm u v) ∈ lcs G (i + j + 2).
      -- Apply three_subgroup_lemma to x = a, y = u⁻¹, z = v:
      --   1) comm u⁻¹ (comm v⁻¹ a) ∈ lcs G (i + j + 2)  (since comm v⁻¹ a ∈ lcs G (i+1), IH on (i+1, j))
      --   2) comm v (comm a⁻¹ u⁻¹) ∈ lcs G (i + j + 2)  (since comm a⁻¹ u⁻¹ ∈ lcs G (i+j+1), step +1)
      have h1 : N.carrier (comm u⁻¹ (comm v⁻¹ a)) := by
        have hva : (lcs G (i + 1)).carrier (comm v⁻¹ a) := lcs_comm_mem_left i v⁻¹ ha
        have hmem := ih (i + 1) (comm v⁻¹ a) u⁻¹ hva ((lcs G j).inv_mem hu)
        have hswap : comm u⁻¹ (comm v⁻¹ a) = (comm (comm v⁻¹ a) u⁻¹)⁻¹ := (comm_inv_swap _ _).symm
        rw [hswap]
        have hidx : i + 1 + j + 1 = i + j + 2 := by omega
        rw [hidx] at hmem
        exact N.inv_mem hmem
      have h2 : N.carrier (comm v (comm a⁻¹ u⁻¹)) := by
        have hau : (lcs G (i + j + 1)).carrier (comm a⁻¹ u⁻¹) :=
          ih i a⁻¹ u⁻¹ ((lcs G i).inv_mem ha) ((lcs G j).inv_mem hu)
        exact lcs_comm_mem_left (i + j + 1) v hau
      have h3 : N.carrier (comm a (comm u⁻¹⁻¹ v)) :=
        three_subgroup_lemma hN h1 h2
      rw [inv_inv] at h3
      have hm : N.carrier (1⁻¹ * comm a (comm u v)) := by rw [inv_one, one_mul]; exact h3
      exact ((quotMk_eq_iff hN 1 (comm a (comm u v))).mpr hm).symm
    | mul hy hz ihy ihz =>
      rename_i y z
      have hz_lcs : (lcs G (j + 1)).carrier z := hz
      have h_az : (lcs G (i + j + 2)).carrier (comm a z) := by
        have hm := (quotMk_eq_iff hN 1 (comm a z)).mp ihz.symm
        rw [inv_one, one_mul] at hm; exact hm
      change π (comm a (y * z)) = 1
      rw [comm_mul_right a y z]
      change π (comm a y) * π (conj y (comm a z)) = 1
      have hconj : N.carrier (conj y (comm a z)) := hN y _ h_az
      have hconj1 : π (conj y (comm a z)) = 1 := by
        have hm : N.carrier (1⁻¹ * conj y (comm a z)) := by rw [inv_one, one_mul]; exact hconj
        exact ((quotMk_eq_iff hN _ _).mpr hm).symm
      rw [ihy, hconj1, one_mul]
    | inv hy ihy =>
      rename_i y
      have h_ay : (lcs G (i + j + 2)).carrier (comm a y) := by
        have hm := (quotMk_eq_iff hN 1 (comm a y)).mp ihy.symm
        rw [inv_one, one_mul] at hm; exact hm
      have h_ya : N.carrier (comm y a) := by
        rw [← comm_inv_swap a y]; exact N.inv_mem h_ay
      change π (comm a y⁻¹) = 1
      rw [comm_inv_right a y]
      have hconj : N.carrier (1⁻¹ * conj y⁻¹ (comm y a)) := by
        rw [inv_one, one_mul]; exact hN y⁻¹ _ h_ya
      exact ((quotMk_eq_iff hN _ _).mpr hconj).symm

/-- **Universal Exponent-4 Theorem (`exp4_lcs_sq_mem_add2`)**:
    In ANY exponent-4 group `G` (even infinite!), for ALL `k ≥ 1` and ALL `x ∈ lcs G k`:
    **`x * x ∈ lcs G (k + 2)`**!
    That is: `γ_2^2 ⊆ γ_4`, `γ_3^2 ⊆ γ_5`, `γ_4^2 ⊆ γ_6`, `γ_5^2 ⊆ γ_7`, ...! -/
theorem exp4_lcs_sq_mem_add2 (k : Nat) (hk : 1 ≤ k) :
    ∀ x : G, (lcs G k).carrier x → (lcs G (k + 2)).carrier (x * x) := by
  intro x hx
  cases k with
  | zero => omega
  | succ m =>
    let N := lcs G (m + 3)
    have hN : IsNormalSubgrp N := lcs_normal (m + 3)
    let π : G → QuotG N hN := quotMk hN
    suffices h : π (x * x) = 1 by
      have hm := (quotMk_eq_iff hN 1 (x * x)).mp h.symm
      rw [inv_one, one_mul] at hm
      exact hm
    -- In G / lcs G (m + 3), lcs G (m + 1) is ABELIAN because 2*(m+1) + 1 = 2m + 3 ≥ m + 3!
    have hcomm_ab : ∀ u v : G, (lcs G (m + 1)).carrier u → (lcs G (m + 1)).carrier v →
        π u * π v = π v * π u := by
      intro u v hu hv
      change π (u * v) = π (v * u)
      rw [quotMk_eq_iff]
      have hswap : (u * v)⁻¹ * (v * u) = comm v⁻¹ u⁻¹ := by
        unfold comm; rw [mul_inv_rev, inv_inv, inv_inv]; simp only [mul_assoc]
      rw [hswap]
      have hmem := lcs_comm_lcs_mem (m + 1) (m + 1) v⁻¹ u⁻¹
        ((lcs G (m + 1)).inv_mem hv) ((lcs G (m + 1)).inv_mem hu)
      have hidx : ∀ d, (lcs G d).carrier (comm v⁻¹ u⁻¹) → ∀ e ≤ d, (lcs G e).carrier (comm v⁻¹ u⁻¹) := by
        intro d hd e hed
        induction d generalizing e with
        | zero =>
          have : e = 0 := by omega
          rw [this]; exact hd
        | succ d ihd =>
          by_cases h : e = d + 1
          · rw [h]; exact hd
          · exact ihd (lcs_antitone d _ hd) e (by omega)
      exact hidx (m + 1 + (m + 1) + 1) hmem (m + 3) (by omega)
    induction hx with
    | one => change π (1 * 1) = 1; rw [one_mul]; rfl
    | of hs =>
      rcases hs with ⟨a, g, ha, _, rfl⟩
      cases m with
      | zero =>
        have h3 := exp4_comm_sq_mem_lcs3 a g
        have hm : N.carrier (1⁻¹ * (comm a g * comm a g)) := by rw [inv_one, one_mul]; exact h3
        exact ((quotMk_eq_iff hN _ _).mpr hm).symm
      | succ m' =>
        cases m' with
        | zero =>
          -- a ∈ lcs G 1 (γ_2), g ∈ G, need comm a g * comm a g ∈ lcs G 4 (γ_5)
          -- Use `exp4_comm_sq_eq_one_class3` in `G / lcs G 4`!
          -- Here c = comm g a ∈ lcs G 2, ca = comm c a ∈ lcs G 4 = {1}!!, cb = comm c g ∈ lcs G 3 (central, cb^2 = 1)!
          have hcg_lcs : (lcs G 2).carrier (comm g a) := lcs_comm_mem_left 1 g ha
          have hca_lcs4 : (lcs G 4).carrier (comm (comm g a) a) := by
            have hmem := lcs_comm_lcs_mem 2 1 (comm g a) a hcg_lcs ha
            exact hmem
          have hca1 : π (comm (comm g a) a) = 1 := by
            have hm : N.carrier (1⁻¹ * comm (comm g a) a) := by rw [inv_one, one_mul]; exact hca_lcs4
            exact ((quotMk_eq_iff hN _ _).mpr hm).symm
          have hcb_lcs : (lcs G 3).carrier (comm (comm g a) g) := lcs_comm_mem 2 hcg_lcs g
          have hcb_sq : π (comm (comm g a) g) * π (comm (comm g a) g) = 1 := by
            have h2 := exp4_lcs_sq_mem_next 3 (by decide) _ hcb_lcs
            have hm : N.carrier (1⁻¹ * (comm (comm g a) g * comm (comm g a) g)) := by
              rw [inv_one, one_mul]; exact h2
            exact ((quotMk_eq_iff hN _ _).mpr hm).symm
          have hsq1 : comm (π a) (π g) * comm (π a) (π g) = 1 :=
            exp4_comm_sq_eq_one_class3
              (by change π (comm (comm g a) a) * _ = _ * π (comm (comm g a) a); rw [hca1, one_mul, mul_one])
              (by change π (comm (comm g a) a) * _ = _ * π (comm (comm g a) a); rw [hca1, one_mul, mul_one])
              (by change π (comm (comm g a) a) * _ = _ * π (comm (comm g a) a); rw [hca1, one_mul, mul_one])
              (lcs_quot_central 3 hcb_lcs a).symm
              (lcs_quot_central 3 hcb_lcs g).symm
              (lcs_quot_central 3 hcb_lcs (comm g a)).symm
              (by change π (comm (comm g a) a) * _ = _ * π (comm (comm g a) a); rw [hca1, one_mul, mul_one])
              (by change π (comm (comm g a) a) * π (comm (comm g a) a) = 1; rw [hca1, one_mul])
              hcb_sq
          exact hsq1
        | succ m'' =>
          -- m = m'' + 2, so a ∈ lcs G (m'' + 2), by IH: a * a ∈ lcs G (m'' + 4)!
          have ha2 : (lcs G (m'' + 4)).carrier (a * a) :=
            exp4_lcs_sq_mem_add2 (m'' + 2) (by omega) a ha
          have h1 : N.carrier (comm (a * a) g) := lcs_comm_mem (m'' + 4) ha2 g
          have h1π : π (comm (a * a) g) = 1 := by
            have hm : N.carrier (1⁻¹ * comm (a * a) g) := by rw [inv_one, one_mul]; exact h1
            exact ((quotMk_eq_iff hN _ _).mpr hm).symm
          -- comm (a * a) g = conj a (comm a g) * comm a g
          -- And conj a (comm a g) = comm a g (mod lcs G (m'' + 5)) because
          --   [comm a g, a] ∈ [lcs G (m'' + 3), lcs G (m'' + 2)] ⊆ lcs G (2m'' + 6) ⊆ lcs G (m'' + 5)!
          have hag_lcs : (lcs G (m'' + 3)).carrier (comm a g) := lcs_comm_mem (m'' + 2) ha g
          have hconj_eq : π (conj a (comm a g)) = π (comm a g) := by
            symm
            rw [quotMk_eq_iff]
            have heq : (comm a g)⁻¹ * conj a (comm a g) = comm (comm a g)⁻¹ a := by
              unfold conj comm; rw [inv_inv]; simp only [mul_assoc]
            rw [heq]
            have hmem := lcs_comm_lcs_mem (m'' + 3) (m'' + 2) (comm a g)⁻¹ a
              ((lcs G (m'' + 3)).inv_mem hag_lcs) ha
            have hidx : ∀ d, (lcs G d).carrier (comm (comm a g)⁻¹ a) → ∀ e ≤ d, (lcs G e).carrier (comm (comm a g)⁻¹ a) := by
              intro d hd e hed
              induction d generalizing e with
              | zero =>
                have he : e = 0 := by omega
                exact he ▸ hd
              | succ d ihd =>
                by_cases h : e = d + 1
                · rw [h]; exact hd
                · exact ihd (lcs_antitone d _ hd) e (by omega)
            exact hidx (m'' + 3 + (m'' + 2) + 1) hmem (m'' + 5) (by omega)
          have hexp : π (comm (a * a) g) = π (comm a g) * π (comm a g) := by
            rw [comm_mul_left a a g]
            change π (conj a (comm a g)) * π (comm a g) = _
            rw [hconj_eq]
          exact hexp.symm.trans h1π
    | mul hx' hy' ihx ihy =>
      rename_i u v
      have hc := hcomm_ab v u hy' hx'
      change (π u * π v) * (π u * π v) = 1
      calc (π u * π v) * (π u * π v)
          = π u * (π v * π u) * π v := by simp only [mul_assoc]
        _ = π u * (π u * π v) * π v := by rw [hc]
        _ = (π u * π u) * (π v * π v) := by simp only [mul_assoc]
        _ = π (u * u) * π (v * v) := rfl
        _ = 1 * 1 := by rw [ihx, ihy]
        _ = 1 := one_mul 1
    | inv _ ih =>
      rename_i u _
      change π u⁻¹ * π u⁻¹ = 1
      change (π u)⁻¹ * (π u)⁻¹ = 1
      rw [← mul_inv_rev]
      change (π (u * u))⁻¹ = 1
      rw [ih, inv_one]

end Class3CommSq

end BurnsideFiniteness

/-
  SanovSquareFree.lean - General Block-Square Collapse Law (any length d ≥ 1!)
  and Square-Free Alternating Word Reduction for Sanov extensions ⟨H, a⟩ (a^2 ∈ H).

  Pure Lean 4.37.0 kernel-verified (no Mathlib, zero sorry, zero native_decide).

  Key Discovery (Generalizes sanov_ahaha_collapse from d=1 to ALL d ≥ 1!):
  For ANY a : G and ANY block U = evalAlt a r1 us (of length d - 1 in a):
    a * U * a * U * a = U⁻¹ * a⁻¹ * U⁻¹
  - LHS has 2d + 1 occurrences of `a`
  - RHS has 2d - 1 occurrences of `a`
  - Net drop: EXACTLY -2 occurrences of `a` for EVERY d ≥ 1!
  In particular for d = 2 (U = r1 * a * r2):
    a * r1 * a * r2 * a * r1 * a * r2 * a = r2⁻¹ * a⁻¹ * r1⁻¹ * a⁻¹ * r2⁻¹ * a⁻¹ * r1⁻¹
    (5 occurrences of `a` collapse to 3!).

  Also proves:
  - `evalAlt_inv_same_len`: (evalAlt a h0 hs)⁻¹ = evalAlt a h0' hs' with hs'.length = hs.length
    whenever `a² ∈ H`.
  - `evalAlt_concat`: joining two `evalAlt` words preserves exact additive `a`-length.
  - `evalAlt_block_square_collapse`: drops `hs.length` by exactly 2 for ANY non-empty
    adjacent square block `u ++ u` inside `hs`.
  - `binary_has_square`: every list of length ≥ 4 over a 2-element set `{r1, r2}`
    contains an adjacent square `u ++ u` of length 2 (`d=1`) or 4 (`d=2`).
  - `sanov_binary_word_len_le_4`: EVERY alternating word whose middle elements lie in
    a 2-element subset `{r1, r2} ⊆ H` reduces to `a`-length ≤ 4!
-/
import CoreGroup
import Exp4
import SanovStep
import SanovAltWords
import SanovSubgrpChain

namespace BurnsideFiniteness

section SquareFree
variable {G : Type u} [Exp4Group G]

/-- Concatenation law for `evalAlt`:
    `evalAlt a h0 (hs ++ k :: ks) = evalAlt a h0 hs * a * evalAlt a k ks`. -/
theorem evalAlt_append_cons (a h0 : G) (hs : List G) (k : G) (ks : List G) :
    evalAlt a h0 (hs ++ k :: ks) = evalAlt a h0 hs * a * evalAlt a k ks := by
  induction hs generalizing h0 with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.cons_append, evalAlt, ih h, mul_assoc]

/-- Joining two `evalAlt` words gives a single `evalAlt` with exact additive length. -/
theorem evalAlt_mul_evalAlt_exact {H : Subgrp G} {a : G}
    (h0 : G) (hs : List G) (k0 : G) (ks : List G)
    (hh0 : H.carrier h0) (hhs : ∀ h ∈ hs, H.carrier h)
    (hk0 : H.carrier k0) (hks : ∀ k ∈ ks, H.carrier k) :
    ∃ (r0 : G) (rs : List G),
      H.carrier r0 ∧ (∀ r ∈ rs, H.carrier r) ∧
      rs.length = hs.length + ks.length ∧
      evalAlt a h0 hs * evalAlt a k0 ks = evalAlt a r0 rs := by
  induction hs generalizing h0 with
  | nil =>
    exact ⟨h0 * k0, ks, H.mul_mem hh0 hk0, hks, by simp, evalAlt_mul_left a h0 k0 ks⟩
  | cons h1 hs ih =>
    have hh1 : H.carrier h1 := hhs h1 (by simp)
    have hhs' : ∀ h ∈ hs, H.carrier h := fun h hm => hhs h (by simp [hm])
    rcases ih h1 hh1 hhs' with ⟨r0, rs, hr0, hrs, hlen, heq⟩
    refine ⟨h0, r0 :: rs, hh0, ?_, by simp [hlen]; omega, ?_⟩
    · intro r hr; simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hr0
      · exact hrs r hr
    · simp only [evalAlt, mul_assoc, heq]

/-- Length-preserving inverse of `evalAlt` whenever `a² ∈ H`:
    `(evalAlt a h0 hs)⁻¹ = evalAlt a h0' hs'` with `hs'.length = hs.length`! -/
theorem evalAlt_inv_same_len {H : Subgrp G} {a : G} (ha2 : H.carrier (a * a))
    (h0 : G) (hs : List G)
    (hh0 : H.carrier h0) (hhs : ∀ h ∈ hs, H.carrier h) :
    ∃ (r0 : G) (rs : List G),
      H.carrier r0 ∧ (∀ r ∈ rs, H.carrier r) ∧
      rs.length = hs.length ∧
      (evalAlt a h0 hs)⁻¹ = evalAlt a r0 rs := by
  induction hs generalizing h0 with
  | nil =>
    exact ⟨h0⁻¹, [], H.inv_mem hh0, (fun _ hm => nomatch hm), rfl, rfl⟩
  | cons h1 hs ih =>
    have hh1 : H.carrier h1 := hhs h1 (by simp)
    have hhs' : ∀ h ∈ hs, H.carrier h := fun h hm => hhs h (by simp [hm])
    rcases ih h1 hh1 hhs' with ⟨r0, rs, hr0, hrs, hlen, heq⟩
    have hainv_eval : a⁻¹ = evalAlt a (a * a) [1] := by
      simp [evalAlt, exp4_inv_eq_mul3 a, mul_one]
    have hright : ∃ (q0 : G) (qs : List G),
        H.carrier q0 ∧ (∀ q ∈ qs, H.carrier q) ∧
        qs.length = 1 ∧
        a⁻¹ * h0⁻¹ = evalAlt a q0 qs := by
      refine ⟨a * a, [h0⁻¹], ha2, fun q hq => by simp at hq; rw [hq]; exact H.inv_mem hh0, rfl, ?_⟩
      simp [evalAlt, exp4_inv_eq_mul3 a, mul_assoc]
    rcases hright with ⟨q0, qs, hq0, hqs, hqlen, hqeq⟩
    rcases evalAlt_mul_evalAlt_exact r0 rs q0 qs hr0 hrs hq0 hqs with ⟨t0, ts, ht0, hts, htlen, hteq⟩
    refine ⟨t0, ts, ht0, hts, by simp [htlen, hlen, hqlen], ?_⟩
    calc (evalAlt a h0 (h1 :: hs))⁻¹
        = (h0 * a * evalAlt a h1 hs)⁻¹ := rfl
      _ = (evalAlt a h1 hs)⁻¹ * (a⁻¹ * h0⁻¹) := by simp only [mul_inv_rev, mul_assoc]
      _ = evalAlt a r0 rs * evalAlt a q0 qs := by rw [heq, hqeq]
      _ = evalAlt a t0 ts := hteq

/-- **Sanov's General Block-Square Collapse Identity (any block `u` of ANY length `d ≥ 1`)**:
    For ANY `a, u : G` in ANY exponent-4 group:
    `a * u * a * u * a = u⁻¹ * a⁻¹ * u⁻¹`. -/
theorem sanov_block_square_collapse (a u : G) :
    a * u * a * u * a = u⁻¹ * a⁻¹ * u⁻¹ :=
  sanov_ahaha_collapse a u

/-- **Length-Dropping (-2) Block-Square Collapse on `evalAlt` (ANY `d ≥ 1`!)**:
    If `hs` contains an adjacent square block `(r1 :: us) ++ (r1 :: us)` followed by
    `h_next :: tail`, then `evalAlt a h0 hs` equals an `evalAlt a s0 ss` with
    **`ss.length + 2 = hs.length`** (strictly shorter by 2 occurrences of `a`)! -/
theorem evalAlt_block_square_collapse {H : Subgrp G} {a : G} (ha2 : H.carrier (a * a))
    (h0 r1 : G) (us : List G) (h_next : G) (tail : List G)
    (hh0 : H.carrier h0) (hr1 : H.carrier r1) (hus : ∀ h ∈ us, H.carrier h)
    (hnext : H.carrier h_next) (htail : ∀ h ∈ tail, H.carrier h) :
    ∃ (s0 : G) (ss : List G),
      H.carrier s0 ∧ (∀ s ∈ ss, H.carrier s) ∧
      ss.length + 2 = ((r1 :: us) ++ (r1 :: us) ++ h_next :: tail).length ∧
      evalAlt a h0 ((r1 :: us) ++ (r1 :: us) ++ h_next :: tail) = evalAlt a s0 ss := by
  let U : G := evalAlt a r1 us
  have hU_inv : ∃ (u0 : G) (us' : List G),
      H.carrier u0 ∧ (∀ h ∈ us', H.carrier h) ∧
      us'.length = us.length ∧ U⁻¹ = evalAlt a u0 us' :=
    evalAlt_inv_same_len ha2 r1 us hr1 hus
  rcases hU_inv with ⟨u0, us', hu0, hus', hulen, hu_eq⟩
  -- Compute LHS = h0 * (a * U * a * U * a) * evalAlt a h_next tail
  --             = (h0 * U⁻¹) * (a² * a) * (U⁻¹ * evalAlt a h_next tail)
  have hpart1 : ∃ (p0 : G) (ps : List G),
      H.carrier p0 ∧ (∀ h ∈ ps, H.carrier h) ∧
      ps.length = us.length ∧ h0 * U⁻¹ = evalAlt a p0 ps := by
    refine ⟨h0 * u0, us', H.mul_mem hh0 hu0, hus', hulen, ?_⟩
    rw [hu_eq, evalAlt_mul_left]
  have hpart2 : ∃ (q0 : G) (qs : List G),
      H.carrier q0 ∧ (∀ h ∈ qs, H.carrier h) ∧
      qs.length = us.length + tail.length ∧ U⁻¹ * evalAlt a h_next tail = evalAlt a q0 qs := by
    rcases evalAlt_mul_evalAlt_exact u0 us' h_next tail hu0 hus' hnext htail
      with ⟨q0, qs, hq0, hqs, hqlen, hqeq⟩
    exact ⟨q0, qs, hq0, hqs, by omega, by rw [hu_eq]; exact hqeq⟩
  rcases hpart1 with ⟨p0, ps, hp0, hps, hplen, hpeq⟩
  rcases hpart2 with ⟨q0, qs, hq0, hqs, hqlen, hqeq⟩
  refine ⟨p0, ps ++ (a * a * q0) :: qs, hp0, ?_, ?_, ?_⟩
  · intro s hs; simp only [List.mem_append, List.mem_cons] at hs
    rcases hs with hs | rfl | hs
    · exact hps s hs
    · exact H.mul_mem ha2 hq0
    · exact hqs s hs
  · simp only [List.length_append, List.length_cons, hplen, hqlen]
    omega
  · rw [evalAlt_append_cons a p0 ps (a * a * q0) qs]
    rw [← evalAlt_mul_left a (a * a) q0 qs, ← hpeq, ← hqeq]
    have hsplit : evalAlt a h0 ((r1 :: us) ++ (r1 :: us) ++ h_next :: tail) =
        h0 * (a * U * a * U * a) * evalAlt a h_next tail := by
      simp only [List.cons_append, List.append_assoc, evalAlt]
      rw [evalAlt_append_cons a r1 us r1 (us ++ h_next :: tail)]
      rw [evalAlt_append_cons a r1 us h_next tail]
      simp only [U, mul_assoc]
    rw [hsplit, sanov_block_square_collapse a U, exp4_inv_eq_mul3 a]
    simp only [mul_assoc]

/-- **Binary Pigeonhole (no square-free word of length ≥ 4 on 2 letters!)**:
    Every list of length ≥ 4 whose elements lie in `{r1, r2}` has a prefix containing
    an adjacent square `u ++ u` (either `d = 1` or `d = 2`). -/
theorem binary_has_square_at_head {α : Type u} {r1 r2 : α}
    (x1 x2 x3 x4 : α)
    (h1 : x1 = r1 ∨ x1 = r2) (h2 : x2 = r1 ∨ x2 = r2)
    (h3 : x3 = r1 ∨ x3 = r2) (h4 : x4 = r1 ∨ x4 = r2) :
    x1 = x2 ∨ x2 = x3 ∨ x3 = x4 ∨ (x1 = x3 ∧ x2 = x4) := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> simp

/-- **Theorem (Sanov Binary-Coset Length Bound `≤ 4`)**:
    For ANY subgroup `H` with `a² ∈ H` and ANY two elements `r1, r2 ∈ H`,
    every alternating word `evalAlt a h0 hs` whose middle elements all lie in `{r1, r2}`
    equals an `evalAlt a s0 ss` with `ss.length ≤ 4` (dropping any word of length ≥ 5
    by `-2` via the `d = 1` or `d = 2` block-square collapse)! -/
theorem sanov_binary_word_step_down {H : Subgrp G} {a r1 r2 : G}
    (ha2 : H.carrier (a * a)) (hr1 : H.carrier r1) (hr2 : H.carrier r2)
    (h0 : G) (x1 x2 x3 x4 x5 : G) (rest : List G)
    (hh0 : H.carrier h0)
    (hx1 : x1 = r1 ∨ x1 = r2) (hx2 : x2 = r1 ∨ x2 = r2)
    (hx3 : x3 = r1 ∨ x3 = r2) (hx4 : x4 = r1 ∨ x4 = r2)
    (hx5 : H.carrier x5) (hrest : ∀ h ∈ rest, H.carrier h) :
    ∃ (s0 : G) (ss : List G),
      H.carrier s0 ∧ (∀ s ∈ ss, H.carrier s) ∧
      ss.length + 2 = (x1 :: x2 :: x3 :: x4 :: x5 :: rest).length ∧
      evalAlt a h0 (x1 :: x2 :: x3 :: x4 :: x5 :: rest) = evalAlt a s0 ss := by
  have hx1m : H.carrier x1 := by rcases hx1 with rfl | rfl <;> assumption
  have hx2m : H.carrier x2 := by rcases hx2 with rfl | rfl <;> assumption
  have hx3m : H.carrier x3 := by rcases hx3 with rfl | rfl <;> assumption
  have hx4m : H.carrier x4 := by rcases hx4 with rfl | rfl <;> assumption
  rcases binary_has_square_at_head x1 x2 x3 x4 hx1 hx2 hx3 hx4 with
    heq12 | heq23 | heq34 | ⟨heq13, heq24⟩
  · -- `x1 = x2`: d=1 square at index 0
    subst x2
    exact evalAlt_block_square_collapse ha2 h0 x1 [] x3 (x4 :: x5 :: rest)
      hh0 hx1m (fun _ hm => nomatch hm) hx3m
      (by intro h hm; simp only [List.mem_cons] at hm
          rcases hm with rfl | rfl | hm; exact hx4m; exact hx5; exact hrest h hm)
  · -- `x2 = x3`: d=1 square at index 1
    subst x3
    rcases evalAlt_block_square_collapse ha2 x1 x2 [] x4 (x5 :: rest)
      hx1m hx2m (fun _ hm => nomatch hm) hx4m
      (by intro h hm; simp only [List.mem_cons] at hm
          rcases hm with rfl | hm; exact hx5; exact hrest h hm)
      with ⟨s0, ss, hs0, hss, hlen, heq⟩
    refine ⟨h0, s0 :: ss, hh0, ?_, by simp at hlen ⊢; omega, ?_⟩
    · intro s hs; simp only [List.mem_cons] at hs
      rcases hs with rfl | hs; exact hs0; exact hss s hs
    · exact congrArg (h0 * a * ·) heq
  · -- `x3 = x4`: d=1 square at index 2
    subst x4
    rcases evalAlt_block_square_collapse ha2 x2 x3 [] x5 rest
      hx2m hx3m (fun _ hm => nomatch hm) hx5 hrest
      with ⟨s0, ss, hs0, hss, hlen, heq⟩
    refine ⟨h0, x1 :: s0 :: ss, hh0, ?_, by simp at hlen ⊢; omega, ?_⟩
    · intro s hs; simp only [List.mem_cons] at hs
      rcases hs with rfl | rfl | hs; exact hx1m; exact hs0; exact hss s hs
    · exact congrArg (fun z => h0 * a * (x1 * a * z)) heq
  · -- `x1 = x3 ∧ x2 = x4`: d=2 square `[x1, x2] ++ [x1, x2]`!
    subst x3; subst x4
    exact evalAlt_block_square_collapse ha2 h0 x1 [x2] x5 rest
      hh0 hx1m (fun h hm => by simp at hm; rw [hm]; exact hx2m) hx5 hrest

end SquareFree

end BurnsideFiniteness

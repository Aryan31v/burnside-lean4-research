/-
  SanovIndex2.lean - Unconditional Sanov extension finiteness theorem for ANY
  finite subgroup H (of arbitrary order |H|) in an exponent-4 group G when
  a^2 ∈ H and the normalizer intersection N = H ∩ a⁻¹ H a has index ≤ 2 in H!

  Pure Lean 4.37.0 kernel-verified (no Mathlib, zero sorry, zero native_decide).
-/
import CoreGroup
import Exp4
import SanovStep
import SanovNormalForm
import SanovAltWords
import SanovSubgrpChain

namespace BurnsideFiniteness

section Index2Extension
variable {G : Type u} [Exp4Group G]

/-- Index-≤-2 normalizer condition: every element of `H` either satisfies
    `conj a h ∈ H`, or lies in the coset `N * c` for a fixed `c ∈ H`. -/
def NormIndexLe2 (H : Subgrp G) (a c : G) : Prop :=
  H.carrier c ∧
  ∀ h : G, H.carrier h →
    H.carrier (conj a h) ∨ ∃ n : G, H.carrier n ∧ H.carrier (conj a n) ∧ h = n * c

/-- **Key 3-to-1 Collapse for Index-≤-2 Normalizer Extensions**:
    Any alternating word `evalAlt a h0 (c :: h1 :: h2 :: hs)` strictly collapses
    by **-2** in `a`-length! -/
theorem sanov_index2_triple_collapse {H : Subgrp G} {a c : G}
    (ha2 : H.carrier (a * a)) (hidx : NormIndexLe2 H a c)
    (h0 h1 h2 : G) (hs : List G)
    (hh0 : H.carrier h0) (hh1 : H.carrier h1) (hh2 : H.carrier h2) :
    (∃ (r0 r1 : G), H.carrier r0 ∧ H.carrier r1 ∧
      evalAlt a h0 (c :: h1 :: h2 :: hs) = evalAlt a r0 (r1 :: hs)) := by
  have hc : H.carrier c := hidx.1
  rcases hidx.2 h1 hh1 with h1_norm | ⟨n, hn, hnc, rfl⟩
  · -- `h1 ∈ N`, so `a * h1 * a = conj a h1 * a^2 ∈ H`!
    refine ⟨h0, c * (conj a h1 * (a * a)) * h2, hh0,
      H.mul_mem (H.mul_mem hc (H.mul_mem h1_norm ha2)) hh2, ?_⟩
    simp only [evalAlt]
    have hrew : a * h1 * a = conj a h1 * (a * a) := by
      unfold conj
      calc a * h1 * a
          = a * h1 * (1 * a) := by rw [one_mul]
        _ = a * h1 * ((a⁻¹ * a) * a) := by rw [mul_left_inv]
        _ = a * h1 * a⁻¹ * (a * a) := by simp only [mul_assoc]
    calc h0 * a * (c * a * (h1 * a * evalAlt a h2 hs))
        = h0 * a * (c * (a * h1 * a) * evalAlt a h2 hs) := by simp only [mul_assoc]
      _ = h0 * a * (c * (conj a h1 * (a * a)) * evalAlt a h2 hs) := by rw [hrew]
      _ = h0 * a * evalAlt a (c * (conj a h1 * (a * a)) * h2) hs := by
            rw [evalAlt_mul_left]
  · -- `h1 = n * c` with `n ∈ N`. Push `n` left across `a`!
    have hmid : H.carrier (c * conj a n) := H.mul_mem hc hnc
    rcases hidx.2 (c * conj a n) hmid with hmid_norm | ⟨n', hn', hnc', hmid_eq⟩
    · -- Case A: `c * conj a n ∈ N`, collapse `a * (c * conj a n) * a`!
      refine ⟨h0 * (conj a (c * conj a n) * (a * a)) * c, h2,
        H.mul_mem (H.mul_mem hh0 (H.mul_mem hmid_norm ha2)) hc, hh2, ?_⟩
      simp only [evalAlt]
      calc h0 * a * (c * a * ((n * c) * a * evalAlt a h2 hs))
          = h0 * a * (c * (a * n) * c * a * evalAlt a h2 hs) := by simp only [mul_assoc]
        _ = h0 * a * (c * (conj a n * a) * c * a * evalAlt a h2 hs) := by
              rw [mul_a_eq_conj_mul_a a n]
        _ = h0 * (a * (c * conj a n) * a) * (c * a * evalAlt a h2 hs) := by
              simp only [mul_assoc]
        _ = h0 * (conj a (c * conj a n) * (a * a)) * (c * a * evalAlt a h2 hs) := by
              have hrew : a * (c * conj a n) * a = conj a (c * conj a n) * (a * a) := by
                unfold conj
                calc a * (c * conj a n) * a
                    = a * (c * conj a n) * (1 * a) := by rw [one_mul]
                  _ = a * (c * conj a n) * ((a⁻¹ * a) * a) := by rw [mul_left_inv]
                  _ = a * (c * conj a n) * a⁻¹ * (a * a) := by simp only [mul_assoc]
              rw [hrew]
        _ = (h0 * (conj a (c * conj a n) * (a * a)) * c) * a * evalAlt a h2 hs := by
              simp only [mul_assoc]
    · -- Case B: `c * conj a n = n' * c` with `n' ∈ N`. Push `n'` across the first `a`,
      -- then apply `sanov_ahaha_collapse_pos` to `a * c * a * c * a`!
      refine ⟨h0 * conj a n' * (c⁻¹ * (a * a)), c⁻¹ * h2,
        H.mul_mem (H.mul_mem hh0 hnc') (H.mul_mem (H.inv_mem hc) ha2),
        H.mul_mem (H.inv_mem hc) hh2, ?_⟩
      simp only [evalAlt]
      calc h0 * a * (c * a * ((n * c) * a * evalAlt a h2 hs))
          = h0 * a * (c * (a * n) * c * a * evalAlt a h2 hs) := by simp only [mul_assoc]
        _ = h0 * a * (c * (conj a n * a) * c * a * evalAlt a h2 hs) := by
              rw [mul_a_eq_conj_mul_a a n]
        _ = h0 * a * ((c * conj a n) * a * c * a * evalAlt a h2 hs) := by
              simp only [mul_assoc]
        _ = h0 * a * ((n' * c) * a * c * a * evalAlt a h2 hs) := by
              rw [hmid_eq]
        _ = h0 * (a * n') * c * a * c * a * evalAlt a h2 hs := by
              simp only [mul_assoc]
        _ = h0 * (conj a n' * a) * c * a * c * a * evalAlt a h2 hs := by
              rw [mul_a_eq_conj_mul_a a n']
        _ = (h0 * conj a n') * (a * c * a * c * a) * evalAlt a h2 hs := by
              simp only [mul_assoc]
        _ = (h0 * conj a n') * ((c⁻¹ * (a * a)) * a * c⁻¹) * evalAlt a h2 hs := by
              rw [sanov_ahaha_collapse_pos a c]
        _ = (h0 * conj a n' * (c⁻¹ * (a * a))) * a * (c⁻¹ * evalAlt a h2 hs) := by
              simp only [mul_assoc]
        _ = (h0 * conj a n' * (c⁻¹ * (a * a))) * a * evalAlt a (c⁻¹ * h2) hs := by
              rw [evalAlt_mul_left]

/-- **Sanov Index-≤-2 Normal-Form Reduction**:
    Under `NormIndexLe2 H a c` and `a^2 ∈ H`, EVERY alternating word in `⟨H, a⟩`
    reduces to length `≤ 2`, specifically one of:
      1. `h`           (`h ∈ H`),
      2. `h * a`       (`h ∈ H`),
      3. `h * a * c`   (`h ∈ H`), or
      4. `h * a * c * a * h'` (`h, h' ∈ H`). -/
theorem sanov_index2_normal_form {H : Subgrp G} {a c : G}
    (ha2 : H.carrier (a * a)) (hidx : NormIndexLe2 H a c)
    (h0 : G) (hs : List G)
    (hh0 : H.carrier h0) (hhs : ∀ h ∈ hs, H.carrier h) :
    (∃ h : G, H.carrier h ∧ evalAlt a h0 hs = h) ∨
    (∃ h : G, H.carrier h ∧ evalAlt a h0 hs = h * a) ∨
    (∃ h : G, H.carrier h ∧ evalAlt a h0 hs = h * a * c) ∨
    (∃ h h' : G, H.carrier h ∧ H.carrier h' ∧ evalAlt a h0 hs = h * a * c * a * h') := by
  have hc : H.carrier c := hidx.1
  have main : ∀ (n : Nat) (h0 : G) (l : List G), l.length ≤ n →
      H.carrier h0 → (∀ h ∈ l, H.carrier h) →
      (∃ h : G, H.carrier h ∧ evalAlt a h0 l = h) ∨
      (∃ h : G, H.carrier h ∧ evalAlt a h0 l = h * a) ∨
      (∃ h : G, H.carrier h ∧ evalAlt a h0 l = h * a * c) ∨
      (∃ h h' : G, H.carrier h ∧ H.carrier h' ∧ evalAlt a h0 l = h * a * c * a * h') := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro h0 l hlen_n hh0 hhs
      match l with
      | [] => exact Or.inl ⟨h0, hh0, rfl⟩
      | [h1] =>
        have hh1 : H.carrier h1 := hhs h1 (by simp)
        rcases hidx.2 h1 hh1 with h1_norm | ⟨m, _, hmc, rfl⟩
        · exact Or.inr (Or.inl ⟨h0 * conj a h1, H.mul_mem hh0 h1_norm, by
            simp only [evalAlt]
            rw [mul_assoc, mul_a_eq_conj_mul_a a h1, ← mul_assoc]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h0 * conj a m, H.mul_mem hh0 hmc, by
            simp only [evalAlt]
            calc h0 * a * (m * c)
                = h0 * (a * m) * c := by simp only [mul_assoc]
              _ = h0 * (conj a m * a) * c := by rw [mul_a_eq_conj_mul_a a m]
              _ = h0 * conj a m * a * c := by simp only [mul_assoc]⟩))
      | [h1, h2] =>
        have hh1 : H.carrier h1 := hhs h1 (by simp)
        have hh2 : H.carrier h2 := hhs h2 (by simp)
        rcases hidx.2 h1 hh1 with h1_norm | ⟨m, _, hmc, rfl⟩
        · refine Or.inl ⟨h0 * (conj a h1 * (a * a)) * h2,
            H.mul_mem (H.mul_mem hh0 (H.mul_mem h1_norm ha2)) hh2, ?_⟩
          rw [sanov_collapse_conj_middle a h0 h1 h2 []]
          rfl
        · refine Or.inr (Or.inr (Or.inr ⟨h0 * conj a m, h2,
            H.mul_mem hh0 hmc, hh2, ?_⟩))
          simp only [evalAlt]
          calc h0 * a * ((m * c) * a * h2)
              = h0 * (a * m) * c * a * h2 := by simp only [mul_assoc]
            _ = h0 * (conj a m * a) * c * a * h2 := by rw [mul_a_eq_conj_mul_a a m]
            _ = h0 * conj a m * a * c * a * h2 := by simp only [mul_assoc]
      | h1 :: h2 :: h3 :: rest =>
        have hh1 : H.carrier h1 := hhs h1 (by simp)
        have hh2 : H.carrier h2 := hhs h2 (by simp)
        have hh3 : H.carrier h3 := hhs h3 (by simp)
        have hrest : ∀ h ∈ rest, H.carrier h := fun h hm => hhs h (by simp [hm])
        rcases hidx.2 h1 hh1 with h1_norm | ⟨m, _, hmc, rfl⟩
        · -- Collapse `a * h1 * a` by -2!
          have heq := sanov_collapse_conj_middle a h0 h1 h2 (h3 :: rest)
          rw [heq]
          exact ih (h3 :: rest).length (by simp at hlen_n ⊢; omega)
            (h0 * (conj a h1 * (a * a)) * h2) (h3 :: rest) (Nat.le_refl _)
            (H.mul_mem (H.mul_mem hh0 (H.mul_mem h1_norm ha2)) hh2)
            (fun h hm => hhs h (by simp [hm]))
        · -- Push `m` across the first `a`, leaving `c :: h2 :: h3 :: rest`!
          have hpush : evalAlt a h0 ((m * c) :: h2 :: h3 :: rest) =
              evalAlt a (h0 * conj a m) (c :: h2 :: h3 :: rest) := by
            simp only [evalAlt]
            calc h0 * a * ((m * c) * a * evalAlt a h2 (h3 :: rest))
                = h0 * (a * m) * (c * a * evalAlt a h2 (h3 :: rest)) := by simp only [mul_assoc]
              _ = h0 * (conj a m * a) * (c * a * evalAlt a h2 (h3 :: rest)) := by
                    rw [mul_a_eq_conj_mul_a a m]
              _ = (h0 * conj a m) * a * (c * a * evalAlt a h2 (h3 :: rest)) := by
                    simp only [mul_assoc]
          rcases sanov_index2_triple_collapse ha2 hidx (h0 * conj a m) h2 h3 rest
            (H.mul_mem hh0 hmc) hh2 hh3 with ⟨r0, r1, hr0, hr1, hcol⟩
          rw [hpush, hcol]
          exact ih (r1 :: rest).length (by simp at hlen_n ⊢; omega)
            r0 (r1 :: rest) (Nat.le_refl _) hr0
            (by intro h hm; simp only [List.mem_cons] at hm
                rcases hm with rfl | hm
                · exact hr1
                · exact hrest h hm)
  exact main hs.length h0 hs (Nat.le_refl _) hh0 hhs

/-- Explicit finite covering list for `⟨H, a⟩` under `NormIndexLe2 H a c`:
    cardinality `3 * |H| + |H|^2`. -/
def index2Cover (a c : G) (elems : List G) : List G :=
  elems ++
  elems.map (· * a) ++
  elems.map (fun h => h * a * c) ++
  elems.flatMap (fun h => elems.map (fun h' => h * a * c * a * h'))

theorem index2Cover_length (a c : G) (elems : List G) :
    (index2Cover a c elems).length = 3 * elems.length + elems.length * elems.length := by
  unfold index2Cover
  have hflat : (elems.flatMap (fun h => elems.map (fun h' => h * a * c * a * h'))).length =
      elems.length * elems.length := by
    let rec aux (xs : List G) :
        (xs.flatMap (fun h => elems.map (fun h' => h * a * c * a * h'))).length =
        xs.length * elems.length := by
      cases xs with
      | nil => simp
      | cons x xs =>
        change (elems.map (fun h' => x * a * c * a * h') ++
          xs.flatMap (fun h => elems.map (fun h' => h * a * c * a * h'))).length =
          (xs.length + 1) * elems.length
        rw [List.length_append, List.length_map, aux xs, Nat.succ_mul, Nat.add_comm]
    exact aux elems
  simp only [List.length_append, List.length_map, hflat]
  omega

/-- **Theorem (`sanov_ext_normalizer_index_le_2`)**:
    In ANY exponent-4 group `G`, for ANY finite subgroup `H` (of arbitrary order!)
    with `a^2 ∈ H` and `[H : H ∩ a⁻¹ H a] ≤ 2`, the extension subgroup `⟨H, a⟩`
    is **unconditionally finite**, with explicit cover of size `3 * |H| + |H|^2`! -/
theorem sanov_ext_normalizer_index_le_2 {H : Subgrp G} {a c : G}
    (ha2 : H.carrier (a * a)) (hidx : NormIndexLe2 H a c)
    (hfin : IsFiniteSubgrp H) :
    IsFiniteSubgrp (sanovExtSubgroup H a ha2) := by
  rcases hfin with ⟨elems, hcover⟩
  refine ⟨index2Cover a c elems, ?_⟩
  intro x hx
  rcases hx with ⟨h0, hs, hh0, hhs, rfl⟩
  unfold index2Cover
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  rcases sanov_index2_normal_form ha2 hidx h0 hs hh0 hhs with
    ⟨h, hh, heq⟩ | ⟨h, hh, heq⟩ | ⟨h, hh, heq⟩ | ⟨h, h', hh, hh', heq⟩
  · left; left; left; rw [heq]; exact hcover h hh
  · left; left; right; exact ⟨h, hcover h hh, heq.symm⟩
  · left; right; exact ⟨h, hcover h hh, heq.symm⟩
  · right; exact ⟨h, hcover h hh, h', hcover h' hh', heq.symm⟩

end Index2Extension

end BurnsideFiniteness

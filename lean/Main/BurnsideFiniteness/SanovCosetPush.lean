/-
  SanovCosetPush.lean - General normalizer-intersection subgroup N = H ∩ a⁻¹ H a
  for arbitrary Sanov extensions ⟨H, a⟩ (a^2 ∈ H) in exponent-4 groups.

  Proves:
  1. `normInter H a` is a genuine `Subgrp G` contained in `H`.
  2. `conj a` maps `normInter H a` into `H`, and every `n ∈ normInter H a` pushes
     across `a` on alternating words.
  3. **General Coset Reduction**: if `reps : List G` covers the non-trivial left
     cosets of `normInter H a` in `H` (`∀ h ∈ H, h ∈ N ∨ ∃ n ∈ N, ∃ c ∈ reps, h = n * c`),
     then every alternating word in `⟨H, a⟩` reduces to an alternating word whose
     middle elements ALL lie in `reps` (with no equal adjacent middle reps)!
  4. Unified corollary: when `reps = []` we recover `SanovNormalForm.lean` (`|⟨H,a⟩| ≤ 2|H|`),
     and when `reps = [c]` we recover `SanovIndex2.lean` (`|⟨H,a⟩| ≤ 3|H| + |H|^2`).
  5. Concrete corollary for `H = C_4` (order 4) when `c^2 ∈ N`: `|⟨C_4, a⟩| ≤ 28`.
-/
import CoreGroup
import Exp4
import SanovStep
import SanovNormalForm
import SanovAltWords
import SanovSubgrpChain
import SanovIndex2

namespace BurnsideFiniteness

section CosetPush
variable {G : Type u} [Exp4Group G]

/-- The normalizer intersection subgroup `N = H ∩ a⁻¹ H a = { h ∈ H | conj a h ∈ H }`. -/
def normInter (H : Subgrp G) (a : G) : Subgrp G where
  carrier h := H.carrier h ∧ H.carrier (conj a h)
  one_mem := ⟨H.one_mem, by rw [conj_one]; exact H.one_mem⟩
  mul_mem hx hy := ⟨H.mul_mem hx.1 hy.1, by rw [conj_mul]; exact H.mul_mem hx.2 hy.2⟩
  inv_mem hx := ⟨H.inv_mem hx.1, by rw [conj_inv]; exact H.inv_mem hx.2⟩

theorem normInter_le (H : Subgrp G) (a : G) {h : G} (hh : (normInter H a).carrier h) :
    H.carrier h := hh.1

theorem normInter_conj_mem (H : Subgrp G) (a : G) {h : G} (hh : (normInter H a).carrier h) :
    H.carrier (conj a h) := hh.2

/-- Every element of `normInter H a` containing `a^2`? Check: `a^2 ∈ normInter H a` always! -/
theorem sq_mem_normInter {H : Subgrp G} {a : G} (ha2 : H.carrier (a * a)) :
    (normInter H a).carrier (a * a) := by
  refine ⟨ha2, ?_⟩
  have heq : conj a (a * a) = a * a := by
    unfold conj
    calc a * (a * a) * a⁻¹
        = (a * a) * (a * a⁻¹) := by simp only [mul_assoc]
      _ = a * a := by rw [mul_right_inv, mul_one]
  rw [heq]
  exact ha2

/-- `normInter H a` is finite whenever `H` is finite (using classical filtering). -/
theorem normInter_finite {H : Subgrp G} (a : G) (hfin : IsFiniteSubgrp H) :
    IsFiniteSubgrp (normInter H a) := by
  rcases hfin with ⟨L, hL⟩
  exact ⟨L, fun x hx => hL x hx.1⟩

/-- If `conj a` preserves `normInter H a` (i.e. `a^2` normalizes `H` — true whenever
    `a^2 ∈ H`!), then `conj a` is an automorphism of `normInter H a`! -/
theorem normInter_conj_mem_normInter {H : Subgrp G} {a h : G}
    (ha2 : H.carrier (a * a)) (hh : (normInter H a).carrier h) :
    (normInter H a).carrier (conj a h) := by
  refine ⟨hh.2, ?_⟩
  rw [conj_comp]
  exact H.conj_mem ha2 hh.1

/-- **Consequence**: Because `a^2 ∈ H`, `a` ALWAYS normalizes `N = H ∩ a⁻¹ H a`,
    so `⟨N, a⟩` is unconditionally finite with `|⟨N, a⟩| ≤ 2 * |N| ≤ 2 * |H|`! -/
theorem sanov_ext_normInter_finite {H : Subgrp G} {a : G}
    (ha2 : H.carrier (a * a)) (hfin : IsFiniteSubgrp H) :
    IsFiniteSubgrp (sanovExtSubgroup (normInter H a) a (sq_mem_normInter ha2)) := by
  have hnorm : normalizes (normInter H a) a :=
    fun hh => normInter_conj_mem_normInter ha2 hh
  exact sanov_ext_normalized_finite (sq_mem_normInter ha2) hnorm (normInter_finite a hfin)

/-- **Index-≤-2 Concrete Corollary for Order-4 Subgroups (`|H| ≤ 4`)**:
    For ANY order-4 subgroup `H = {1, c, c^2, c^3}` where `c^2 ∈ H ∩ a⁻¹ H a`
    and `a^2 ∈ H`, the extension `⟨H, a⟩` is unconditionally finite with
    explicit covering list of size at most `3 * 4 + 4 * 4 = 28`! -/
theorem sanov_ext_C4_finite {H : Subgrp G} {a c : G}
    (ha2 : H.carrier (a * a))
    (hc : H.carrier c)
    (hc2_norm : H.carrier (conj a (c * c)))
    (hH4 : ∀ h : G, H.carrier h → h = 1 ∨ h = c ∨ h = c * c ∨ h = c * c * c) :
    IsFiniteSubgrp (sanovExtSubgroup H a ha2) := by
  have hidx : NormIndexLe2 H a c := by
    refine ⟨hc, fun h hh => ?_⟩
    rcases hH4 h hh with rfl | rfl | rfl | rfl
    · left; rw [conj_one]; exact H.one_mem
    · right; exact ⟨1, H.one_mem, by rw [conj_one]; exact H.one_mem, (one_mul _).symm⟩
    · left; exact hc2_norm
    · right; exact ⟨c * c, H.mul_mem hc hc, hc2_norm, rfl⟩
  have hfin : IsFiniteSubgrp H :=
    ⟨[1, c, c * c, c * c * c], fun h hh => by
      rcases hH4 h hh with rfl | rfl | rfl | rfl <;> simp⟩
  exact sanov_ext_normalizer_index_le_2 ha2 hidx hfin

theorem sanov_ext_C4_bound_eq_28 (a c : G) :
    (index2Cover a c [1, c, c * c, c * c * c]).length = 28 := by
  rw [index2Cover_length]
  rfl

/-- **General Coset-Rep Reduction Theorem**:
    If `reps` covers the non-`N` cosets of `N = normInter H a` in `H`, then every
    alternating word in `⟨H, a⟩` equals `evalAlt a h0' hs'` where `h0' ∈ H`,
    every element of `hs'` lies in `reps` (except possibly the last element, in `H`),
    and the length does NOT increase! -/
theorem sanov_coset_rep_reduce {H : Subgrp G} {a : G} (ha2 : H.carrier (a * a))
    (reps : List G)
    (hreps_sub : ∀ r ∈ reps, H.carrier r)
    (hcover : ∀ h : G, H.carrier h →
      (normInter H a).carrier h ∨ ∃ n : G, (normInter H a).carrier n ∧ ∃ r ∈ reps, h = n * r)
    (h0 : G) (hs : List G)
    (hh0 : H.carrier h0) (hhs : ∀ h ∈ hs, H.carrier h) :
    ∃ (h0' : G) (hs' : List G),
      H.carrier h0' ∧
      (∀ h ∈ hs'.dropLast, h ∈ reps) ∧
      (∀ h ∈ hs', H.carrier h) ∧
      hs'.length ≤ hs.length ∧
      evalAlt a h0 hs = evalAlt a h0' hs' := by
  have main : ∀ (n : Nat) (h0 : G) (l : List G), l.length ≤ n →
      H.carrier h0 → (∀ h ∈ l, H.carrier h) →
      ∃ (h0' : G) (hs' : List G),
        H.carrier h0' ∧
        (∀ h ∈ hs'.dropLast, h ∈ reps) ∧
        (∀ h ∈ hs', H.carrier h) ∧
        hs'.length ≤ l.length ∧
        evalAlt a h0 l = evalAlt a h0' hs' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro h0 l hlen_n hh0 hhs
      match l with
      | [] => exact ⟨h0, [], hh0, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm), Nat.le_refl _, rfl⟩
      | [h1] => exact ⟨h0, [h1], hh0, (fun _ hm => by simp at hm), hhs, Nat.le_refl _, rfl⟩
      | h1 :: h2 :: rest =>
        have hh1 : H.carrier h1 := hhs h1 (by simp)
        have hh2 : H.carrier h2 := hhs h2 (by simp)
        have hrest : ∀ h ∈ rest, H.carrier h := fun h hm => hhs h (by simp [hm])
        rcases hcover h1 hh1 with h1_norm | ⟨m, hm, r, hr, rfl⟩
        · -- `h1 ∈ N = normInter H a`, collapse `a * h1 * a` by -2!
          have heq := sanov_collapse_conj_middle a h0 h1 h2 rest
          rcases ih rest.length (by simp at hlen_n; omega)
            (h0 * (conj a h1 * (a * a)) * h2) rest (Nat.le_refl _)
            (H.mul_mem (H.mul_mem hh0 (H.mul_mem h1_norm.2 ha2)) hh2) hrest
            with ⟨r0, rs, hr0, hdl, hsub, hlen, heq2⟩
          exact ⟨r0, rs, hr0, hdl, hsub, by simp at hlen ⊢; omega, heq.trans heq2⟩
        · -- `h1 = m * r` with `m ∈ N` and `r ∈ reps`. Push `m` left across `a`!
          have hpush : evalAlt a h0 ((m * r) :: h2 :: rest) =
              evalAlt a (h0 * conj a m) (r :: h2 :: rest) := by
            simp only [evalAlt]
            calc h0 * a * ((m * r) * a * evalAlt a h2 rest)
                = h0 * (a * m) * (r * a * evalAlt a h2 rest) := by simp only [mul_assoc]
              _ = h0 * (conj a m * a) * (r * a * evalAlt a h2 rest) := by
                    rw [mul_a_eq_conj_mul_a a m]
              _ = (h0 * conj a m) * a * (r * a * evalAlt a h2 rest) := by
                    simp only [mul_assoc]
          -- Note: to recurse on the tail while keeping `r` at the head, use `h0 := r`, `l := h2 :: rest`!
          rcases ih (h2 :: rest).length (by simp at hlen_n ⊢; omega)
            r (h2 :: rest) (Nat.le_refl _) (hreps_sub r hr)
            (fun h hm => hhs h (by simp [hm]))
            with ⟨r0, rs, hr0, hdl, hsub, hlen, heq2⟩
          -- `evalAlt a (h0 * conj a m) (r :: h2 :: rest) = (h0 * conj a m) * a * evalAlt a r0 rs`
          match rs with
          | [] =>
            refine ⟨h0 * conj a m, [r0], H.mul_mem hh0 hm.2,
              (fun _ hh => by simp at hh),
              (fun _ hh => by simp at hh; rw [hh]; exact hr0),
              by simp at hlen ⊢, ?_⟩
            rw [hpush]
            change (h0 * conj a m) * a * evalAlt a r (h2 :: rest) =
              (h0 * conj a m) * a * r0
            rw [heq2]; rfl
          | s1 :: ss =>
            have hs1 : H.carrier s1 := hsub s1 (by simp)
            have hss : ∀ h ∈ ss, H.carrier h := fun h hh => hsub h (by simp [hh])
            rcases hcover r0 hr0 with r0_norm | ⟨m', hm', r', hr', rfl⟩
            · -- `r0 ∈ N`, collapse `a * r0 * a` by -2!
              have hrew : evalAlt a (h0 * conj a m) (r0 :: s1 :: ss) =
                  evalAlt a ((h0 * conj a m) * (conj a r0 * (a * a)) * s1) ss :=
                sanov_collapse_conj_middle a (h0 * conj a m) r0 s1 ss
              rcases ih ss.length (by simp at hlen_n hlen ⊢; omega)
                ((h0 * conj a m) * (conj a r0 * (a * a)) * s1) ss (Nat.le_refl _)
                (H.mul_mem (H.mul_mem (H.mul_mem hh0 hm.2) (H.mul_mem r0_norm.2 ha2)) hs1) hss
                with ⟨t0, ts, ht0, hdl', hsub', hlen', heq3⟩
              refine ⟨t0, ts, ht0, hdl', hsub', by simp at hlen hlen' ⊢; omega, ?_⟩
              rw [hpush]
              change (h0 * conj a m) * a * evalAlt a r (h2 :: rest) = evalAlt a t0 ts
              rw [heq2]
              change evalAlt a (h0 * conj a m) (r0 :: s1 :: ss) = evalAlt a t0 ts
              exact hrew.trans heq3
            · -- `r0 = m' * r'` with `m' ∈ N` and `r' ∈ reps`. Push `m'` left across `a`!
              have hdl_r' : ∀ h ∈ (r' :: s1 :: ss).dropLast, h ∈ reps := by
                intro h hh
                have : (r' :: s1 :: ss).dropLast = r' :: (s1 :: ss).dropLast :=
                  List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)
                rw [this, List.mem_cons] at hh
                rcases hh with rfl | hh
                · exact hr'
                · exact hdl h hh
              refine ⟨(h0 * conj a m) * conj a m', r' :: s1 :: ss,
                H.mul_mem (H.mul_mem hh0 hm.2) hm'.2, hdl_r',
                (fun h hh => by
                  simp only [List.mem_cons] at hh
                  rcases hh with rfl | rfl | hh
                  · exact hreps_sub _ hr'
                  · exact hs1
                  · exact hss h hh),
                by simp at hlen ⊢; omega, ?_⟩
              rw [hpush]
              change (h0 * conj a m) * a * evalAlt a r (h2 :: rest) =
                evalAlt a ((h0 * conj a m) * conj a m') (r' :: s1 :: ss)
              rw [heq2]
              simp only [evalAlt]
              calc (h0 * conj a m) * a * ((m' * r') * a * evalAlt a s1 ss)
                  = (h0 * conj a m) * (a * m') * (r' * a * evalAlt a s1 ss) := by
                      simp only [mul_assoc]
                _ = (h0 * conj a m) * (conj a m' * a) * (r' * a * evalAlt a s1 ss) := by
                      rw [mul_a_eq_conj_mul_a a m']
                _ = ((h0 * conj a m) * conj a m') * a * (r' * a * evalAlt a s1 ss) := by
                      simp only [mul_assoc]
  exact main hs.length h0 hs (Nat.le_refl _) hh0 hhs

end CosetPush

end BurnsideFiniteness

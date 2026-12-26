/-
  SanovSubgrpChain.lean - Complete 2m-step Sanov generator-chain reduction:
  proves that Sanov's single extension lemma (⟨H, a⟩ finite whenever H is finite
  and a^2 ∈ H) IMPLIES full end-to-end finiteness of B(m,4) for every m : Nat!

  Pure Lean 4.37.0 kernel-verified (no Mathlib, zero sorry, zero native_decide).
-/
import CoreGroup
import Exp4
import SanovStep
import SanovNormalForm
import SanovAltWords
import SanovExtension

namespace BurnsideFiniteness

section SubgrpChain
variable {G : Type u} [Exp4Group G]

/-- A subgroup `H` is finite if its carrier is contained in a finite `List G`. -/
def IsFiniteSubgrp (H : Subgrp G) : Prop :=
  ∃ L : List G, ∀ x : G, H.carrier x → x ∈ L

/-- The trivial subgroup `{1}`. -/
def trivialSubgrp (G : Type u) [Exp4Group G] : Subgrp G where
  carrier x := x = 1
  one_mem := rfl
  mul_mem ha hb := by rw [ha, hb, one_mul]
  inv_mem ha := by rw [ha, inv_one]

theorem isFiniteSubgrp_trivial : IsFiniteSubgrp (trivialSubgrp G) :=
  ⟨[1], fun x hx => by change x = 1 at hx; simp [hx]⟩

/-- Monotonicity: `H ≤ sanovExtSubgroup H a ha2`. -/
theorem mem_sanovExtSubgroup_of_mem {H : Subgrp G} {a : G} (ha2 : H.carrier (a * a))
    {x : G} (hx : H.carrier x) :
    (sanovExtSubgroup H a ha2).carrier x :=
  inExtGen_of_mem hx

/-- Membership of the added generator `a` in `sanovExtSubgroup H a ha2`. -/
theorem a_mem_sanovExtSubgroup {H : Subgrp G} {a : G} (ha2 : H.carrier (a * a)) :
    (sanovExtSubgroup H a ha2).carrier a :=
  inExtGen_a

/-- **Sanov's Single Remaining Extension Principle**:
    In an exponent-4 group `G`, whenever `H` is a finite subgroup and `a^2 ∈ H`,
    the extension subgroup `⟨H, a⟩ = sanovExtSubgroup H a ha2` is finite. -/
def SanovExtPrinciple (G : Type u) [Exp4Group G] : Prop :=
  ∀ (H : Subgrp G) (a : G) (ha2 : H.carrier (a * a)),
    IsFiniteSubgrp H → IsFiniteSubgrp (sanovExtSubgroup H a ha2)

/-- Unconditional base case 1: extending `{1}` by any `a` with `a^2 = 1` gives `|⟨a⟩| ≤ 2`. -/
theorem sanov_ext_trivial_finite (a : G) (ha2 : (trivialSubgrp G).carrier (a * a)) :
    IsFiniteSubgrp (sanovExtSubgroup (trivialSubgrp G) a ha2) := by
  refine ⟨[1, a], ?_⟩
  intro x hx
  have hnorm : normalizes (trivialSubgrp G) a := by
    intro h hh
    change conj a h = 1
    change h = 1 at hh
    rw [hh, conj_one]
  have hmem := sanov_normalized_finite_bound ha2 hnorm [1]
    (fun y hy => by simp [show y = 1 from hy]) x hx
  simpa [one_mul] using hmem

/-- Unconditional base case 2: extending ANY subgroup `H` of order `≤ 2`
    by ANY `a` with `a^2 ∈ H` gives `|⟨H, a⟩| ≤ 8` (covers both `D_8` and `Q_8`!). -/
theorem sanov_ext_order_le_2_finite {H : Subgrp G} {a h : G}
    (ha2 : H.carrier (a * a))
    (hH2 : ∀ x : G, H.carrier x → x = 1 ∨ x = h)
    (hh : H.carrier h) :
    IsFiniteSubgrp (sanovExtSubgroup H a ha2) :=
  ⟨ext2Cover a h, fun x hx => sanov_ext_of_order_le_2 ha2 hH2 hh x hx⟩

/-- Unconditional normalized case: extending ANY finite subgroup `H` by ANY `a`
    that normalizes `H` with `a^2 ∈ H` gives `|⟨H, a⟩| ≤ 2 * |H|`. -/
theorem sanov_ext_normalized_finite {H : Subgrp G} {a : G}
    (ha2 : H.carrier (a * a)) (hnorm : normalizes H a) (hfin : IsFiniteSubgrp H) :
    IsFiniteSubgrp (sanovExtSubgroup H a ha2) := by
  rcases hfin with ⟨elems, hcover⟩
  exact ⟨elems ++ elems.map (· * a),
    fun x hx => sanov_normalized_finite_bound ha2 hnorm elems hcover x hx⟩

/-- **Double-Step Extension (works for ANY `g : G` without assuming `g^2 ∈ H`!)**:
    Because `(g^2)^2 = g^4 = 1 ∈ H`, we first adjoin `g^2` (Sanov step 1) and then
    adjoin `g` (Sanov step 2). Thus `⟨H, g^2, g⟩` is finite and contains both `H` and `g`! -/
theorem sanov_add_any_generator (hExt : SanovExtPrinciple G)
    (H : Subgrp G) (g : G) (hfin : IsFiniteSubgrp H) :
    ∃ K : Subgrp G,
      IsFiniteSubgrp K ∧
      (∀ x : G, H.carrier x → K.carrier x) ∧
      K.carrier g := by
  have hg4 : H.carrier ((g * g) * (g * g)) := by
    rw [exp4_sq_sq g]
    exact H.one_mem
  let H1 : Subgrp G := sanovExtSubgroup H (g * g) hg4
  have hfin1 : IsFiniteSubgrp H1 := hExt H (g * g) hg4 hfin
  have hg2_in_H1 : H1.carrier (g * g) := a_mem_sanovExtSubgroup hg4
  let H2 : Subgrp G := sanovExtSubgroup H1 g hg2_in_H1
  have hfin2 : IsFiniteSubgrp H2 := hExt H1 g hg2_in_H1 hfin1
  refine ⟨H2, hfin2, ?_, a_mem_sanovExtSubgroup hg2_in_H1⟩
  intro x hx
  exact mem_sanovExtSubgroup_of_mem hg2_in_H1 (mem_sanovExtSubgroup_of_mem hg4 hx)

/-- Inductive closure: any finite list of generators lies inside a single finite subgroup
    assuming `SanovExtPrinciple G`. -/
theorem sanov_exists_finite_subgrp_containing (hExt : SanovExtPrinciple G)
    (gens : List G) :
    ∃ K : Subgrp G, IsFiniteSubgrp K ∧ ∀ g ∈ gens, K.carrier g := by
  induction gens with
  | nil =>
    exact ⟨trivialSubgrp G, isFiniteSubgrp_trivial, fun _ hm => nomatch hm⟩
  | cons g gs ih =>
    rcases ih with ⟨H, hfin, hmem⟩
    rcases sanov_add_any_generator hExt H g hfin with ⟨K, hKfin, hHK, hgK⟩
    refine ⟨K, hKfin, ?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hgK
    · exact hHK x (hmem x hx)

/-- **Full End-to-End Conditional Sanov Theorem `B(m,4)` Finiteness**:
    Assuming `SanovExtPrinciple G`, for EVERY finite list of generators `gens : List G`
    (of any length `m : Nat`), there exists a finite list `L : List G` containing
    EVERY word `evalGenList4 gens w` generated by `gens`! -/
theorem sanov_B_m_4_finite_of_ext (hExt : SanovExtPrinciple G) (gens : List G) :
    ∃ L : List G, ∀ w : List (Fin gens.length), evalGenList4 gens w ∈ L := by
  rcases sanov_exists_finite_subgrp_containing hExt gens with ⟨K, ⟨L, hL⟩, hgens⟩
  refine ⟨L, fun w => hL _ ?_⟩
  induction w with
  | nil =>
    change K.carrier 1
    exact K.one_mem
  | cons i ws ih =>
    change K.carrier (gens.get i * evalGenList4 gens ws)
    exact K.mul_mem (hgens (gens.get i) (List.get_mem gens i)) ih

/-- Same theorem for the full generated subgroup (including inverses!). -/
inductive InGenSubgrp (gens : List G) : G → Prop
  | gen {g : G} : g ∈ gens → InGenSubgrp gens g
  | one : InGenSubgrp gens 1
  | mul {a b : G} : InGenSubgrp gens a → InGenSubgrp gens b → InGenSubgrp gens (a * b)
  | inv {a : G} : InGenSubgrp gens a → InGenSubgrp gens a⁻¹

theorem sanov_B_m_4_subgrp_finite_of_ext (hExt : SanovExtPrinciple G) (gens : List G) :
    ∃ L : List G, ∀ x : G, InGenSubgrp gens x → x ∈ L := by
  rcases sanov_exists_finite_subgrp_containing hExt gens with ⟨K, ⟨L, hL⟩, hgens⟩
  refine ⟨L, fun x hx => hL x ?_⟩
  induction hx with
  | gen hg => exact hgens _ hg
  | one => exact K.one_mem
  | mul _ _ iha ihb => exact K.mul_mem iha ihb
  | inv _ iha => exact K.inv_mem iha

end SubgrpChain

end BurnsideFiniteness

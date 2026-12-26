/-
  Quotient.lean - Quotient groups `G / N` for a `NormalSubgrp` in pure Lean 4.37.0
  (no Mathlib, zero sorry, zero native_decide, zero custom axioms).

  Key theorems:
    - `quotSetoid N`: right-coset equivalence relation `N.carrier (a * b⁻¹)`.
    - `QuotGroup N`: quotient type `Quotient (quotSetoid N)` with `MyGroup` instance.
    - `mkQuot N` and `quotHom N`: canonical projection `GroupHom G (QuotGroup N)`.
    - `quotHom_surj`, `quotHom_ker_iff`, `quot_gpow_eq`.
    - `InGen_map`: pushforward of generating sets along a `GroupHom`.
    - `rightTransversalOfQuotCover`: converts any finite covering list of `QuotGroup N`
      (containing `1`) into a `RightTransversal N` with `reps.length = qList.length`.
    - `quotCoverOfRightTransversal`: converts any `RightTransversal N` into a finite
      covering list of `QuotGroup N` with `length = rt.reps.length`.
-/
import CoreGroup
import Schreier
import ExtFinite

namespace BurnsideExp6
open BurnsideFiniteness

section QuotientGroup
variable {G : Type u} [MyGroup G]

/-- Right-coset equivalence relation modulo a normal subgroup `N`:
    `a ~ b ↔ a * b⁻¹ ∈ N`. -/
def quotSetoid (N : NormalSubgrp G) : Setoid G where
  r a b := N.carrier (a * b⁻¹)
  iseqv := {
    refl := by
      intro a
      rw [mul_right_inv]
      exact N.one_mem
    symm := by
      intro a b hab
      have h := N.inv_mem hab
      rw [mul_inv_rev, inv_inv] at h
      exact h
    trans := by
      intro a b c hab hbc
      have h := N.mul_mem hab hbc
      have heq : (a * b⁻¹) * (b * c⁻¹) = a * c⁻¹ := by
        simp only [mul_assoc]
        rw [← mul_assoc b⁻¹ b c⁻¹, mul_left_inv, one_mul]
      rw [heq] at h
      exact h
  }

/-- Quotient group `G / N`. -/
def QuotGroup (N : NormalSubgrp G) : Type u :=
  Quotient (quotSetoid N)

/-- Canonical projection `G → G / N`. -/
def mkQuot (N : NormalSubgrp G) (g : G) : QuotGroup N :=
  Quotient.mk (quotSetoid N) g

theorem mkQuot_eq_iff (N : NormalSubgrp G) {a b : G} :
    mkQuot N a = mkQuot N b ↔ N.carrier (a * b⁻¹) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := quotSetoid N) h⟩

theorem quot_mul_resp (N : NormalSubgrp G) {a₁ a₂ b₁ b₂ : G}
    (ha : N.carrier (a₁ * a₂⁻¹)) (hb : N.carrier (b₁ * b₂⁻¹)) :
    N.carrier ((a₁ * b₁) * (a₂ * b₂)⁻¹) := by
  have hconj : N.carrier (conj a₂ (b₁ * b₂⁻¹)) := N.conj_mem_normal a₂ hb
  have hprod : N.carrier ((a₁ * a₂⁻¹) * conj a₂ (b₁ * b₂⁻¹)) := N.mul_mem ha hconj
  have heq : (a₁ * a₂⁻¹) * conj a₂ (b₁ * b₂⁻¹) = (a₁ * b₁) * (a₂ * b₂)⁻¹ := by
    unfold conj
    simp only [mul_inv_rev, mul_assoc]
    rw [← mul_assoc a₂⁻¹ a₂, mul_left_inv, one_mul]
  rw [heq] at hprod
  exact hprod

theorem quot_inv_resp (N : NormalSubgrp G) {a b : G}
    (hab : N.carrier (a * b⁻¹)) :
    N.carrier (a⁻¹ * (b⁻¹)⁻¹) := by
  have h1 : N.carrier (conj b⁻¹ (a * b⁻¹)) := N.conj_mem_normal b⁻¹ hab
  have h2 : N.carrier (conj b⁻¹ (a * b⁻¹))⁻¹ := N.inv_mem h1
  have heq : (conj b⁻¹ (a * b⁻¹))⁻¹ = a⁻¹ * (b⁻¹)⁻¹ := by
    unfold conj
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [← mul_assoc b⁻¹ b (a⁻¹ * b), mul_left_inv, one_mul]
  rw [heq] at h2
  exact h2

/-- `MyGroup` instance on the quotient group `G / N`. -/
@[instance_reducible]
def quotMyGroup (N : NormalSubgrp G) : MyGroup (QuotGroup N) where
  mul := Quotient.lift₂ (fun a b => mkQuot N (a * b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    exact Quotient.sound (quot_mul_resp N ha hb))
  one := mkQuot N 1
  inv := Quotient.lift (fun a => mkQuot N a⁻¹) (by
    intro a b hab
    exact Quotient.sound (quot_inv_resp N hab))
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    intro x y z
    exact congrArg (mkQuot N) (mul_assoc x y z)
  one_mul a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact congrArg (mkQuot N) (one_mul x)
  mul_one a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact congrArg (mkQuot N) (mul_one x)
  mul_left_inv a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact congrArg (mkQuot N) (mul_left_inv x)

attribute [local instance] quotMyGroup

theorem mkQuot_one (N : NormalSubgrp G) : mkQuot N 1 = (1 : QuotGroup N) := rfl

theorem mkQuot_mul (N : NormalSubgrp G) (a b : G) :
    mkQuot N (a * b) = mkQuot N a * mkQuot N b := rfl

theorem mkQuot_inv (N : NormalSubgrp G) (a : G) :
    mkQuot N a⁻¹ = (mkQuot N a)⁻¹ := rfl

theorem quot_gpow_eq (N : NormalSubgrp G) (a : G) (n : Nat) :
    gpow (mkQuot N a) n = mkQuot N (gpow a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gpow, ih, ← mkQuot_mul, ← gpow]

/-- Canonical quotient group homomorphism `G → G / N`. -/
def quotHom (N : NormalSubgrp G) : GroupHom G (QuotGroup N) where
  toFun := mkQuot N
  map_one := rfl
  map_mul _ _ := rfl

theorem quotHom_surj (N : NormalSubgrp G) (q : QuotGroup N) :
    ∃ g : G, (quotHom N).toFun g = q :=
  Quotient.exists_rep q

theorem quotHom_ker_iff (N : NormalSubgrp G) (x : G) :
    (quotHom N).toFun x = 1 ↔ N.carrier x := by
  change mkQuot N x = mkQuot N 1 ↔ N.carrier x
  rw [mkQuot_eq_iff, inv_one, mul_one]

/-- Pushforward of `InGen` along any `GroupHom`. -/
theorem InGen_map {Q : Type v} [MyGroup Q] (φ : GroupHom G Q) (gens : List G)
    {x : G} (hx : InGen gens x) : InGen (gens.map φ.toFun) (φ.toFun x) := by
  induction hx with
  | one =>
    rw [φ.map_one]
    exact InGen.one
  | gen h => exact InGen.gen (List.mem_map.mpr ⟨_, h, rfl⟩)
  | inv h =>
    rw [φ.map_inv]
    exact InGen.inv (List.mem_map.mpr ⟨_, h, rfl⟩)
  | mul _ _ ihx ihy =>
    rw [φ.map_mul]
    exact InGen.mul ihx ihy

/-- If `gens` generates `G`, then `gens.map (mkQuot N)` generates `G / N`. -/
theorem quot_gen_of_gen (N : NormalSubgrp G) (gens : List G)
    (hgen : ∀ g : G, InGen gens g) (q : QuotGroup N) :
    InGen (gens.map (mkQuot N)) q := by
  rcases quotHom_surj N q with ⟨g, rfl⟩
  exact InGen_map (quotHom N) gens (hgen g)

/-- Canonical coset representative selector `G / N → G` sending `1 ↦ 1`. -/
noncomputable def pickQuotRep (N : NormalSubgrp G) (q : QuotGroup N) : G :=
  letI := Classical.propDecidable
  if q = 1 then 1 else Classical.choose (Quotient.exists_rep q)

theorem mkQuot_pickQuotRep (N : NormalSubgrp G) (q : QuotGroup N) :
    mkQuot N (pickQuotRep N q) = q := by
  unfold pickQuotRep
  by_cases hq : q = 1
  · simp only [hq, ite_true]
    rfl
  · simp only [hq, ite_false]
    exact Classical.choose_spec (Quotient.exists_rep q)

theorem pickQuotRep_one (N : NormalSubgrp G) : pickQuotRep N 1 = 1 := by
  unfold pickQuotRep
  simp

/-- **Quotient Cover → Right Transversal**:
    Any finite covering list `qList` of `QuotGroup N` containing `1` induces a
    `RightTransversal N.toSubgrp` of the exact same length `qList.length`. -/
noncomputable def rightTransversalOfQuotCover (N : NormalSubgrp G)
    (qList : List (QuotGroup N))
    (h1 : (1 : QuotGroup N) ∈ qList)
    (hcov : ∀ q : QuotGroup N, q ∈ qList) :
    RightTransversal N.toSubgrp where
  reps := qList.map (pickQuotRep N)
  rep g := pickQuotRep N (mkQuot N g)
  one_mem := by
    have : pickQuotRep N 1 ∈ qList.map (pickQuotRep N) :=
      List.mem_map.mpr ⟨1, h1, rfl⟩
    rw [pickQuotRep_one] at this
    exact this
  rep_mem g := List.mem_map.mpr ⟨mkQuot N g, hcov (mkQuot N g), rfl⟩
  rep_one := by
    change pickQuotRep N 1 = 1
    exact pickQuotRep_one N
  rep_coset g := by
    have heq : mkQuot N g = mkQuot N (pickQuotRep N (mkQuot N g)) :=
      (mkQuot_pickQuotRep N (mkQuot N g)).symm
    exact (mkQuot_eq_iff N).mp heq
  rep_idem t ht := by
    rcases List.mem_map.mp ht with ⟨q, _, rfl⟩
    rw [mkQuot_pickQuotRep]
  rep_inv g₁ g₂ hcos := by
    have heq : mkQuot N g₁ = mkQuot N g₂ := (mkQuot_eq_iff N).mpr hcos
    rw [heq]

theorem rightTransversalOfQuotCover_length (N : NormalSubgrp G)
    (qList : List (QuotGroup N))
    (h1 : (1 : QuotGroup N) ∈ qList)
    (hcov : ∀ q : QuotGroup N, q ∈ qList) :
    (rightTransversalOfQuotCover N qList h1 hcov).reps.length = qList.length :=
  List.length_map _

/-- **Right Transversal → Quotient Cover**:
    Any `RightTransversal N.toSubgrp` projects to a finite covering list of `QuotGroup N`
    of the exact same length `rt.reps.length` containing `1`. -/
def quotCoverOfRightTransversal (N : NormalSubgrp G) (rt : RightTransversal N.toSubgrp) :
    List (QuotGroup N) :=
  rt.reps.map (mkQuot N)

theorem quotCoverOfRightTransversal_length (N : NormalSubgrp G) (rt : RightTransversal N.toSubgrp) :
    (quotCoverOfRightTransversal N rt).length = rt.reps.length :=
  List.length_map _

theorem quotCoverOfRightTransversal_one_mem (N : NormalSubgrp G) (rt : RightTransversal N.toSubgrp) :
    (1 : QuotGroup N) ∈ quotCoverOfRightTransversal N rt :=
  List.mem_map.mpr ⟨1, rt.one_mem, rfl⟩

theorem quotCoverOfRightTransversal_mem (N : NormalSubgrp G) (rt : RightTransversal N.toSubgrp)
    (q : QuotGroup N) : q ∈ quotCoverOfRightTransversal N rt := by
  rcases quotHom_surj N q with ⟨g, rfl⟩
  have hcos : N.carrier (g * (rt.rep g)⁻¹) := rt.rep_coset g
  have heq : mkQuot N (rt.rep g) = mkQuot N g := ((mkQuot_eq_iff N).mpr hcos).symm
  exact List.mem_map.mpr ⟨rt.rep g, rt.rep_mem g, heq⟩

end QuotientGroup

end BurnsideExp6

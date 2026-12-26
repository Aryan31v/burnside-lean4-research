/-
  O3AndSeries.lean - Maximal normal 3-subgroup `O3(G)`, dual `O2`/`O3`
  commutator and quotient theorems, extension exponent lemmas, and
  Hall-style `{2,3}`-series finiteness induction for `Exp6Group` in
  pure Lean 4.37.0.
  (No Mathlib, zero sorry, zero native_decide, zero custom axioms.)

  Key theorems:
    - `exp6_ext_exp2_exp2`: `N` exp 2 and `G/N` exp 2 → `G` exp 2.
    - `exp6_ext_exp3_exp3`: `N` exp 3 and `G/N` exp 3 → `G` exp 3.
    - `O3`: largest normal `3`-subgroup of any `Exp6Group`.
    - `O3_exp3`, `O3_le_of_normal3`, `O2_le_of_normal2`.
    - `O3_class3`: `O3(G)` is nilpotent of class ≤ 3 (`γ_4(O3(G)) = {1}`).
    - `O2_inter_O3_trivial`, `O2_O3_comm_eq_one`.
    - `O2_quot_O2_trivial`: `O2(G / O2(G)) = {1}`.
    - `O3_quot_O3_trivial`: `O3(G / O3(G)) = {1}`.
    - `O2_maps_to_O2_quot_O3`, `O3_maps_to_O3_quot_O2`.
    - `exp6_finite_of_quot_O2_O3_finite`: subdirect bound from `G/O2` and `G/O3`.
    - `exp6_finite_of_normal_exp2_quot_finite`,
      `exp6_finite_of_normal_exp3_quot_finite`,
      `exp6_finite_of_normal_metabelian_quot_finite`.
    - `HasExp23Series` and `exp6_finite_of_exp23_series`:
      unconditional finiteness of any finitely generated `Exp6Group` admitting
      a finite normal series with factors of exponent 2 or exponent 3.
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

namespace BurnsideExp6
open BurnsideFiniteness

/-! ## Exponent-6 Extension Lemmas for `2`-Groups and `3`-Groups -/
section ExpExt
variable {G : Type u} [Exp6Group G]

/-- Helper: `gpow (gpow x a) b = gpow x (a * b)`. -/
theorem gpow_mul_exp (x : G) (a b : Nat) : gpow (gpow x a) b = gpow x (a * b) := by
  induction b with
  | zero => simp [gpow]
  | succ b ih =>
    rw [gpow, ih, ← gpow_add, Nat.mul_succ, Nat.add_comm]

/-- **Exponent-2 Extension in `Exp6Group`**:
    If `x^2 ∈ N` and `N` has exponent 2, then `x^2 = 1`!
    (Proof: `x^4 = (x^2)^2 = 1` and `x^6 = 1`, so `x^2 = x^6 * (x^4)⁻¹ = 1`.) -/
theorem exp6_sq_eq_one_of_normal2 (N : NormalSubgrp G)
    (h2 : ∀ z : G, N.carrier z → z * z = 1)
    {x : G} (hx : N.carrier (x * x)) : x * x = 1 := by
  have h4 : gpow x 4 = 1 := by
    have hsq : (x * x) * (x * x) = 1 := h2 _ hx
    have hpow : gpow x 4 = (x * x) * (x * x) := by
      simp only [gpow, mul_one, mul_assoc]
    rw [hpow, hsq]
  have h6 : gpow x 6 = 1 := exp6_gpow_six x
  have hsplit : gpow x 6 = gpow x 4 * (x * x) := by
    simp only [gpow, mul_one, mul_assoc]
  rw [h4, one_mul] at hsplit
  rw [← hsplit, h6]

/-- **Exponent-3 Extension in `Exp6Group`**:
    If `x^3 ∈ N` and `N` has exponent 3, then `x^3 = 1`!
    (Proof: `x^9 = (x^3)^3 = 1` and `x^6 = 1`, so `x^3 = x^9 * (x^6)⁻¹ = 1`.) -/
theorem exp6_cube_eq_one_of_normal3 (N : NormalSubgrp G)
    (h3 : ∀ z : G, N.carrier z → gpow z 3 = 1)
    {x : G} (hx : N.carrier (gpow x 3)) : gpow x 3 = 1 := by
  have h9 : gpow x 9 = 1 := by
    have hc : gpow (gpow x 3) 3 = 1 := h3 _ hx
    rw [gpow_mul_exp] at hc
    exact hc
  have h6 : gpow x 6 = 1 := exp6_gpow_six x
  have hsplit : gpow x 9 = gpow x 6 * gpow x 3 := by
    rw [← gpow_add]
  rw [h6, one_mul] at hsplit
  rw [← hsplit, h9]

/-- Product of two normal `3`-subgroups in an `Exp6Group` is a normal `3`-subgroup! -/
theorem exp6_normal3_mul_exp3 (N₁ N₂ : NormalSubgrp G)
    (h1 : ∀ z : G, N₁.carrier z → gpow z 3 = 1)
    (h2 : ∀ z : G, N₂.carrier z → gpow z 3 = 1)
    {x y : G} (hx : N₁.carrier x) (hy : N₂.carrier y) :
    gpow (x * y) 3 = 1 := by
  letI := quotMyGroup N₁
  have hqx : mkQuot N₁ x = (1 : QuotGroup N₁) := (quotHom_ker_iff N₁ x).mpr hx
  have hq3 : mkQuot N₁ (gpow (x * y) 3) = (1 : QuotGroup N₁) := by
    rw [← quot_gpow_eq, mkQuot_mul, hqx, one_mul, quot_gpow_eq, h2 y hy]
    rfl
  have hin : N₁.carrier (gpow (x * y) 3) := (quotHom_ker_iff N₁ _).mp hq3
  exact exp6_cube_eq_one_of_normal3 N₁ h1 hin

end ExpExt

/-! ## Maximal Normal `3`-Subgroup `O3(G)` and `O2`/`O3` Duality -/
section O3Core
variable {G : Type u} [Exp6Group G]

/-- The maximal normal `3`-subgroup `O3(G)`: elements belonging to some normal `3`-subgroup. -/
def O3 (G : Type u) [Exp6Group G] : NormalSubgrp G where
  carrier x := ∃ N : NormalSubgrp G, (∀ z : G, N.carrier z → gpow z 3 = 1) ∧ N.carrier x
  one_mem := ⟨{
    carrier := fun x => x = 1
    one_mem := rfl
    mul_mem := fun ha hb => by rw [ha, hb, one_mul]
    inv_mem := fun ha => by rw [ha, inv_one]
    conj_mem_normal := fun g _ hx => by rw [hx, conj_one]
  }, fun _ hz => by rw [hz, gpow_one_base], rfl⟩
  mul_mem := by
    intro a b ⟨N₁, h1, ha⟩ ⟨N₂, h2, hb⟩
    refine ⟨{
      carrier := fun z => ∃ x y : G, N₁.carrier x ∧ N₂.carrier y ∧ z = x * y
      one_mem := ⟨1, 1, N₁.one_mem, N₂.one_mem, (one_mul 1).symm⟩
      mul_mem := by
        intro u v ⟨x₁, y₁, hx₁, hy₁, hu⟩ ⟨x₂, y₂, hx₂, hy₂, hv⟩
        -- (x₁ * y₁) * (x₂ * y₂) = (x₁ * x₂) * (conj x₂⁻¹ y₁ * y₂)
        refine ⟨x₁ * x₂, conj x₂⁻¹ y₁ * y₂,
          N₁.mul_mem hx₁ hx₂, N₂.mul_mem (N₂.conj_mem_normal x₂⁻¹ hy₁) hy₂, ?_⟩
        rw [hu, hv]
        unfold conj
        simp only [inv_inv, mul_assoc]
        rw [← mul_assoc x₂ x₂⁻¹ (y₁ * (x₂ * y₂)), mul_right_inv, one_mul]
      inv_mem := by
        intro u ⟨x, y, hx, hy, hu⟩
        -- (x * y)⁻¹ = y⁻¹ * x⁻¹ = x⁻¹ * conj x y⁻¹
        refine ⟨x⁻¹, conj x y⁻¹, N₁.inv_mem hx, N₂.conj_mem_normal x (N₂.inv_mem hy), ?_⟩
        rw [hu, mul_inv_rev]
        unfold conj
        simp only [mul_assoc]
        rw [← mul_assoc x⁻¹ x (y⁻¹ * x⁻¹), mul_left_inv, one_mul]
      conj_mem_normal := by
        intro g u ⟨x, y, hx, hy, hu⟩
        refine ⟨conj g x, conj g y, N₁.conj_mem_normal g hx, N₂.conj_mem_normal g hy, ?_⟩
        rw [hu, conj_mul]
    }, ?_, ⟨a, b, ha, hb, rfl⟩⟩
    intro z ⟨x, y, hx, hy, hz⟩
    rw [hz]
    exact exp6_normal3_mul_exp3 N₁ N₂ h1 h2 hx hy
  inv_mem := by
    intro a ⟨N, hN, ha⟩
    exact ⟨N, hN, N.inv_mem ha⟩
  conj_mem_normal := by
    intro g a ⟨N, hN, ha⟩
    exact ⟨N, hN, N.conj_mem_normal g ha⟩

/-- Every element of `O3(G)` has order dividing 3. -/
theorem O3_exp3 (x : G) (hx : (O3 G).carrier x) : gpow x 3 = 1 := by
  rcases hx with ⟨N, hN, hxN⟩
  exact hN x hxN

/-- Every normal `2`-subgroup is contained in `O2(G)`. -/
theorem O2_le_of_normal2 (N : NormalSubgrp G)
    (h2 : ∀ x : G, N.carrier x → x * x = 1) {x : G} (hx : N.carrier x) :
    (O2 G).carrier x :=
  ⟨N, h2, hx⟩

/-- Every normal `3`-subgroup is contained in `O3(G)`. -/
theorem O3_le_of_normal3 (N : NormalSubgrp G)
    (h3 : ∀ x : G, N.carrier x → gpow x 3 = 1) {x : G} (hx : N.carrier x) :
    (O3 G).carrier x :=
  ⟨N, h3, hx⟩

/-- **`O3(G)` is nilpotent of class ≤ 3!**
    Every 4-fold commutator in `O3(G)` equals `1` (via Levi–van der Waerden `exp3_Q4_eq_one`). -/
theorem O3_class3 {x y z w : G}
    (hx : (O3 G).carrier x) (hy : (O3 G).carrier y)
    (hz : (O3 G).carrier z) (hw : (O3 G).carrier w) :
    comm (comm (comm x y) z) w = 1 := by
  letI : Exp3Group { a : G // (O3 G).carrier a } := subgrpExp3Group (O3 G).toSubgrp O3_exp3
  have h := exp3_Q4_eq_one (⟨x, hx⟩ : { a : G // (O3 G).carrier a })
    ⟨y, hy⟩ ⟨z, hz⟩ ⟨w, hw⟩
  exact congrArg Subtype.val h

/-- **`O2(G) ∩ O3(G) = {1}`!** -/
theorem O2_inter_O3_trivial {x : G} (hx2 : (O2 G).carrier x) (hx3 : (O3 G).carrier x) :
    x = 1 :=
  O2_inter_normal3_trivial (O3 G) O3_exp3 hx2 hx3

/-- **`O2(G)` and `O3(G)` centralize each other!**
    (Because `[x, y] ∈ O2(G) ∩ O3(G) = {1}`.) -/
theorem O2_O3_comm_eq_one {x y : G} (hx : (O2 G).carrier x) (hy : (O3 G).carrier y) :
    x * y = y * x := by
  have hcomm2 : (O2 G).carrier (comm x y) := by
    have hconj : (O2 G).carrier (conj y x⁻¹) := (O2 G).conj_mem_normal y ((O2 G).inv_mem hx)
    have hprod : (O2 G).carrier (x * conj y x⁻¹) := (O2 G).mul_mem hx hconj
    have heq : x * conj y x⁻¹ = comm x y := by
      unfold conj comm
      simp only [mul_assoc]
    rw [heq] at hprod
    exact hprod
  have hcomm3 : (O3 G).carrier (comm x y) := by
    have hconj : (O3 G).carrier (conj x y) := (O3 G).conj_mem_normal x hy
    have hprod : (O3 G).carrier (conj x y * y⁻¹) := (O3 G).mul_mem hconj ((O3 G).inv_mem hy)
    have heq : conj x y * y⁻¹ = comm x y := by
      unfold conj comm
      simp only [mul_assoc]
    rw [heq] at hprod
    exact hprod
  exact mul_comm_of_comm_eq_one (O2_inter_O3_trivial hcomm2 hcomm3)

/-! ### Behavior of `O2` and `O3` in Quotients -/

attribute [local instance] quotMyGroup

/-- `Exp6Group` instance on any quotient `G / N` of an `Exp6Group G`. -/
@[instance_reducible]
def quotExp6Group (N : NormalSubgrp G) : Exp6Group (QuotGroup N) where
  toMyGroup := quotMyGroup N
  six_eq_one q := by
    refine Quotient.inductionOn q ?_
    intro x
    change gpow (mkQuot N x) 6 = mkQuot N 1
    rw [quot_gpow_eq, exp6_gpow_six]

/-- Preimage of a normal subgroup of `G / N` is a normal subgroup of `G`. -/
def preimageNormalSubgrp (N : NormalSubgrp G) (K : NormalSubgrp (QuotGroup N)) :
    NormalSubgrp G where
  carrier g := K.carrier (mkQuot N g)
  one_mem := K.one_mem
  mul_mem ha hb := by
    change K.carrier (mkQuot N (_ * _))
    rw [mkQuot_mul]
    exact K.mul_mem ha hb
  inv_mem ha := by
    change K.carrier (mkQuot N _⁻¹)
    rw [mkQuot_inv]
    exact K.inv_mem ha
  conj_mem_normal g a ha := by
    change K.carrier (mkQuot N (conj g a))
    have hconj : mkQuot N (conj g a) = conj (mkQuot N g) (mkQuot N a) := by
      unfold conj
      rw [mkQuot_mul, mkQuot_mul, mkQuot_inv]
    rw [hconj]
    exact K.conj_mem_normal (mkQuot N g) ha

/-- **`O2(G / O2(G)) = {1}`!** -/
theorem O2_quot_O2_trivial (q : QuotGroup (O2 G))
    (hq : letI := quotExp6Group (O2 G); (O2 (QuotGroup (O2 G))).carrier q) :
    q = 1 := by
  letI := quotExp6Group (O2 G)
  rcases hq with ⟨K, hK2, hqK⟩
  let P : NormalSubgrp G := preimageNormalSubgrp (O2 G) K
  have hP2 : ∀ x : G, P.carrier x → x * x = 1 := by
    intro x hxP
    have hqx2 : mkQuot (O2 G) x * mkQuot (O2 G) x = (1 : QuotGroup (O2 G)) := hK2 _ hxP
    rw [← mkQuot_mul] at hqx2
    have hsq_in : (O2 G).carrier (x * x) := (quotHom_ker_iff (O2 G) _).mp hqx2
    exact exp6_sq_eq_one_of_normal2 (O2 G) O2_exp2 hsq_in
  refine Quotient.inductionOn q ?_ hqK
  intro x hxK
  have hxO2 : (O2 G).carrier x := O2_le_of_normal2 P hP2 hxK
  exact (quotHom_ker_iff (O2 G) x).mpr hxO2

/-- **`O3(G / O3(G)) = {1}`!** -/
theorem O3_quot_O3_trivial (q : QuotGroup (O3 G))
    (hq : letI := quotExp6Group (O3 G); (O3 (QuotGroup (O3 G))).carrier q) :
    q = 1 := by
  letI := quotExp6Group (O3 G)
  rcases hq with ⟨K, hK3, hqK⟩
  let P : NormalSubgrp G := preimageNormalSubgrp (O3 G) K
  have hP3 : ∀ x : G, P.carrier x → gpow x 3 = 1 := by
    intro x hxP
    have hqx3 : gpow (mkQuot (O3 G) x) 3 = (1 : QuotGroup (O3 G)) := hK3 _ hxP
    rw [quot_gpow_eq] at hqx3
    have hc_in : (O3 G).carrier (gpow x 3) := (quotHom_ker_iff (O3 G) _).mp hqx3
    exact exp6_cube_eq_one_of_normal3 (O3 G) O3_exp3 hc_in
  refine Quotient.inductionOn q ?_ hqK
  intro x hxK
  have hxO3 : (O3 G).carrier x := O3_le_of_normal3 P hP3 hxK
  exact (quotHom_ker_iff (O3 G) x).mpr hxO3

/-- Pushforward of a normal subgroup `M` of `G` into `G / N`. -/
def imageNormalSubgrp (N M : NormalSubgrp G) : NormalSubgrp (QuotGroup N) where
  carrier q := ∃ m : G, M.carrier m ∧ mkQuot N m = q
  one_mem := ⟨1, M.one_mem, rfl⟩
  mul_mem := by
    intro a b ⟨m₁, hm₁, hq₁⟩ ⟨m₂, hm₂, hq₂⟩
    refine ⟨m₁ * m₂, M.mul_mem hm₁ hm₂, ?_⟩
    rw [mkQuot_mul, hq₁, hq₂]
  inv_mem := by
    intro a ⟨m, hm, hq⟩
    refine ⟨m⁻¹, M.inv_mem hm, ?_⟩
    rw [mkQuot_inv, hq]
  conj_mem_normal := by
    intro g q ⟨m, hm, hq⟩
    refine Quotient.inductionOn g ?_
    intro x
    refine ⟨conj x m, M.conj_mem_normal x hm, ?_⟩
    change mkQuot N (conj x m) = conj (mkQuot N x) q
    rw [← hq]
    unfold conj
    rw [mkQuot_mul, mkQuot_mul, mkQuot_inv]

/-- `O2(G)` maps into `O2(G / O3(G))`. -/
theorem O2_maps_to_O2_quot_O3 {x : G} (hx : (O2 G).carrier x) :
    letI := quotExp6Group (O3 G)
    (O2 (QuotGroup (O3 G))).carrier (mkQuot (O3 G) x) := by
  letI := quotExp6Group (O3 G)
  refine ⟨imageNormalSubgrp (O3 G) (O2 G), ?_, ⟨x, hx, rfl⟩⟩
  intro q ⟨m, hm, hq⟩
  rw [← hq, ← mkQuot_mul, O2_exp2 m hm]
  rfl

/-- `O3(G)` maps into `O3(G / O2(G))`. -/
theorem O3_maps_to_O3_quot_O2 {x : G} (hx : (O3 G).carrier x) :
    letI := quotExp6Group (O2 G)
    (O3 (QuotGroup (O2 G))).carrier (mkQuot (O2 G) x) := by
  letI := quotExp6Group (O2 G)
  refine ⟨imageNormalSubgrp (O2 G) (O3 G), ?_, ⟨x, hx, rfl⟩⟩
  intro q ⟨m, hm, hq⟩
  rw [← hq, quot_gpow_eq, O3_exp3 m hm]
  rfl

/-- **Subdirect Finiteness from `G / O2(G)` and `G / O3(G)`**:
    If `G / O2(G)` and `G / O3(G)` are both finite, then `G` is unconditionally finite
    with cover length `|L₂| * |L₃|`! -/
theorem exp6_finite_of_quot_O2_O3_finite
    (L₂ : List (QuotGroup (O2 G))) (hL₂ : ∀ q : QuotGroup (O2 G), q ∈ L₂)
    (L₃ : List (QuotGroup (O3 G))) (hL₃ : ∀ q : QuotGroup (O3 G), q ∈ L₃) :
    ∃ L : List G, L.length = L₂.length * L₃.length ∧ ∀ g : G, g ∈ L :=
  subdirect_cover_bound (O2 G) (O3 G) (fun _ hx2 hx3 => O2_inter_O3_trivial hx2 hx3)
    L₂ hL₂ L₃ hL₃

end O3Core

/-! ## Hall `{2,3}`-Series / Fitting-Style Finiteness Induction -/
section HallSeries
variable {G : Type u} [Exp6Group G]

attribute [local instance] quotMyGroup

/-- **Extension by Normal `2`-Subgroup**:
    If `G` is `m`-generated (`m ≥ 1`), `N ◁ G` has exponent 2, and `G / N` has a
    finite covering list `qList` of length `Q`, then `G` is unconditionally finite
    with explicit cover length `≤ 2 ^ (1 + (m - 1) * Q) * Q`. -/
theorem exp6_finite_of_normal_exp2_quot_finite
    (gens : List G) (hm : gens.length ≥ 1) (hgen : ∀ g : G, InGen gens g)
    (N : NormalSubgrp G)
    (hN2 : ∀ x : G, N.carrier x → x * x = 1)
    (qList : List (QuotGroup N)) (hq : ∀ q : QuotGroup N, q ∈ qList) :
    ∃ L : List G,
      L.length ≤ 2 ^ (1 + (gens.length - 1) * qList.length) * qList.length ∧
      ∀ g : G, g ∈ L := by
  let rt0 := rightTransversalOfQuotCover N qList (hq 1) hq
  have hqCov : ∀ g : G, ∃ q ∈ rt0.reps, N.carrier (g * q⁻¹) :=
    fun g => ⟨rt0.rep g, rt0.rep_mem g, rt0.rep_coset g⟩
  rcases schreier_rank_bound_unconditional gens hm hgen rt0.reps hqCov with
    ⟨S, hSlen, hSsub, hSgen⟩
  rw [rightTransversalOfQuotCover_length] at hSlen
  letI : Exp2Group { x : G // N.carrier x } := subgrpExp2Group N.toSubgrp hN2
  let sSub : List { x : G // N.carrier x } :=
    S.attach.map fun p => (⟨p.val, hSsub p.val p.property⟩ : { x : G // N.carrier x })
  have hsLen : sSub.length = S.length := by
    simp [sSub, List.length_map, List.length_attach]
  let L_N : List G := ((allMasks sSub.length).map (evalMask sSub)).map Subtype.val
  have hLN_mem : ∀ n : G, N.carrier n → n ∈ L_N := by
    intro n hn
    have hinSub : InGen sSub ⟨n, hn⟩ :=
      InGen_lift_subgrp N.toSubgrp S hSsub (hSgen n hn (hgen n)) hn
    rcases InGen_exists_evalGenList sSub hinSub with ⟨w, hw⟩
    have hmemSub : (⟨n, hn⟩ : { x : G // N.carrier x }) ∈
        (allMasks sSub.length).map (evalMask sSub) := by
      rw [← hw]
      exact exp2_B_m_2_finite_bound sSub w
    exact List.mem_map.mpr ⟨⟨n, hn⟩, hmemSub, rfl⟩
  have hT : ∀ g : G, ∃ t ∈ rt0.reps, N.carrier (g * t⁻¹) := hqCov
  rcases ext_finite_card_bound (N := N.toSubgrp) hLN_mem hT with ⟨L, hLlen, hLmem⟩
  refine ⟨L, ?_, hLmem⟩
  rw [hLlen, rightTransversalOfQuotCover_length]
  have hLN_len : L_N.length = 2 ^ S.length := by
    simp only [L_N, List.length_map, allMasks_length, hsLen]
  rw [hLN_len]
  exact Nat.mul_le_mul_right _ (pow_le_pow_of_le 2 (by omega) hSlen)

/-- **Extension by Normal `3`-Subgroup**:
    If `G` is `m`-generated (`m ≥ 1`), `N ◁ G` has exponent 3, and `G / N` has a
    finite covering list `qList` of length `Q`, then `G` is unconditionally finite
    with explicit cover length `≤ 3 ^ (r + C(r,2) + C(r,3)) * Q` where `r = 1 + (m - 1) * Q`. -/
theorem exp6_finite_of_normal_exp3_quot_finite
    (gens : List G) (hm : gens.length ≥ 1) (hgen : ∀ g : G, InGen gens g)
    (N : NormalSubgrp G)
    (hN3 : ∀ x : G, N.carrier x → gpow x 3 = 1)
    (qList : List (QuotGroup N)) (hq : ∀ q : QuotGroup N, q ∈ qList) :
    ∃ L : List G,
      let r := 1 + (gens.length - 1) * qList.length
      L.length ≤ 3 ^ (r + choose2 r + choose3 r) * qList.length ∧
      ∀ g : G, g ∈ L := by
  let rt0 := rightTransversalOfQuotCover N qList (hq 1) hq
  have hqCov : ∀ g : G, ∃ q ∈ rt0.reps, N.carrier (g * q⁻¹) :=
    fun g => ⟨rt0.rep g, rt0.rep_mem g, rt0.rep_coset g⟩
  rcases schreier_rank_bound_unconditional gens hm hgen rt0.reps hqCov with
    ⟨S, hSlen, hSsub, hSgen⟩
  rw [rightTransversalOfQuotCover_length] at hSlen
  letI : Exp3Group { x : G // N.carrier x } := subgrpExp3Group N.toSubgrp hN3
  let sSub : List { x : G // N.carrier x } :=
    S.attach.map fun p => (⟨p.val, hSsub p.val p.property⟩ : { x : G // N.carrier x })
  have hsLen : sSub.length = S.length := by
    simp [sSub, List.length_map, List.length_attach]
  let L_N : List G := (b3Cover sSub).map Subtype.val
  have hLN_mem : ∀ n : G, N.carrier n → n ∈ L_N := by
    intro n hn
    have hinSub : InGen sSub ⟨n, hn⟩ :=
      InGen_lift_subgrp N.toSubgrp S hSsub (hSgen n hn (hgen n)) hn
    rcases InGen_exists_evalGenWord sSub hinSub with ⟨w, hw⟩
    have hmemSub : (⟨n, hn⟩ : { x : G // N.carrier x }) ∈ b3Cover sSub := by
      rw [← hw]
      exact B_m_3_finite_bound sSub w
    exact List.mem_map.mpr ⟨⟨n, hn⟩, hmemSub, rfl⟩
  have hT : ∀ g : G, ∃ t ∈ rt0.reps, N.carrier (g * t⁻¹) := hqCov
  rcases ext_finite_card_bound (N := N.toSubgrp) hLN_mem hT with ⟨L, hLlen, hLmem⟩
  refine ⟨L, ?_, hLmem⟩
  rw [hLlen, rightTransversalOfQuotCover_length]
  have hLN_len : L_N.length = 3 ^ (S.length + choose2 S.length + choose3 S.length) := by
    simp only [L_N, List.length_map, b3Cover_length, hsLen]
  rw [hLN_len]
  apply Nat.mul_le_mul_right
  apply pow_le_pow_of_le 3 (by omega)
  have h2 := choose2_mono hSlen
  have h3 := choose3_mono hSlen
  omega

/-- **Extension by Normal Metabelian Subgroup**:
    If `G` is `m`-generated (`m ≥ 1`), `N ◁ G` is metabelian, and `G / N` has a
    finite covering list `qList` of length `Q`, then `G` is unconditionally finite! -/
theorem exp6_finite_of_normal_metabelian_quot_finite
    (gens : List G) (hm : gens.length ≥ 1) (hgen : ∀ g : G, InGen gens g)
    (N : NormalSubgrp G)
    (hmeta : letI := subgrpMyGroup N.toSubgrp
      ∀ x y : { a : G // N.carrier a },
      (derivedSubgrp { a : G // N.carrier a }).carrier x →
      (derivedSubgrp { a : G // N.carrier a }).carrier y → x * y = y * x)
    (qList : List (QuotGroup N)) (hq : ∀ q : QuotGroup N, q ∈ qList) :
    ∃ L : List G,
      let r := 1 + (gens.length - 1) * qList.length
      L.length ≤ 6 ^ (1 + (r - 1) * 6 ^ r) * 6 ^ r * qList.length ∧
      ∀ g : G, g ∈ L := by
  let rt0 := rightTransversalOfQuotCover N qList (hq 1) hq
  have hqCov : ∀ g : G, ∃ q ∈ rt0.reps, N.carrier (g * q⁻¹) :=
    fun g => ⟨rt0.rep g, rt0.rep_mem g, rt0.rep_coset g⟩
  rcases schreier_rank_bound_unconditional gens hm hgen rt0.reps hqCov with
    ⟨S, hSlen, hSsub, hSgen⟩
  rw [rightTransversalOfQuotCover_length] at hSlen
  letI : Exp6Group { a : G // N.carrier a } := {
    toMyGroup := subgrpMyGroup N.toSubgrp
    six_eq_one a := Subtype.ext (exp6_gpow_six a.val)
  }
  -- Ensure generating list of N is nonempty (prepend 1 if empty)
  let sBase : List G := if S.length = 0 then [1] else S
  have hsBase_pos : sBase.length ≥ 1 := by
    unfold sBase
    by_cases h0 : S.length = 0
    · simp [h0]
    · simp [h0]; omega
  have hsBase_le : sBase.length ≤ 1 + (gens.length - 1) * qList.length := by
    unfold sBase
    by_cases h0 : S.length = 0
    · simp only [h0, ite_true, List.length_singleton]; omega
    · simp only [h0, ite_false]; exact hSlen
  have hsBase_sub : ∀ x ∈ sBase, N.carrier x := by
    intro x hx
    unfold sBase at hx
    by_cases h0 : S.length = 0
    · simp only [h0, ite_true, List.mem_singleton] at hx
      rw [hx]; exact N.one_mem
    · simp only [h0, ite_false] at hx
      exact hSsub x hx
  let sSub : List { a : G // N.carrier a } :=
    sBase.attach.map fun p => (⟨p.val, hsBase_sub p.val p.property⟩ : { a : G // N.carrier a })
  have hsLen : sSub.length = sBase.length := by
    simp [sSub, List.length_map, List.length_attach]
  have hsSub_gen : ∀ a : { a : G // N.carrier a }, InGen sSub a := by
    intro ⟨n, hn⟩
    have hinS : InGen S n := hSgen n hn (hgen n)
    have hinBase : InGen sBase n := by
      unfold sBase
      by_cases h0 : S.length = 0
      · simp only [h0, ite_true]
        have hSnil : S = [] := List.eq_nil_of_length_eq_zero h0
        rw [hSnil] at hinS
        have hlift : ∀ {x : G}, InGen ([] : List G) x → InGen [1] x := by
          intro x hx
          induction hx with
          | one => exact InGen.one
          | gen h => cases h
          | inv h => cases h
          | mul _ _ ih1 ih2 => exact InGen.mul ih1 ih2
        exact hlift hinS
      · simp only [h0, ite_false]; exact hinS
    exact InGen_lift_subgrp N.toSubgrp sBase hsBase_sub hinBase hn
  rcases exp6_metabelian_finite sSub (by rw [hsLen]; exact hsBase_pos) hsSub_gen hmeta with
    ⟨Lsub, hLsub_len, hLsub_mem⟩
  let L_N : List G := Lsub.map Subtype.val
  have hLN_mem : ∀ n : G, N.carrier n → n ∈ L_N := fun n hn =>
    List.mem_map.mpr ⟨⟨n, hn⟩, hLsub_mem ⟨n, hn⟩, rfl⟩
  have hT : ∀ g : G, ∃ t ∈ rt0.reps, N.carrier (g * t⁻¹) := hqCov
  rcases ext_finite_card_bound (N := N.toSubgrp) hLN_mem hT with ⟨L, hLlen, hLmem⟩
  refine ⟨L, ?_, hLmem⟩
  rw [hLlen, rightTransversalOfQuotCover_length]
  have hLN_len : L_N.length ≤
      6 ^ (1 + (1 + (gens.length - 1) * qList.length - 1) *
            6 ^ (1 + (gens.length - 1) * qList.length)) *
      6 ^ (1 + (gens.length - 1) * qList.length) := by
    simp only [L_N, List.length_map]
    rw [hsLen] at hLsub_len
    refine Nat.le_trans hLsub_len ?_
    have hpow : 6 ^ sBase.length ≤ 6 ^ (1 + (gens.length - 1) * qList.length) :=
      pow_le_pow_of_le 6 (by omega) hsBase_le
    have hexp : 1 + (sBase.length - 1) * 6 ^ sBase.length ≤
        1 + (1 + (gens.length - 1) * qList.length - 1) *
            6 ^ (1 + (gens.length - 1) * qList.length) :=
      Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le_sub_right hsBase_le 1) hpow) 1
    exact Nat.mul_le_mul (pow_le_pow_of_le 6 (by omega) hexp) hpow
  exact Nat.mul_le_mul_right _ hLN_len

/-- A finite normal `{2,3}`-series of length `k` in an `Exp6Group G`:
    - `k = 0`: `G` is trivial.
    - `k + 1`: `G` has a normal `2`-subgroup or normal `3`-subgroup `N` such that
      `G / N` has a `{2,3}`-series of length `k`. -/
inductive HasExp23Series : Nat → ∀ (G : Type u) [Exp6Group G], Prop where
  | trivial {G : Type u} [Exp6Group G] (h : ∀ g : G, g = 1) :
      HasExp23Series 0 G
  | step2 {k : Nat} {G : Type u} [Exp6Group G] (N : NormalSubgrp G)
      (h2 : ∀ x : G, N.carrier x → x * x = 1)
      (hq : letI := quotExp6Group N; HasExp23Series k (QuotGroup N)) :
      HasExp23Series (k + 1) G
  | step3 {k : Nat} {G : Type u} [Exp6Group G] (N : NormalSubgrp G)
      (h3 : ∀ x : G, N.carrier x → gpow x 3 = 1)
      (hq : letI := quotExp6Group N; HasExp23Series k (QuotGroup N)) :
      HasExp23Series (k + 1) G

/-- **Hall `{2,3}`-Series Finiteness Theorem**:
    Every finitely generated (`m ≥ 1`) `Exp6Group` admitting a finite normal series
    whose factors have exponent 2 or exponent 3 is unconditionally finite! -/
theorem exp6_finite_of_exp23_series {k : Nat} {E : Type u} [Exp6Group E]
    (hser : HasExp23Series k E)
    (gens : List E) (hm : gens.length ≥ 1) (hgen : ∀ g : E, InGen gens g) :
    ∃ L : List E, ∀ g : E, g ∈ L := by
  induction hser with
  | trivial htriv =>
    refine ⟨[1], fun g => ?_⟩
    rw [htriv g]
    exact List.Mem.head _
  | step2 N h2 hq ih =>
    letI := quotExp6Group N
    have hqgen : ∀ q : QuotGroup N, InGen (gens.map (mkQuot N)) q :=
      quot_gen_of_gen N gens hgen
    have hqm : (gens.map (mkQuot N)).length ≥ 1 := by simp [hm]
    rcases ih (gens.map (mkQuot N)) hqm hqgen with ⟨qList, hqmem⟩
    rcases exp6_finite_of_normal_exp2_quot_finite gens hm hgen N h2 qList hqmem with
      ⟨L, _, hLmem⟩
    exact ⟨L, hLmem⟩
  | step3 N h3 hq ih =>
    letI := quotExp6Group N
    have hqgen : ∀ q : QuotGroup N, InGen (gens.map (mkQuot N)) q :=
      quot_gen_of_gen N gens hgen
    have hqm : (gens.map (mkQuot N)).length ≥ 1 := by simp [hm]
    rcases ih (gens.map (mkQuot N)) hqm hqgen with ⟨qList, hqmem⟩
    rcases exp6_finite_of_normal_exp3_quot_finite gens hm hgen N h3 qList hqmem with
      ⟨L, _, hLmem⟩
    exact ⟨L, hLmem⟩

/-- If `G / O2(G)` has a `{2,3}`-series of length `k`, then `G` has one of length `k + 1`. -/
theorem hasExp23Series_of_quot_O2 {k : Nat}
    (hq : letI := quotExp6Group (O2 G); HasExp23Series k (QuotGroup (O2 G))) :
    HasExp23Series (k + 1) G :=
  HasExp23Series.step2 (O2 G) O2_exp2 hq

/-- If `G / O3(G)` has a `{2,3}`-series of length `k`, then `G` has one of length `k + 1`. -/
theorem hasExp23Series_of_quot_O3 {k : Nat}
    (hq : letI := quotExp6Group (O3 G); HasExp23Series k (QuotGroup (O3 G))) :
    HasExp23Series (k + 1) G :=
  HasExp23Series.step3 (O3 G) O3_exp3 hq

end HallSeries

end BurnsideExp6

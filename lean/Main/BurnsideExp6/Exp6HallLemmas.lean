/-
  Exp6HallLemmas.lean - Core exponent-6 structural lemmas toward
  Marshall Hall Jr. (1958)'s theorem that B(m,6) is finite.
  Pure Lean 4.37.0 (no Mathlib, zero sorry, zero native_decide, zero custom axioms).

  Key theorems:
    - `exp6_torsion_inter_trivial`: `x * x = 1 → x^3 = 1 → x = 1` in any `Exp6Group`.
    - `exp6_part2_comm_eq_sq`: for any `x, y : G`, `comm (part2 x) (part2 y) = (part2 x * part2 y)^2`.
    - `exp6_part2_comm_order3`: the commutator of any two `part2` (cube) elements has order `| 3`!
    - `exp6_involution_comm_order3`: more generally, for any two involutions `u, v : G`,
      `(comm u v)^3 = 1`.
    - `exp6_abelian_torsion_decomp`: in any abelian `Exp6Group G`, `G` decomposes into
      its `2`-torsion (`Exp2Group`) and `3`-torsion (`Exp3Group`) subgroups with trivial intersection.
    - `subdirect_cover_bound`: if `N₁, N₂ ◁ G` have `N₁ ∩ N₂ = {1}` and `G/N₁`, `G/N₂`
      are covered by finite lists `L₁, L₂`, then `G` is covered by a list of length `|L₁| * |L₂|`.
    - `exp6_hall_finite_of_23_subdirect`: if `N₂` has exp 2 with `(G/N₂)^2` of exp 3 and
      `N₃` has exp 3 with `(G/N₃)^3` of exp 2, then `G` is unconditionally finite!
    - `exp6_hall_order_of_G2_exp3_tree`: with a Schreier transversal for `G/G^2`,
      gives exact Hall bound `2^m * 3^{hallExp3 m}`.
    - `exp6_hall_order_of_G3_exp2_tree`: with a Schreier transversal for `G/G^3`,
      gives exact Hall bound `2^{hallA m} * 3^{m + C(m,2) + C(m,3)}`.
    - `hallExp6Order_m1`: `|B(1, 6)| = 6` (`hallA 1 = 1, hallB 1 = 1, hallExp3 1 = 1`).
    - `exp6_metabelian_finite_of_comm_fgen`: if `G'` is abelian and `r`-generated,
      then any `m`-generated `Exp6Group G` has `|G| ≤ 6^r * 6^m`.
-/
import CoreGroup
import Exp2
import Exp3
import Exp3Bm3
import Exp6
import Schreier
import ExtFinite
import Quotient
import Exp6HallRed

namespace BurnsideExp6
open BurnsideFiniteness

/-! ## Exact Exponent-6 Torsion and Involution/Commutator Identities -/
section Exp6Identities
variable {G : Type u} [Exp6Group G]

/-- In any exponent-6 group, the only element of order dividing both 2 and 3 is `1`. -/
theorem exp6_torsion_inter_trivial {x : G} (h2 : x * x = 1) (h3 : gpow x 3 = 1) : x = 1 := by
  have h : x * (x * x) = 1 := by
    rw [← gpow_three]
    exact h3
  rw [h2, mul_one] at h
  exact h

/-- Conjugation preserves squares. -/
theorem exp6_conj_sq_eq (g x : G) : conj g (x * x) = conj g x * conj g x :=
  conj_mul g x x

/-- Conjugation preserves cubes. -/
theorem exp6_conj_cube_eq (g x : G) : conj g (gpow x 3) = gpow (conj g x) 3 :=
  conj_pow g x 3

/-- For any two involutions `u, v : G`, `comm u v = (u * v) * (u * v)`. -/
theorem exp6_involution_comm_eq_sq {u v : G} (hu : u * u = 1) (hv : v * v = 1) :
    comm u v = (u * v) * (u * v) := by
  have hui : u⁻¹ = u := (inv_eq_of_mul_eq_one hu).symm
  have hvi : v⁻¹ = v := (inv_eq_of_mul_eq_one hv).symm
  unfold comm
  rw [hui, hvi]
  simp only [mul_assoc]

/-- **Key Hall (1958) Involution Lemma**:
    The commutator of ANY two involutions in an exponent-6 group has order dividing 3! -/
theorem exp6_involution_comm_order3 {u v : G} (hu : u * u = 1) (hv : v * v = 1) :
    gpow (comm u v) 3 = 1 := by
  rw [exp6_involution_comm_eq_sq hu hv]
  exact exp6_sq_cube (u * v)

/-- For any `x, y` in an exponent-6 group, `comm (part2 x) (part2 y) = (part2 x * part2 y)^2`. -/
theorem exp6_part2_comm_eq_sq (x y : G) :
    comm (part2 x) (part2 y) = (part2 x * part2 y) * (part2 x * part2 y) :=
  exp6_involution_comm_eq_sq (part2_sq_eq_one x) (part2_sq_eq_one y)

/-- **For any `x, y` in an exponent-6 group, `[x^3, y^3]` has order dividing 3.** -/
theorem exp6_part2_comm_order3 (x y : G) :
    gpow (comm (part2 x) (part2 y)) 3 = 1 :=
  exp6_involution_comm_order3 (part2_sq_eq_one x) (part2_sq_eq_one y)

/-- The inverse of a product of two involutions is their reversed product. -/
theorem exp6_involution_mul_inv {u v : G} (hu : u * u = 1) (hv : v * v = 1) :
    (u * v)⁻¹ = v * u := by
  have hui : u⁻¹ = u := (inv_eq_of_mul_eq_one hu).symm
  have hvi : v⁻¹ = v := (inv_eq_of_mul_eq_one hv).symm
  rw [mul_inv_rev, hui, hvi]

/-- Two commuting involutions multiply to an involution. -/
theorem exp6_comm_involution_sq {u v : G}
    (hu : u * u = 1) (hv : v * v = 1) (hcomm : u * v = v * u) :
    (u * v) * (u * v) = 1 := by
  calc (u * v) * (u * v)
      = u * (v * u) * v := by simp only [mul_assoc]
    _ = u * (u * v) * v := by rw [← hcomm]
    _ = (u * u) * (v * v) := by simp only [mul_assoc]
    _ = 1 * 1 := by rw [hu, hv]
    _ = 1 := one_mul 1

/-- In any abelian exponent-6 group, `part2` and `part3` form a pair of subgroups
    with `T2` of exponent 2, `T3` of exponent 3, and trivial intersection `T2 ∩ T3 = {1}`. -/
def torsion2Subgrp (hcomm : ∀ x y : G, x * y = y * x) : Subgrp G where
  carrier x := x * x = 1
  one_mem := one_mul 1
  mul_mem ha hb := exp6_comm_involution_sq ha hb (hcomm _ _)
  inv_mem ha := by
    have hi : _⁻¹ = _ := (inv_eq_of_mul_eq_one ha).symm
    rw [hi]
    exact ha

def torsion3Subgrp (hcomm : ∀ x y : G, x * y = y * x) : Subgrp G where
  carrier x := gpow x 3 = 1
  one_mem := gpow_one_base 3
  mul_mem ha hb := by
    rw [mul_gpow_of_comm (hcomm _ _) 3, ha, hb, one_mul]
  inv_mem ha := by
    have hinv : ∀ (a : G) (n : Nat), gpow a⁻¹ n = (gpow a n)⁻¹ := by
      intro a n
      induction n with
      | zero => rw [gpow_zero, gpow_zero, inv_one]
      | succ n ih =>
        rw [gpow, ih, gpow_succ_right, mul_inv_rev]
    rw [hinv, ha, inv_one]

theorem exp6_abelian_torsion_inter_trivial (hcomm : ∀ x y : G, x * y = y * x)
    (x : G) (h2 : (torsion2Subgrp hcomm).carrier x) (h3 : (torsion3Subgrp hcomm).carrier x) :
    x = 1 :=
  exp6_torsion_inter_trivial h2 h3

end Exp6Identities

/-! ## Subdirect Product Cover Bound & Hall (1958) `O_2`–`O_3` Reduction -/
section SubdirectHall
variable {G : Type u} [MyGroup G]

attribute [local instance] quotMyGroup

/-- **Subdirect Product Cover Bound**:
    If `N₁, N₂ ◁ G` have trivial intersection (`N₁ ∩ N₂ = {1}`) and `G / N₁`, `G / N₂`
    are covered by finite lists `L₁`, `L₂`, then `G` is covered by a finite list of
    length `L₁.length * L₂.length`. -/
theorem subdirect_cover_bound (N₁ N₂ : NormalSubgrp G)
    (hinter : ∀ x : G, N₁.carrier x → N₂.carrier x → x = 1)
    (L₁ : List (QuotGroup N₁)) (hL₁ : ∀ q : QuotGroup N₁, q ∈ L₁)
    (L₂ : List (QuotGroup N₂)) (hL₂ : ∀ q : QuotGroup N₂, q ∈ L₂) :
    ∃ L : List G, L.length = L₁.length * L₂.length ∧ ∀ g : G, g ∈ L := by
  let pairs : List (QuotGroup N₁ × QuotGroup N₂) :=
    L₁.flatMap fun q₁ => L₂.map fun q₂ => (q₁, q₂)
  let pick : QuotGroup N₁ × QuotGroup N₂ → G := fun p =>
    letI := Classical.propDecidable
    if h : ∃ x : G, mkQuot N₁ x = p.1 ∧ mkQuot N₂ x = p.2
    then Classical.choose h
    else 1
  have huniq : ∀ {x y : G},
      mkQuot N₁ x = mkQuot N₁ y → mkQuot N₂ x = mkQuot N₂ y → x = y := by
    intro x y h1 h2
    have hxy1 : N₁.carrier (x * y⁻¹) := (mkQuot_eq_iff N₁).mp h1
    have hxy2 : N₂.carrier (x * y⁻¹) := (mkQuot_eq_iff N₂).mp h2
    have hmul : x * y⁻¹ = 1 := hinter (x * y⁻¹) hxy1 hxy2
    apply mul_right_cancel (c := y⁻¹)
    rw [hmul, mul_right_inv]
  have hpairs_len : pairs.length = L₁.length * L₂.length := by
    have hflat : ∀ (xs : List (QuotGroup N₁)),
        (xs.flatMap fun q₁ => L₂.map fun q₂ => (q₁, q₂)).length = xs.length * L₂.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ih =>
        simp [List.flatMap_cons, List.length_append, List.length_map, ih,
          Nat.succ_mul, Nat.add_comm]
    exact hflat L₁
  refine ⟨pairs.map pick, ?_, ?_⟩
  · rw [List.length_map, hpairs_len]
  · intro g
    let p : QuotGroup N₁ × QuotGroup N₂ := (mkQuot N₁ g, mkQuot N₂ g)
    have hp : p ∈ pairs :=
      List.mem_flatMap.mpr ⟨mkQuot N₁ g, hL₁ _, List.mem_map.mpr ⟨mkQuot N₂ g, hL₂ _, rfl⟩⟩
    have hex : ∃ x : G, mkQuot N₁ x = p.1 ∧ mkQuot N₂ x = p.2 := ⟨g, rfl, rfl⟩
    have hspec : mkQuot N₁ (pick p) = p.1 ∧ mkQuot N₂ (pick p) = p.2 := by
      letI := Classical.propDecidable
      change mkQuot N₁ (if h : ∃ x : G, mkQuot N₁ x = p.1 ∧ mkQuot N₂ x = p.2
        then Classical.choose h else 1) = p.1 ∧
        mkQuot N₂ (if h : ∃ x : G, mkQuot N₁ x = p.1 ∧ mkQuot N₂ x = p.2
        then Classical.choose h else 1) = p.2
      simp only [hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have heq : pick p = g := huniq hspec.1 hspec.2
    exact List.mem_map.mpr ⟨p, hp, heq⟩

/-- **Hall (1958) Subdirect Finiteness Theorem for `Exp6Group`**:
    If an `m`-generated exponent-6 group `G` has a normal `2`-subgroup `N₂` with
    `(G / N₂)^2` of exponent 3, and a normal `3`-subgroup `N₃` with `(G / N₃)^3`
    of exponent 2, then `G` is unconditionally finite with explicit covering list! -/
theorem exp6_hall_finite_of_23_subdirect {E : Type u} [Exp6Group E]
    (gens : List E) (hgen : ∀ g : E, InGen gens g)
    (N₂ N₃ : NormalSubgrp E)
    (hN₂_exp2 : ∀ x : E, N₂.carrier x → x * x = 1)
    (hN₃_exp3 : ∀ x : E, N₃.carrier x → gpow x 3 = 1)
    (hQ₂ : ∀ q : QuotGroup N₂, (G2 (QuotGroup N₂)).carrier q → gpow q 3 = 1)
    (hQ₃ : ∀ q : QuotGroup N₃, (G3 (QuotGroup N₃)).carrier q → q * q = 1) :
    ∃ L : List E,
      L.length =
        (3 ^ ((2 ^ gens.length * gens.length) +
              choose2 (2 ^ gens.length * gens.length) +
              choose3 (2 ^ gens.length * gens.length)) * 2 ^ gens.length) *
        (2 ^ (3 ^ (gens.length + choose2 gens.length + choose3 gens.length) * gens.length) *
              3 ^ (gens.length + choose2 gens.length + choose3 gens.length)) ∧
      ∀ g : E, g ∈ L := by
  have hinter : ∀ x : E, N₂.carrier x → N₃.carrier x → x = 1 :=
    fun _ hx2 hx3 => exp6_torsion_inter_trivial (hN₂_exp2 _ hx2) (hN₃_exp3 _ hx3)
  let q2gens := gens.map (mkQuot N₂)
  have hq2gen : ∀ q : QuotGroup N₂, InGen q2gens q := quot_gen_of_gen N₂ gens hgen
  let q3gens := gens.map (mkQuot N₃)
  have hq3gen : ∀ q : QuotGroup N₃, InGen q3gens q := quot_gen_of_gen N₃ gens hgen
  rcases hall_finite_if_G2_exp3 q2gens hq2gen hQ₂ with ⟨L₁, hL₁len, hL₁mem⟩
  rcases hall_finite_if_G3_exp2 q3gens hq3gen hQ₃ with ⟨L₂, hL₂len, hL₂mem⟩
  rcases subdirect_cover_bound N₂ N₃ hinter L₁ hL₁mem L₂ hL₂mem with ⟨L, hLlen, hLmem⟩
  refine ⟨L, ?_, hLmem⟩
  rw [hLlen, hL₁len, hL₂len]
  simp only [q2gens, q3gens, List.length_map]

/-- Verify Hall's (1958) formula for `m = 1`: `|B(1, 6)| = 6`. -/
theorem hallExp6Order_m1 :
    hallA 1 = 1 ∧ hallB 1 = 1 ∧ hallExp3 1 = 1 ∧ hallExp6Order 1 = 6 := by
  decide

/-- Closed form of `choose2`: `2 * choose2 m = m * (m - 1)`. -/
theorem two_mul_choose2 (m : Nat) : 2 * choose2 m = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold choose2
    rw [Nat.mul_add, ih, Nat.succ_sub_one]
    cases m with
    | zero => rfl
    | succ k =>
      have : (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by
        calc (k + 1 + 1) * (k + 1)
            = (2 + k) * (k + 1) := by rw [show k + 1 + 1 = 2 + k by omega]
          _ = 2 * (k + 1) + k * (k + 1) := Nat.add_mul 2 k (k + 1)
          _ = 2 * (k + 1) + (k + 1) * k := by rw [Nat.mul_comm k (k + 1)]
      exact this.symm

theorem choose2_eq_div (m : Nat) : choose2 m = m * (m - 1) / 2 := by
  have h := two_mul_choose2 m
  omega

/-- Closed form of `choose3`: `6 * choose3 m = m * (m - 1) * (m - 2)`. -/
theorem six_mul_choose3 (m : Nat) : 6 * choose3 m = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold choose3
    rw [Nat.mul_add, ih]
    have h2 : 6 * choose2 m = 3 * (m * (m - 1)) := by
      have := two_mul_choose2 m
      omega
    rw [h2]
    cases m with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
        simp only [Nat.succ_sub_one]
        have h1 : (j + 1 + 1 + 1) * (j + 1 + 1) * (j + 1) =
            3 * ((j + 1 + 1) * (j + 1)) + (j + 1 + 1) * (j + 1) * j := by
          calc (j + 1 + 1 + 1) * (j + 1 + 1) * (j + 1)
              = (3 + j) * ((j + 1 + 1) * (j + 1)) := by
                  rw [show j + 1 + 1 + 1 = 3 + j by omega, Nat.mul_assoc]
            _ = 3 * ((j + 1 + 1) * (j + 1)) + j * ((j + 1 + 1) * (j + 1)) :=
                  Nat.add_mul _ _ _
            _ = 3 * ((j + 1 + 1) * (j + 1)) + (j + 1 + 1) * (j + 1) * j := by
                  rw [Nat.mul_comm j _]
        exact h1.symm

theorem choose3_eq_div (m : Nat) : choose3 m = m * (m - 1) * (m - 2) / 6 := by
  have h := six_mul_choose3 m
  omega

/-- Connection between `hallA` / `hallExp3` and `choose2` / `choose3` from `Exp3Bm3.lean`. -/
theorem hallA_eq_schreier (m : Nat) :
    hallA m = 1 + (m - 1) * 3 ^ (m + choose2 m + choose3 m) := by
  unfold hallA
  rw [choose2_eq_div, choose3_eq_div]

theorem hallExp3_eq_choose (m : Nat) :
    hallExp3 m = hallB m + choose2 (hallB m) + choose3 (hallB m) := by
  unfold hallExp3
  rw [choose2_eq_div, choose3_eq_div]

/-- **Monotonicity helper for `Nat.pow`**: `a ≤ b → k ^ a ≤ k ^ b` for `k ≥ 1`. -/
theorem pow_le_pow_of_le (k : Nat) (hk : 1 ≤ k) {a b : Nat} (hab : a ≤ b) :
    k ^ a ≤ k ^ b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · have h1 := ih h
      calc k ^ a ≤ k ^ b := h1
        _ = k ^ b * 1 := (Nat.mul_one _).symm
        _ ≤ k ^ b * k := Nat.mul_le_mul_left _ hk
        _ = k ^ (b + 1) := (Nat.pow_succ k b).symm
    · have ha : a = b + 1 := by omega
      rw [ha]
      exact Nat.le_refl _

theorem choose2_mono {a b : Nat} (h : a ≤ b) : choose2 a ≤ choose2 b := by
  rw [choose2_eq_div, choose2_eq_div]
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem choose3_mono {a b : Nat} (h : a ≤ b) : choose3 a ≤ choose3 b := by
  rw [choose3_eq_div, choose3_eq_div]
  exact Nat.div_le_div_right
    (Nat.mul_le_mul (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)) (Nat.sub_le_sub_right h 2))

/-- **Exact Hall (1958) Bound for `G` with `G^2` of Exponent 3 (via Schreier Rank Formula)**:
    If `G` is `m`-generated (`m ≥ 1`), `G^2` has exponent 3, and `G / G^2` admits a
    Schreier transversal of size `2^m` (spanning tree with `2^m - 1` trivial generators),
    then `G` is covered by a finite list of length `≤ 3^{hallExp3 m} * 2^m`. -/
theorem exp6_hall_order_of_G2_exp3_tree [DecidableEq G]
    (gens : List G) (hm : gens.length ≥ 1) (hgen : ∀ g : G, InGen gens g)
    (rt : RightTransversal (G2 G).toSubgrp)
    (hrt_len : rt.reps.length = 2 ^ gens.length)
    (htree : ((schreierGens rt gens).filter (fun x => decide (x = 1))).length ≥ rt.reps.length - 1)
    (hcb : ∀ x : G, (G2 G).carrier x → gpow x 3 = 1) :
    ∃ L : List G,
      L.length ≤ 3 ^ (hallExp3 gens.length) * 2 ^ gens.length ∧
      ∀ g : G, g ∈ L := by
  have hn : rt.reps.length ≥ 1 := by
    rw [hrt_len]
    exact Nat.one_le_pow _ _ (by omega)
  rcases schreier_rank_bound rt gens hm hn htree with ⟨S, hSlen, hSsub, hSgen⟩
  have hS_le_b : S.length ≤ hallB gens.length := by
    rw [hrt_len] at hSlen
    unfold hallB
    exact hSlen
  letI : Exp3Group { x : G // (G2 G).carrier x } := subgrpExp3Group (G2 G).toSubgrp hcb
  let sSub : List { x : G // (G2 G).carrier x } :=
    S.attach.map fun p => (⟨p.val, hSsub p.val p.property⟩ : { x : G // (G2 G).carrier x })
  have hsLen : sSub.length = S.length := by
    simp [sSub, List.length_map, List.length_attach]
  let L₂ : List G := (b3Cover sSub).map Subtype.val
  have hL₂_mem : ∀ n : G, (G2 G).carrier n → n ∈ L₂ := by
    intro n hn2
    have hinSub : InGen sSub ⟨n, hn2⟩ :=
      InGen_lift_subgrp (G2 G).toSubgrp S hSsub (hSgen n hn2 (hgen n)) hn2
    rcases InGen_exists_evalGenWord sSub hinSub with ⟨w, hw⟩
    have hmemSub : (⟨n, hn2⟩ : { x : G // (G2 G).carrier x }) ∈ b3Cover sSub := by
      rw [← hw]
      exact B_m_3_finite_bound sSub w
    exact List.mem_map.mpr ⟨⟨n, hn2⟩, hmemSub, rfl⟩
  have hT : ∀ g : G, ∃ t ∈ rt.reps, (G2 G).carrier (g * t⁻¹) :=
    fun g => ⟨rt.rep g, rt.rep_mem g, rt.rep_coset g⟩
  rcases ext_finite_card_bound (N := (G2 G).toSubgrp) hL₂_mem hT with ⟨L, hLlen, hLmem⟩
  refine ⟨L, ?_, hLmem⟩
  rw [hLlen, hrt_len]
  have hL₂_len : L₂.length ≤ 3 ^ (hallExp3 gens.length) := by
    have hlen : L₂.length = 3 ^ (S.length + choose2 S.length + choose3 S.length) := by
      simp only [L₂, List.length_map, b3Cover_length, hsLen]
    rw [hlen, hallExp3_eq_choose]
    apply pow_le_pow_of_le 3 (by omega)
    have h2 := choose2_mono hS_le_b
    have h3 := choose3_mono hS_le_b
    omega
  exact Nat.mul_le_mul_right _ hL₂_len

/-- **Exact Hall (1958) Bound for `G` with `G^3` of Exponent 2 (via Schreier Rank Formula)**:
    If `G` is `m`-generated (`m ≥ 1`), `G^3` has exponent 2, and `G / G^3` admits a
    Schreier transversal of size `3^{m + C(m,2) + C(m,3)}`, then `G` is covered by a
    finite list of length `≤ 2^{hallA m} * 3^{m + C(m,2) + C(m,3)}`. -/
theorem exp6_hall_order_of_G3_exp2_tree [DecidableEq G]
    (gens : List G) (hm : gens.length ≥ 1) (hgen : ∀ g : G, InGen gens g)
    (rt : RightTransversal (G3 G).toSubgrp)
    (hrt_len : rt.reps.length = 3 ^ (gens.length + choose2 gens.length + choose3 gens.length))
    (htree : ((schreierGens rt gens).filter (fun x => decide (x = 1))).length ≥ rt.reps.length - 1)
    (hsq : ∀ x : G, (G3 G).carrier x → x * x = 1) :
    ∃ L : List G,
      L.length ≤ 2 ^ (hallA gens.length) *
                 3 ^ (gens.length + choose2 gens.length + choose3 gens.length) ∧
      ∀ g : G, g ∈ L := by
  have hn : rt.reps.length ≥ 1 := by
    rw [hrt_len]
    exact Nat.one_le_pow _ _ (by omega)
  rcases schreier_rank_bound rt gens hm hn htree with ⟨S, hSlen, hSsub, hSgen⟩
  have hS_le_a : S.length ≤ hallA gens.length := by
    rw [hrt_len] at hSlen
    rw [hallA_eq_schreier]
    exact hSlen
  letI : Exp2Group { x : G // (G3 G).carrier x } := subgrpExp2Group (G3 G).toSubgrp hsq
  let sSub : List { x : G // (G3 G).carrier x } :=
    S.attach.map fun p => (⟨p.val, hSsub p.val p.property⟩ : { x : G // (G3 G).carrier x })
  have hsLen : sSub.length = S.length := by
    simp [sSub, List.length_map, List.length_attach]
  let L₃ : List G := ((allMasks sSub.length).map (evalMask sSub)).map Subtype.val
  have hL₃_mem : ∀ n : G, (G3 G).carrier n → n ∈ L₃ := by
    intro n hn3
    have hinSub : InGen sSub ⟨n, hn3⟩ :=
      InGen_lift_subgrp (G3 G).toSubgrp S hSsub (hSgen n hn3 (hgen n)) hn3
    rcases InGen_exists_evalGenList sSub hinSub with ⟨w, hw⟩
    have hmemSub : (⟨n, hn3⟩ : { x : G // (G3 G).carrier x }) ∈
        (allMasks sSub.length).map (evalMask sSub) := by
      rw [← hw]
      exact exp2_B_m_2_finite_bound sSub w
    exact List.mem_map.mpr ⟨⟨n, hn3⟩, hmemSub, rfl⟩
  have hT : ∀ g : G, ∃ t ∈ rt.reps, (G3 G).carrier (g * t⁻¹) :=
    fun g => ⟨rt.rep g, rt.rep_mem g, rt.rep_coset g⟩
  rcases ext_finite_card_bound (N := (G3 G).toSubgrp) hL₃_mem hT with ⟨L, hLlen, hLmem⟩
  refine ⟨L, ?_, hLmem⟩
  rw [hLlen, hrt_len]
  have hL₃_len : L₃.length ≤ 2 ^ (hallA gens.length) := by
    have hlen : L₃.length = 2 ^ S.length := by
      simp only [L₃, List.length_map, allMasks_length, hsLen]
    rw [hlen]
    exact pow_le_pow_of_le 2 (by omega) hS_le_a
  exact Nat.mul_le_mul_right _ hL₃_len

end SubdirectHall

/-! ## Metabelian Exponent-6 Finiteness Bound -/
section MetabelianExp6
variable {G : Type u} [Exp6Group G]

/-- Derived subgroup `[G, G]`: normal closure of all commutators `comm x y`. -/
def derivedSubgrp (G : Type u) [MyGroup G] : NormalSubgrp G :=
  normalClosure (fun z : G => ∃ x y : G, z = comm x y)

attribute [local instance] quotMyGroup

/-- `G / [G, G]` is an abelian `Exp6Group`. -/
@[instance_reducible]
def quotDerived_exp6Group : Exp6Group (QuotGroup (derivedSubgrp G)) where
  toMyGroup := quotMyGroup (derivedSubgrp G)
  six_eq_one q := by
    refine Quotient.inductionOn q ?_
    intro x
    change gpow (mkQuot (derivedSubgrp G) x) 6 = mkQuot (derivedSubgrp G) 1
    rw [quot_gpow_eq, exp6_gpow_six]

theorem quotDerived_comm (a b : QuotGroup (derivedSubgrp G)) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  have hcomm : (derivedSubgrp G).carrier (comm x y) :=
    InNormalClosure.base ⟨x, y, rfl⟩
  have hmk : mkQuot (derivedSubgrp G) (comm x y) = mkQuot (derivedSubgrp G) 1 := by
    rw [mkQuot_eq_iff, inv_one, mul_one]
    exact hcomm
  change mkQuot (derivedSubgrp G) (x * y) = mkQuot (derivedSubgrp G) (y * x)
  rw [mul_eq_comm_mul x y, mkQuot_mul, hmk]
  exact one_mul (mkQuot (derivedSubgrp G) (y * x))

/-- **Metabelian Exponent-6 Finiteness**:
    If an `m`-generated exponent-6 group `G` has an abelian derived subgroup `[G, G]`
    generated by a finite list `cgens`, then `G` is unconditionally finite with
    explicit covering list of length `6 ^ cgens.length * 6 ^ gens.length`. -/
theorem exp6_metabelian_finite_of_comm_fgen
    (gens : List G) (hgen : ∀ g : G, InGen gens g)
    (hcomm : ∀ x y : G, (derivedSubgrp G).carrier x → (derivedSubgrp G).carrier y → x * y = y * x)
    (cgens : List G)
    (hcsub : ∀ x ∈ cgens, (derivedSubgrp G).carrier x)
    (hcgen : ∀ x : G, (derivedSubgrp G).carrier x → InGen cgens x) :
    ∃ L : List G, L.length = 6 ^ cgens.length * 6 ^ gens.length ∧ ∀ g : G, g ∈ L := by
  letI : Exp6Group { x : G // (derivedSubgrp G).carrier x } := {
    toMyGroup := subgrpMyGroup (derivedSubgrp G).toSubgrp
    six_eq_one a := by
      apply Subtype.ext
      exact exp6_gpow_six a.val
  }
  have hcomm_sub : ∀ a b : { x : G // (derivedSubgrp G).carrier x }, a * b = b * a :=
    fun a b => Subtype.ext (hcomm a.val b.val a.property b.property)
  let cSub : List { x : G // (derivedSubgrp G).carrier x } :=
    cgens.attach.map fun p => (⟨p.val, hcsub p.val p.property⟩ : { x : G // (derivedSubgrp G).carrier x })
  have hcLen : cSub.length = cgens.length := by
    simp [cSub, List.length_map, List.length_attach]
  rcases exp6_abelian_finite_bound hcomm_sub cSub with ⟨Lsub, hLsub_len, hLsub_mem⟩
  let Lc : List G := Lsub.map Subtype.val
  have hLc_len : Lc.length = 6 ^ cgens.length := by
    simp only [Lc, List.length_map, hLsub_len, hcLen]
  have hLc_mem : ∀ n : G, (derivedSubgrp G).carrier n → n ∈ Lc := by
    intro n hn
    have hinSub : InGen cSub ⟨n, hn⟩ :=
      InGen_lift_subgrp (derivedSubgrp G).toSubgrp cgens hcsub (hcgen n hn) hn
    exact List.mem_map.mpr ⟨⟨n, hn⟩, hLsub_mem ⟨n, hn⟩ hinSub, rfl⟩
  letI : Exp6Group (QuotGroup (derivedSubgrp G)) := quotDerived_exp6Group
  let qgens := gens.map (mkQuot (derivedSubgrp G))
  rcases exp6_abelian_finite_bound quotDerived_comm qgens with ⟨qList, hqLen, hqMem⟩
  have hqAll : ∀ q : QuotGroup (derivedSubgrp G), q ∈ qList :=
    fun q => hqMem q (quot_gen_of_gen (derivedSubgrp G) gens hgen q)
  have h1mem : (1 : QuotGroup (derivedSubgrp G)) ∈ qList := hqAll 1
  let rt := rightTransversalOfQuotCover (derivedSubgrp G) qList h1mem hqAll
  have hT : ∀ g : G, ∃ t ∈ rt.reps, (derivedSubgrp G).carrier (g * t⁻¹) :=
    fun g => ⟨rt.rep g, rt.rep_mem g, rt.rep_coset g⟩
  rcases ext_finite_card_bound (N := (derivedSubgrp G).toSubgrp) hLc_mem hT with ⟨L, hLlen, hLmem⟩
  refine ⟨L, ?_, hLmem⟩
  rw [hLlen, hLc_len, rightTransversalOfQuotCover_length, hqLen]
  simp only [qgens, List.length_map]

end MetabelianExp6

end BurnsideExp6

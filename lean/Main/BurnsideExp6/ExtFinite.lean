/-
  ExtFinite.lean - Normal-subgroup / extension finiteness reduction,
  abelianization bound for Exp6Group, and subgroup Exp2/Exp3 bridges
  toward Marshall Hall Jr. (1958)'s theorem that B(m,6) is finite.
  Pure Lean 4.37.0 (no Mathlib, zero sorry, zero native_decide, zero custom axioms).
-/
import CoreGroup
import Exp2
import Exp3
import Exp3Bm3
import Exp6
import Schreier

namespace BurnsideExp6
open BurnsideFiniteness

section ExtensionFiniteness
variable {G : Type u} [MyGroup G]

/-- A normal subgroup: closed under conjugation by every element of `G`. -/
structure NormalSubgrp (G : Type u) [MyGroup G] extends Subgrp G where
  conj_mem_normal : ∀ (g : G) {x : G}, carrier x → carrier (conj g x)

/-- Conjugation moves a normal subgroup element across any group element:
    `g * n = (conj g n) * g`. -/
theorem normal_mul_comm_coset (g n : G) : g * n = conj g n * g := by
  unfold conj
  rw [mul_assoc (g * n) g⁻¹ g, mul_left_inv, mul_one]

/-- Right-coset extension cover: all products `n * t` with `n ∈ nList`, `t ∈ T`. -/
def extCover (nList T : List G) : List G :=
  T.flatMap fun t => nList.map fun n => n * t

theorem extCover_length (nList T : List G) :
    (extCover nList T).length = T.length * nList.length := by
  unfold extCover
  induction T with
  | nil => simp
  | cons t ts ih =>
    simp [List.flatMap_cons, List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]

theorem extCover_mem_of_rep {N : Subgrp G} {nList T : List G}
    (hN : ∀ n : G, N.carrier n → n ∈ nList)
    {g t : G} (ht : t ∈ T) (hcos : N.carrier (g * t⁻¹)) :
    g ∈ extCover nList T := by
  have hn_mem : g * t⁻¹ ∈ nList := hN (g * t⁻¹) hcos
  have heq : (g * t⁻¹) * t = g := by
    rw [mul_assoc, mul_left_inv, mul_one]
  unfold extCover
  exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨g * t⁻¹, hn_mem, heq⟩⟩

/-- **Extension Cover Theorem**:
    If `N` is covered by `nList` and `T` is a finite list of right coset representatives
    of `N` in `G`, then `extCover nList T` covers all of `G` with length `|T| * |nList|`. -/
theorem extCover_mem {N : Subgrp G} {nList T : List G}
    (hN : ∀ n : G, N.carrier n → n ∈ nList)
    (hT : ∀ g : G, ∃ t ∈ T, N.carrier (g * t⁻¹))
    (g : G) : g ∈ extCover nList T := by
  rcases hT g with ⟨t, ht, hcos⟩
  exact extCover_mem_of_rep hN ht hcos

theorem ext_finite_card_bound {N : Subgrp G} {nList T : List G}
    (hN : ∀ n : G, N.carrier n → n ∈ nList)
    (hT : ∀ g : G, ∃ t ∈ T, N.carrier (g * t⁻¹)) :
    ∃ L : List G, L.length = nList.length * T.length ∧ ∀ g : G, g ∈ L := by
  refine ⟨extCover nList T, ?_, extCover_mem hN hT⟩
  rw [extCover_length, Nat.mul_comm]

/-- Subgroup-restricted extension cover: if `H` is covered modulo `N` by `T` and `N` is
    covered by `nList`, then `extCover nList T` covers `H`. -/
theorem ext_cover_subgrp {H N : Subgrp G} {nList T : List G}
    (hN : ∀ n : G, N.carrier n → n ∈ nList)
    (hT : ∀ h : G, H.carrier h → ∃ t ∈ T, N.carrier (h * t⁻¹))
    {h : G} (hh : H.carrier h) : h ∈ extCover nList T := by
  rcases hT h hh with ⟨t, ht, hcos⟩
  exact extCover_mem_of_rep hN ht hcos

/-- Group homomorphism between two `MyGroup` instances. -/
structure GroupHom (G : Type u) (Q : Type v) [MyGroup G] [MyGroup Q] where
  toFun : G → Q
  map_one : toFun 1 = 1
  map_mul : ∀ x y : G, toFun (x * y) = toFun x * toFun y

theorem GroupHom.map_inv {Q : Type v} [MyGroup Q] (φ : GroupHom G Q) (x : G) :
    φ.toFun x⁻¹ = (φ.toFun x)⁻¹ := by
  apply inv_eq_of_mul_eq_one
  rw [← φ.map_mul, mul_right_inv, φ.map_one]

/-- The kernel of a group homomorphism as a `NormalSubgrp G`. -/
def GroupHom.ker {Q : Type v} [MyGroup Q] (φ : GroupHom G Q) : NormalSubgrp G where
  carrier x := φ.toFun x = 1
  one_mem := φ.map_one
  mul_mem := by
    intro a b ha hb
    rw [φ.map_mul, ha, hb, one_mul]
  inv_mem := by
    intro a ha
    rw [φ.map_inv, ha, inv_one]
  conj_mem_normal := by
    intro g x hx
    unfold conj
    rw [φ.map_mul, φ.map_mul, hx, mul_one, φ.map_inv, mul_right_inv]

/-- **Quotient-Map Extension Finiteness**:
    If `φ : G → Q` is a homomorphism with finite kernel covered by `kList`,
    and `Q` is covered by `qList` with a section `sec : Q → G`, then `G` is covered
    by a list of length `kList.length * qList.length`. -/
theorem ext_of_hom_kernel_image {Q : Type v} [MyGroup Q]
    (φ : GroupHom G Q)
    (kList : List G) (hK : ∀ x : G, φ.toFun x = 1 → x ∈ kList)
    (qList : List Q) (hQ : ∀ q : Q, q ∈ qList)
    (sec : Q → G) (hsec : ∀ q : Q, φ.toFun (sec q) = q) :
    ∃ L : List G, L.length = kList.length * qList.length ∧ ∀ g : G, g ∈ L := by
  let T : List G := qList.map sec
  have hTlen : T.length = qList.length := List.length_map _
  have hT : ∀ g : G, ∃ t ∈ T, φ.ker.carrier (g * t⁻¹) := by
    intro g
    refine ⟨sec (φ.toFun g), List.mem_map.mpr ⟨φ.toFun g, hQ (φ.toFun g), rfl⟩, ?_⟩
    change φ.toFun (g * (sec (φ.toFun g))⁻¹) = 1
    rw [φ.map_mul, φ.map_inv, hsec (φ.toFun g), mul_right_inv]
  rcases ext_finite_card_bound (N := φ.ker.toSubgrp) hK hT with ⟨L, hLlen, hLmem⟩
  refine ⟨L, ?_, hLmem⟩
  rw [hLlen, hTlen]

end ExtensionFiniteness

/-! ## Abelian Exponent-6 Cover (`|G| ≤ 6^m`) -/
section Exp6Abelian
variable {G : Type u} [Exp6Group G]

/-- All exponent vectors of length `m` with digits in `{0, 1, 2, 3, 4, 5}`. -/
def base6Vectors : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 =>
    let rest := base6Vectors m
    (List.range 6).flatMap fun d => rest.map fun ds => d :: ds

theorem base6Vectors_length (m : Nat) : (base6Vectors m).length = 6 ^ m := by
  induction m with
  | zero => simp [base6Vectors]
  | succ m ih =>
    unfold base6Vectors
    have hflat : ∀ (ds : List Nat),
        (ds.flatMap fun d => (base6Vectors m).map fun v => d :: v).length =
        ds.length * (base6Vectors m).length := by
      intro ds
      induction ds with
      | nil => simp
      | cons d ds' ihd =>
        simp [List.flatMap_cons, List.length_append, List.length_map, ihd, Nat.succ_mul, Nat.add_comm]
    rw [hflat, List.length_range, ih, Nat.pow_succ, Nat.mul_comm]

theorem mem_base6Vectors_of_lt {m : Nat} {ds : List Nat}
    (hlen : ds.length = m) (hbound : ∀ d ∈ ds, d < 6) : ds ∈ base6Vectors m := by
  induction m generalizing ds with
  | zero =>
    cases ds with
    | nil => simp [base6Vectors]
    | cons _ _ => simp at hlen
  | succ m ih =>
    cases ds with
    | nil => simp at hlen
    | cons d ds' =>
      have hd : d < 6 := hbound d (List.Mem.head _)
      have hds' : ds' ∈ base6Vectors m :=
        ih (Nat.succ.inj hlen) (fun x hx => hbound x (List.Mem.tail _ hx))
      unfold base6Vectors
      exact List.mem_flatMap.mpr ⟨d, List.mem_range.mpr hd, List.mem_map.mpr ⟨ds', hds', rfl⟩⟩

/-- Evaluate a base-6 exponent vector over a generator list. -/
def evalBase6 : List G → List Nat → G
  | [], _ => 1
  | _, [] => 1
  | g :: gs, d :: ds => gpow g d * evalBase6 gs ds

/-- The finite cover list of length `6^m` for an `m`-generated abelian exponent-6 group. -/
def b6AbelianCover (gens : List G) : List G :=
  (base6Vectors gens.length).map (evalBase6 gens)

theorem b6AbelianCover_length (gens : List G) :
    (b6AbelianCover gens).length = 6 ^ gens.length := by
  unfold b6AbelianCover
  rw [List.length_map, base6Vectors_length]

theorem evalBase6_one (gens : List G) :
    evalBase6 gens (List.replicate gens.length 0) = 1 := by
  induction gens with
  | nil => rfl
  | cons g gs ih =>
    simp [List.replicate_succ, evalBase6, gpow_zero, one_mul, ih]

theorem evalBase6_mul_of_comm (hcomm : ∀ x y : G, x * y = y * x)
    (gens : List G) (ds₁ ds₂ : List Nat)
    (h1 : ds₁.length = gens.length) (h2 : ds₂.length = gens.length) :
    evalBase6 gens ds₁ * evalBase6 gens ds₂ =
    evalBase6 gens (List.zipWith (fun a b => (a + b) % 6) ds₁ ds₂) := by
  induction gens generalizing ds₁ ds₂ with
  | nil =>
    cases ds₁ with
    | cons _ _ => simp at h1
    | nil =>
      cases ds₂ with
      | cons _ _ => simp at h2
      | nil => simp [evalBase6, one_mul]
  | cons g gs ih =>
    cases ds₁ with
    | nil => simp at h1
    | cons d₁ ds₁' =>
      cases ds₂ with
      | nil => simp at h2
      | cons d₂ ds₂' =>
        have h1' : ds₁'.length = gs.length := Nat.succ.inj h1
        have h2' : ds₂'.length = gs.length := Nat.succ.inj h2
        simp only [evalBase6, List.zipWith_cons_cons]
        have hswap : evalBase6 gs ds₁' * gpow g d₂ = gpow g d₂ * evalBase6 gs ds₁' :=
          hcomm _ _
        calc (gpow g d₁ * evalBase6 gs ds₁') * (gpow g d₂ * evalBase6 gs ds₂')
            = gpow g d₁ * (evalBase6 gs ds₁' * gpow g d₂) * evalBase6 gs ds₂' := by
                simp only [mul_assoc]
          _ = gpow g d₁ * (gpow g d₂ * evalBase6 gs ds₁') * evalBase6 gs ds₂' := by
                rw [hswap]
          _ = (gpow g d₁ * gpow g d₂) * (evalBase6 gs ds₁' * evalBase6 gs ds₂') := by
                simp only [mul_assoc]
          _ = gpow g (d₁ + d₂) * evalBase6 gs (List.zipWith (fun a b => (a + b) % 6) ds₁' ds₂') := by
                rw [← gpow_add, ih ds₁' ds₂' h1' h2']
          _ = gpow g ((d₁ + d₂) % 6) * evalBase6 gs (List.zipWith (fun a b => (a + b) % 6) ds₁' ds₂') := by
                rw [exp6_gpow_mod6]

theorem zipWith_mod6_length (ds₁ ds₂ : List Nat) (h : ds₁.length = ds₂.length) :
    (List.zipWith (fun a b => (a + b) % 6) ds₁ ds₂).length = ds₁.length := by
  induction ds₁ generalizing ds₂ with
  | nil => simp
  | cons a as ih =>
    cases ds₂ with
    | nil => simp at h
    | cons b bs =>
      simp [List.zipWith_cons_cons, ih bs (Nat.succ.inj h)]

theorem zipWith_mod6_lt (ds₁ ds₂ : List Nat) :
    ∀ d ∈ List.zipWith (fun a b => (a + b) % 6) ds₁ ds₂, d < 6 := by
  induction ds₁ generalizing ds₂ with
  | nil => simp
  | cons a as ih =>
    cases ds₂ with
    | nil => simp
    | cons b bs =>
      intro d hd
      simp only [List.zipWith_cons_cons] at hd
      cases hd with
      | head => exact Nat.mod_lt _ (by omega)
      | tail _ h => exact ih bs d h

theorem evalBase6_gen (gens : List G) {s : G} (hs : s ∈ gens) :
    ∃ ds : List Nat, ds.length = gens.length ∧ (∀ d ∈ ds, d < 6) ∧ evalBase6 gens ds = s := by
  induction gens with
  | nil => cases hs
  | cons g gs ih =>
    cases hs with
    | head =>
      refine ⟨1 :: List.replicate gs.length 0, ?_, ?_, ?_⟩
      · simp
      · intro d hd
        cases hd with
        | head => omega
        | tail _ h =>
          have : d = 0 := List.eq_of_mem_replicate h
          omega
      · simp [evalBase6, gpow_one, evalBase6_one, mul_one]
    | tail _ hs' =>
      rcases ih hs' with ⟨ds, hlen, hlt, heval⟩
      refine ⟨0 :: ds, ?_, ?_, ?_⟩
      · simp [hlen]
      · intro d hd
        cases hd with
        | head => omega
        | tail _ h => exact hlt d h
      · simp [evalBase6, gpow_zero, one_mul, heval]

/-- Every element generated by `gens` in an abelian exponent-6 group lies in `b6AbelianCover gens`. -/
theorem exp6_abelian_cover_mem (hcomm : ∀ x y : G, x * y = y * x)
    (gens : List G) {x : G} (hx : InGen gens x) :
    x ∈ b6AbelianCover gens := by
  have hex : ∃ ds : List Nat,
      ds.length = gens.length ∧ (∀ d ∈ ds, d < 6) ∧ evalBase6 gens ds = x := by
    induction hx with
    | one =>
      refine ⟨List.replicate gens.length 0, List.length_replicate, ?_, evalBase6_one gens⟩
      intro d hd
      have : d = 0 := List.eq_of_mem_replicate hd
      omega
    | gen hs => exact evalBase6_gen gens hs
    | inv hs =>
      rcases evalBase6_gen gens hs with ⟨ds, hlen, hlt, heval⟩
      refine ⟨ds.map (fun d => (6 - d) % 6), ?_, ?_, ?_⟩
      · simp [hlen]
      · intro d hd
        rcases List.mem_map.mp hd with ⟨a, _, rfl⟩
        exact Nat.mod_lt _ (by omega)
      · have hprod : evalBase6 gens ds * evalBase6 gens (ds.map (fun d => (6 - d) % 6)) = 1 := by
          rw [evalBase6_mul_of_comm hcomm gens ds _ hlen (by simp [hlen])]
          have hzero : List.zipWith (fun a b => (a + b) % 6) ds
              (ds.map (fun d => (6 - d) % 6)) = List.replicate gens.length 0 := by
            clear heval hs hcomm
            induction ds generalizing gens with
            | nil =>
              cases gens with
              | nil => rfl
              | cons _ _ => simp at hlen
            | cons a as ih =>
              cases gens with
              | nil => simp at hlen
              | cons g gs =>
                have ha : a < 6 := hlt a (List.Mem.head _)
                have hz : (a + (6 - a) % 6) % 6 = 0 := by omega
                simp [List.zipWith_cons_cons, hz, List.replicate_succ,
                  ih gs (Nat.succ.inj hlen) (fun y hy => hlt y (List.Mem.tail _ hy))]
          rw [hzero, evalBase6_one]
        rw [heval] at hprod
        exact inv_eq_of_mul_eq_one hprod
    | mul _ _ ihx ihy =>
      rcases ihx with ⟨ds₁, hlen₁, _, hev₁⟩
      rcases ihy with ⟨ds₂, hlen₂, _, hev₂⟩
      refine ⟨List.zipWith (fun a b => (a + b) % 6) ds₁ ds₂, ?_, ?_, ?_⟩
      · rw [zipWith_mod6_length ds₁ ds₂ (by rw [hlen₁, hlen₂]), hlen₁]
      · exact zipWith_mod6_lt ds₁ ds₂
      · rw [← evalBase6_mul_of_comm hcomm gens ds₁ ds₂ hlen₁ hlen₂, hev₁, hev₂]
  rcases hex with ⟨ds, hlen, hlt, heval⟩
  unfold b6AbelianCover
  exact List.mem_map.mpr ⟨ds, mem_base6Vectors_of_lt hlen hlt, heval⟩

/-- **Abelian Exponent-6 Finiteness**: `|⟨gens⟩| ≤ 6 ^ gens.length`. -/
theorem exp6_abelian_finite_bound (hcomm : ∀ x y : G, x * y = y * x) (gens : List G) :
    ∃ L : List G, L.length = 6 ^ gens.length ∧ ∀ x : G, InGen gens x → x ∈ L :=
  ⟨b6AbelianCover gens, b6AbelianCover_length gens, fun _ hx => exp6_abelian_cover_mem hcomm gens hx⟩

end Exp6Abelian

/-! ## Subgroup Exponent-2 and Exponent-3 Bridges for Hall (1958) -/
section SubgrpBridges
variable {G : Type u} [MyGroup G]

/-- Any subgroup `H` of `G` forms a `MyGroup` on the subtype `{ x : G // H.carrier x }`. -/
@[instance_reducible]
def subgrpMyGroup (H : Subgrp G) : MyGroup { x : G // H.carrier x } where
  mul a b := ⟨a.val * b.val, H.mul_mem a.property b.property⟩
  one := ⟨1, H.one_mem⟩
  inv a := ⟨a.val⁻¹, H.inv_mem a.property⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  mul_left_inv a := Subtype.ext (mul_left_inv a.val)

/-- A subgroup whose elements satisfy `x * x = 1` carries an `Exp2Group` instance. -/
@[instance_reducible]
def subgrpExp2Group (H : Subgrp G) (hsq : ∀ x : G, H.carrier x → x * x = 1) :
    Exp2Group { x : G // H.carrier x } where
  toMyGroup := subgrpMyGroup H
  sq_eq_one a := Subtype.ext (hsq a.val a.property)

/-- A subgroup whose elements satisfy `x^3 = 1` carries an `Exp3Group` instance. -/
@[instance_reducible]
def subgrpExp3Group (H : Subgrp G) (hcb : ∀ x : G, H.carrier x → gpow x 3 = 1) :
    Exp3Group { x : G // H.carrier x } where
  toMyGroup := subgrpMyGroup H
  cube_eq_one a := by
    apply Subtype.ext
    have h1 : a.val * (a.val * a.val) = 1 := by
      rw [← gpow_three]
      exact hcb a.val a.property
    exact h1

end SubgrpBridges

/-! ## Hall (1958) `B(m, 6)` Exponent and Order Arithmetic -/

/-- Hall's exponent `a(m) = 1 + (m - 1) * |B(m, 3)|_upper = 1 + (m - 1) * 3^{m + C(m,2) + C(m,3)}`. -/
def hallA (m : Nat) : Nat :=
  1 + (m - 1) * 3 ^ (m + m * (m - 1) / 2 + m * (m - 1) * (m - 2) / 6)

/-- Hall's exponent `b(m) = 1 + (m - 1) * |B(m, 2)| = 1 + (m - 1) * 2^m`. -/
def hallB (m : Nat) : Nat :=
  1 + (m - 1) * 2 ^ m

/-- Hall's exponent of `3` in `|B(m, 6)|`: `b + C(b, 2) + C(b, 3)` where `b = hallB m`. -/
def hallExp3 (m : Nat) : Nat :=
  let b := hallB m
  b + b * (b - 1) / 2 + b * (b - 1) * (b - 2) / 6

/-- Hall's (1958) exact order formula `|B(m, 6)| = 2 ^ hallA(m) * 3 ^ hallExp3(m)`. -/
def hallExp6Order (m : Nat) : Nat :=
  2 ^ (hallA m) * 3 ^ (hallExp3 m)

/-- For `m = 2`, Hall's formula yields `|B(2, 6)| = 2^28 * 3^25`. -/
theorem hallExp6Order_m2 :
    hallA 2 = 28 ∧ hallB 2 = 5 ∧ hallExp3 2 = 25 ∧ hallExp6Order 2 = 2 ^ 28 * 3 ^ 25 := by
  decide

end BurnsideExp6

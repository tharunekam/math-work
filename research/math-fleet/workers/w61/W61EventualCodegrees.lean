/- SPDX-License-Identifier: Apache-2.0 -/
import W61DiagonalBlockHits

namespace W61EventualCodegrees

open Ordinal Set W19PrincipalResidual W19NeighborhoodPruning

universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

/-- A set of order type at least θ·ω carries countably many disjoint blocks
of order type at least θ. -/
theorem split_omega (N : Set V) (θ : Ordinal.{u}) (large : θ * ω ≤ typeLT N) :
    ∃ B : ℕ → Set V, (∀ i, B i ⊆ N) ∧ (∀ i, θ ≤ typeLT (B i)) ∧
      ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  let J := (ω : Ordinal.{u}).ToType
  let X := θ.ToType
  let P := J ×ₗ X
  let rel : ((· < ·) : P → P → Prop) ≃r
      Prod.Lex ((· < ·) : J → J → Prop) ((· < ·) : X → X → Prop) := ⟨ofLex,Iff.rfl⟩
  have size : typeLT P = θ * ω := by rw [rel.ordinalType_congr,type_prod_lex,type_toType,type_toType]
  obtain ⟨f⟩ := type_le_iff'.mp (size.le.trans large)
  have rows (i : ℕ) : ∃ j : J, typein ((· < ·) : J → J → Prop) j = (i : Ordinal.{u}) := by
    apply typein_surj
    exact (natCast_lt_omega0 i).trans_eq (type_toType _).symm
  choose row index using rows
  have rowInj : Function.Injective row := by
    intro i j eq
    have casts : (i : Ordinal.{u}) = (j : Ordinal.{u}) := by rw [← index i, ← index j, eq]
    exact_mod_cast casts
  let pt (i : ℕ) (x : X) : V := (f (toLex (row i,x))).val
  let B (i : ℕ) := Set.range (pt i)
  refine ⟨B,?_,?_,?_⟩
  · rintro i _ ⟨x,rfl⟩
    exact (f (toLex (row i,x))).property
  · intro i
    let inc (x : X) : B i := ⟨pt i x,⟨x,rfl⟩⟩
    exact (type_toType _).ge.trans (monoBound inc
      (fun _ _ h => f.map_rel_iff.mpr (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,h⟩))))
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
    have same := f.injective (Subtype.ext eq)
    exact ne (rowInj (congrArg (fun p : P => (ofLex p).1) same).symm)

abbrev Common (G : SimpleGraph V) (S : Set V) (v y : V) :=
  {x : V // x ∈ S ∧ G.Adj v x ∧ G.Adj x y}

/-- On every countable double omega power with nonzero inner exponent, a
triangle-free countergraph has a full set of centers on which the finite
codegrees exceed each fixed threshold eventually along the endpoint order.
All common neighbors are in the original full reservoir. Each individual
vertex has bounded adjacency on the same set of endpoints. -/
theorem simultaneous [Countable V] [Nonempty V] {γ : Ordinal.{u}} (nz : γ ≠ 0)
    (hV : typeLT V = ω ^ (ω ^ γ)) (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (S : Set V) (hS : typeLT S = typeLT V)
    (no : ∀ I ⊆ S, G.IsIndepSet I → typeLT I ≠ typeLT V) :
    ∃ W ⊆ S, typeLT W = typeLT V ∧
      (∀ v ∈ W, ∀ k : ℕ, ∃ z : V, ∀ y ∈ W, z < y →
        v ≠ y ∧ Nonempty (Fin k ↪ Common G S v y)) ∧
      (∀ v : V, ∃ z : V, ∀ y ∈ W, z < y → ¬ G.Adj v y) := by
  classical
  obtain ⟨R,hRS,hR,θ,hθ,applyBlocks⟩ :=
    W61DiagonalBlockHits.eventually_hits_blocks hV G tri S hS no
  have wide : ω < typeLT V := by
    rw [hV]
    simpa only [opow_one] using
      ((isNormal_opow one_lt_omega0).strictMono (one_lt_opow.mpr ⟨one_lt_omega0,nz⟩))
  have proper : θ * ω < typeLT V :=
    (isPrincipal_mul_omega0_opow_opow γ (hθ.trans_eq hV) (wide.trans_eq hV)).trans_eq hV.symm
  let H := R \ (R \ high G R (θ * ω))
  have full : typeLT H = typeLT V :=
    (delete_small hV R (hR.trans hV) _ ((low_small nz hV proper G R
      (fun I hi => no I (hi.trans hRS))).trans_eq hV)).trans hV.symm
  have hHR : H ⊆ R := fun _ hx => hx.1
  have rich (v : H) : θ * ω ≤ typeLT (R ∩ G.neighborSet v.val : Set V) := by
    by_contra bad
    exact v.property.2 ⟨v.property.1,fun hv => bad hv.2⟩
  choose blocks inside mass apart using fun v : H => split_omega _ θ (rich v)
  have : Nonempty H := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [full,hV]; exact opow_ne_zero _ omega0_ne_zero)
  obtain ⟨test,surj⟩ := exists_surjective_nat (H × ℕ)
  let B (n : ℕ) := blocks (test n).1 (test n).2
  have good (n : ℕ) : B n ⊆ R ∧ G.IsIndepSet (B n) ∧ θ ≤ typeLT (B n) := by
    let v := (test n).1
    let j := (test n).2
    exact ⟨(inside v j).trans inter_subset_left,fun _ hx _ hy hne =>
      G.isIndepSet_neighborSet_of_triangleFree tri v.val
        (inside v j hx).2 (inside v j hy).2 hne,mass v j⟩
  obtain ⟨W,hWH,hW,hits,bounded⟩ := applyBlocks B good H hHR full
  refine ⟨W,(hWH.trans hHR).trans hRS,hW,?_,bounded⟩
  intro v hv k
  let center : H := ⟨v,hWH hv⟩
  have one (i : ℕ) : ∃ z : V, ∀ y ∈ W, z < y →
      ∃ x ∈ blocks center i, G.Adj x y := by
    obtain ⟨n,h⟩ := surj (center,i)
    simpa only [B,h] using hits n
  have allFirst (n : ℕ) : ∃ z : V, ∀ y ∈ W, z < y → v < y ∧
      ∀ i < n, ∃ x ∈ blocks center i, G.Adj x y := by
    induction n with
    | zero => exact ⟨v,fun _ _ h => ⟨h,fun i hi => (Nat.not_lt_zero i hi).elim⟩⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := one n
      refine ⟨max a b,?_⟩
      intro y hy after
      have earlier := ha y hy ((le_max_left _ _).trans_lt after)
      refine ⟨earlier.1,?_⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact earlier.2 i hlt
      · exact hb y hy ((le_max_right _ _).trans_lt after)
  obtain ⟨z,hz⟩ := allFirst k
  refine ⟨z,?_⟩
  intro y hy after
  obtain ⟨later,h⟩ := hz y hy after
  choose witness inBlock edge using fun i : Fin k => h i.val i.isLt
  refine ⟨later.ne,⟨⟨fun i => ⟨witness i,hRS (inside center i.val (inBlock i)).1,
    (inside center i.val (inBlock i)).2,edge i⟩,?_⟩⟩⟩
  intro i j eq
  by_contra ne
  have heq : witness i = witness j := congrArg Subtype.val eq
  exact Set.disjoint_left.mp (apart center i.val j.val (fun h => ne (Fin.ext h)))
    (inBlock i) (heq ▸ inBlock j)

end W61EventualCodegrees

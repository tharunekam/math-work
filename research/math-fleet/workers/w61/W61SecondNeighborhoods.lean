/- SPDX-License-Identifier: Apache-2.0 -/
import W61EventualCodegrees
import W61FractionalSuborders

/-! Exact second neighborhoods in a triangle-free ordinal graph.
In a full suborder containing no full independent set, each of a full set
of centers sees a full tail at distance exactly two, using intermediate
vertices within the original suborder. Consequently a positive fractional
marginal bound may vary with the center and still force a full independent
suborder. -/

namespace W61SecondNeighborhoods

open Set Ordinal Cardinal W61FractionalCompact
open scoped ENNReal

universe u
variable {V : Type u}

/-- Two-edge distance within S, viewed as a set of ambient vertices. -/
def sphereIn (G : SimpleGraph V) (S : Set V) (v : V) : Set V :=
  {y | y ∈ S ∧ y ≠ v ∧ ¬ G.Adj y v ∧ ∃ x ∈ S, G.Adj y x ∧ G.Adj x v}

variable [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]

/-- A common full set supplies centers whose exact second neighborhoods
within S all contain full tails of that set. -/
theorem full_spheres {γ : Ordinal.{u}} (nz : γ ≠ 0)
    (hV : typeLT V = ω ^ (ω ^ γ)) (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (S : Set V) (hS : typeLT S = typeLT V)
    (no : ∀ I ⊆ S, G.IsIndepSet I → typeLT I ≠ typeLT V) :
    ∃ W ⊆ S, typeLT W = typeLT V ∧ ∀ v ∈ W, ∃ z : V,
      (∀ y ∈ W, z < y → y ∈ sphereIn G S v) ∧ typeLT (sphereIn G S v) = typeLT V := by
  classical
  let : NoMaxOrder V := isSuccPrelimit_type_lt_iff.mp (hV ▸
    (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit)
  obtain ⟨W,hWS,hW,fans,bounded⟩ := W61EventualCodegrees.simultaneous nz hV G tri S hS no
  refine ⟨W,hWS,hW,?_⟩
  intro v hv
  obtain ⟨a,ha⟩ := fans v hv 1
  obtain ⟨b,hb⟩ := bounded v
  let z := max a b
  have tail (y : V) (hy : y ∈ W) (after : z < y) : y ∈ sphereIn G S v := by
    obtain ⟨ne,⟨f⟩⟩ := ha y hy ((le_max_left _ _).trans_lt after)
    let x := f (0 : Fin 1)
    exact ⟨hWS hy,ne.symm,fun adj => hb y hy ((le_max_right _ _).trans_lt after) adj.symm,
      x.val,x.property.1,x.property.2.2.symm,x.property.2.1.symm⟩
  have sub : W \ Set.Iic z ⊆ sphereIn G S v :=
    fun y hy => tail y hy.1 (lt_of_not_ge hy.2)
  have mass := W19NeighborhoodPruning.delete_small hV W (hW.trans hV) (Set.Iic z)
    ((W19NeighborhoodPruning.bounded_prefix_small z).trans_eq hV)
  exact ⟨z,tail,le_antisymm (type_set_le _) ((mass.trans hV.symm).ge.trans (Ordinal.type_mono sub))⟩

/-- Independent copies follow even if the positive uniform marginal bound
on finite subsets of the local sphere depends on its center. -/
theorem independent_of_sphere_marginals {γ : Ordinal.{u}} (nz : γ ≠ 0)
    (hV : typeLT V = ω ^ (ω ^ γ)) (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (S : Set V) (hS : typeLT S = typeLT V)
    (cover : ∀ v ∈ S, ∃ ε : ℝ≥0∞, 0 < ε ∧ FiniteMarginals (G.induce (sphereIn G S v)) ε) :
    ∃ I ⊆ S, G.IsIndepSet I ∧ typeLT I = typeLT V := by
  classical
  by_contra! no
  obtain ⟨W,hWS,hW,spheres⟩ := full_spheres nz hV G tri S hS no
  have nonempty : Nonempty W := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [hW,hV]; exact opow_ne_zero _ omega0_ne_zero)
  obtain ⟨v⟩ := nonempty
  obtain ⟨_,_,full⟩ := spheres v.val v.property
  obtain ⟨ε,pos,marg⟩ := cover v.val (hWS v.property)
  have countPower : ((ω : Ordinal.{u}) ^ (ω ^ γ)).card ≤ ℵ₀ := by
    rw [← hV,Ordinal.card_type]
    exact Cardinal.mk_le_aleph0
  have count := (W19OrdinalFrontier.countable_omega_power_iff (ω ^ γ)).mp countPower
  obtain ⟨J,ind,rank⟩ := W61FractionalRamsey.independent_of_finite_marginals count
    (full.trans hV) (G.induce (sphereIn G S v.val)) ε pos marg
  let f (x : J) : V := x.val.val
  let I := Set.range f
  apply no I
  · rintro _ ⟨x,rfl⟩
    exact x.val.property.1
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy
    exact ind x.property y.property (fun eq => hxy (congrArg Subtype.val eq))
  · let incl (x : J) : I := ⟨f x,x,rfl⟩
    exact le_antisymm (type_set_le _) ((rank.trans full).ge.trans
      (W19NeighborhoodPruning.monoBound incl (fun _ _ h => h)))

end W61SecondNeighborhoods

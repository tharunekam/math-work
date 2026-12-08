import LimitOrdinalDeletion
import RaylessComponentInduction
import CanonicalEHM

/-! Component bounds on full suborders of rayless graphs at limit ordinals. -/

namespace OrdinalRay

open Erdos601 Ordinal Set SimpleGraph

/-- In a rayless graph on *any* zero or limit ordinal, there is a full
suborder all of whose induced connected components are short. -/
theorem full_suborder_short_components_of_prelimit {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (no : ¬ HasRay G) (lim : Order.IsSuccPrelimit (typeLT V)) :
    ∃ S : Set V, typeLT S = typeLT V ∧ ∀ k : (G.induce S).ConnectedComponent,
      typeLT (inducedComponentSet G S k) < typeLT V := by
  classical
  by_contra missing
  let P (S : Set V) := typeLT S < typeLT V
  have pieces : ClosedUnderComponents G P := by
    intro S all
    exact lt_of_le_of_ne (Ordinal.type_set_le S) (fun eq => missing ⟨S,eq,all⟩)
  have add (S : Set V) (v : V) (small : P (S \ {v})) : P S := by
    apply lt_of_le_of_ne (Ordinal.type_set_le S)
    intro full
    have eq := typeLT_delete_one_of_prelimit S (full ▸ lim) v
    exact small.ne (eq.trans full)
  have short : typeLT (Set.univ : Set V) < typeLT V := rayless_component_induction G no P pieces add Set.univ
  exact short.ne OMA.Erdos601EHM.typeLT_univ

/-- A canonical point partition asks for a full order copy on which an
arbitrary coloring is constant or injective. The color set is unrestricted. -/
def CanonicalPointPartition (α : Ordinal.{0}) : Prop :=
  ∀ (I : Type) (c : α.ToType → I), ∃ T : Set α.ToType, typeLT T = α ∧
    ((∃ i, ∀ x ∈ T, c x = i) ∨ Set.InjOn c T)

/-- A constant-or-injective point partition property suffices for Erdős 601
at every limit ordinal. The color of a point is its connected component
in a full suborder whose components are all short. -/
theorem partition_of_canonical_points {α : Ordinal.{0}} (lim : Order.IsSuccPrelimit α)
    (good : CanonicalPointPartition α) : HasPathOrIndepSetOfType α := by
  classical
  intro G
  by_cases ray : HasRay G
  · exact Or.inl ray
  · obtain ⟨S,size,short⟩ := full_suborder_short_components_of_prelimit G ray (by simpa only [Ordinal.type_toType] using lim)
    have full : typeLT S = α := size.trans (Ordinal.type_toType α)
    obtain ⟨iso⟩ := OMA.Erdos601EHM.exists_orderIso_toType full
    let f (x : α.ToType) : α.ToType := (iso.symm x).val
    have mono : StrictMono f := fun _ _ h => iso.symm.strictMono h
    let H := G.induce S
    let c (x : α.ToType) := H.connectedComponentMk (iso.symm x)
    obtain ⟨T,order,one | inj⟩ := good _ c
    · obtain ⟨k,hk⟩ := one
      have sub : f '' T ⊆ inducedComponentSet G S k := by
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨iso.symm x,hk x hx,rfl⟩
      have le := OMA.Erdos601EHM.typeLT_mono_subset sub
      rw [OMA.Erdos601EHM.typeLT_image_strictMono mono,order] at le
      exact ((short k).not_ge ((Ordinal.type_toType α).le.trans le)).elim
    · refine Or.inr ⟨f '' T,?_,(OMA.Erdos601EHM.typeLT_image_strictMono mono T).trans order⟩
      apply (isIndepSet_iff G).mpr
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ diff edge
      have same : c x = c y := SimpleGraph.ConnectedComponent.sound (show H.Adj (iso.symm x) (iso.symm y) from edge).reachable
      exact diff (congrArg f (inj hx hy same))

/-- At a negative limit ordinal one equivalence relation has only short
classes and only short partial transversals. -/
theorem negative_limit_has_bad_point_partition {α : Ordinal.{0}} (lim : Order.IsSuccPrelimit α)
    (bad : ¬ HasPathOrIndepSetOfType α) :
    ∃ (I : Type) (c : α.ToType → I), (∀ i, typeLT {x | c x = i} < α) ∧
      ∀ T : Set α.ToType, Set.InjOn c T → typeLT T < α := by
  classical
  have failure : ¬ CanonicalPointPartition α := fun good => bad (partition_of_canonical_points lim good)
  unfold CanonicalPointPartition at failure
  obtain ⟨I,hI⟩ := not_forall.mp failure
  obtain ⟨c,hc⟩ := not_forall.mp hI
  have le (S : Set α.ToType) : typeLT S ≤ α := (Ordinal.type_set_le S).trans_eq (Ordinal.type_toType α)
  refine ⟨I,c,fun i => lt_of_le_of_ne (le _) ?_,fun T inj => lt_of_le_of_ne (le T) ?_⟩
  · intro eq
    exact hc ⟨_,eq,Or.inl ⟨i,fun _ h => h⟩⟩
  · intro eq
    exact hc ⟨T,eq,Or.inr inj⟩

end OrdinalRay

#print axioms OrdinalRay.full_suborder_short_components_of_prelimit
#print axioms OrdinalRay.partition_of_canonical_points
#print axioms OrdinalRay.negative_limit_has_bad_point_partition

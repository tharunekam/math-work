import FieldTablesPrefix
import FieldQuotaOrient

namespace Erdos132.FieldTables
open Finset
open Erdos132.FieldSpoke (Model)
open Erdos132.PlanarGram (Plane)

noncomputable def splitEdges (m : Model) (x : Nat → Plane) (sites : Finset Plane) (key : Plane → Nat) :
    List (Plane × Plane) :=
  (coreEdges m x++crossEdges m x sites.toList)++FieldQuota.oriented sites key

private theorem perm_of_cover_length {α : Type*} [DecidableEq α] (L : List α) (S : Finset α)
    (covers : ∀ x∈S, x∈L) (cardinality : L.length=S.card) : L.Perm S.toList := by
  have sub : S⊆L.toFinset := fun x hx => List.mem_toFinset.mpr (covers x hx)
  have sets : S=L.toFinset := eq_of_subset_of_card_le sub
    (L.toFinset_card_le.trans cardinality.le)
  have n : L.toFinset.card=L.length := by rw [←sets,cardinality]
  have nd : (L : Multiset α).Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp n
  apply (List.perm_ext_iff_of_nodup (by simpa using nd) (by simp)).2
  intro x
  simp only [Finset.mem_toList,sets,List.mem_toFinset]

private theorem cross_length (m : Model) (x : Nat → Plane) (ps : List Plane) :
    (crossEdges m x ps).length=ps.length*m.n := by
  induction ps with
  | nil => simp [crossEdges]
  | cons p ps ih =>
    change (rowEdges m x p++crossEdges m x ps).length=_
    rw [List.length_append,ih]
    simp [rowEdges,Nat.succ_mul,Nat.add_comm]

theorem partition_complete (A sites : Finset Plane) (m : Model) (x : Nat → Plane)
    (key : Plane → Nat) (inj : Set.InjOn key (sites : Set Plane))
    (sizeA : A.card=11) (sizeOut : sites.card=11-m.n)
    (sizeCore : m.n=6 ∨ m.n=7 ∨ m.n=8 ∨ m.n=9)
    (complete : ∀ p∈A, p∈sites ∨ ∃ i<m.n, x i=p)
    (indexed : FieldQuota.PairIndices.paletteOK m=true) :
    let L := splitEdges m x sites key
    (L++L.map Prod.swap).Perm A.offDiag.toList := by
  classical
  let L := splitEdges m x sites key
  let outer := FieldQuota.oriented sites key
  have op := FieldQuota.orientations_complete sites key inj
  have core_in {i j : Nat} (ij : i<j) (jn : j<m.n) : (x i,x j)∈L := by
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(i,j),core_mem.mpr ⟨ij,jn⟩,rfl⟩
  have cross_in {v : Plane} (hv : v∈sites) {i : Nat} (hi : i<m.n) : (v,x i)∈L := by
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨v,by simpa using hv,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩
  have outer_in {e : Plane × Plane} (he : e∈outer) : e∈L :=
    List.mem_append_right _ he
  apply perm_of_cover_length
  · rintro ⟨u,v⟩ e
    obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp e
    have side : (u,v)∈L ∨ (v,u)∈L := by
      rcases complete u hu with uOut|⟨i,hi,rfl⟩ <;> rcases complete v hv with vOut|⟨j,hj,rfl⟩
      · have he : (u,v)∈sites.offDiag.toList := by simpa using mem_offDiag.mpr ⟨uOut,vOut,ne⟩
        rcases List.mem_append.mp (op.mem_iff.mpr he) with a|b
        · exact Or.inl (outer_in a)
        · obtain ⟨w,hw,eq⟩ := List.mem_map.mp b
          have : w=(v,u) := by simpa using congrArg Prod.swap eq
          exact Or.inr (outer_in (this ▸ hw))
      · exact Or.inl (cross_in uOut hj)
      · exact Or.inr (cross_in vOut hi)
      · have diff : i≠j := fun h => ne (congrArg x h)
        rcases lt_or_gt_of_ne diff with ij|ji
        · exact Or.inl (core_in ij hj)
        · exact Or.inr (core_in ji hi)
    rcases side with a|b
    · exact List.mem_append_left _ a
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(v,u),b,rfl⟩)
  · have ordering := (FieldQuota.PairIndices.colour_bounds indexed).2.1
    have packed : (FieldQuota.PairIndices.pairs m.n).map (FieldQuota.PairIndices.offset m.n)=
        List.range (m.n*(m.n-1)/2) := of_decide_eq_true ordering
    have nc : (coreEdges m x).length=m.n*(m.n-1)/2 := by
      simpa [coreEdges] using congrArg List.length packed
    have eo := op.length_eq
    simp only [List.length_append,List.length_map,Finset.length_toList,Finset.offDiag_card] at eo
    change (L++L.map Prod.swap).length=A.offDiag.card
    simp only [L,splitEdges,List.length_append,List.length_map,nc,cross_length,Finset.length_toList,
      Finset.offDiag_card,sizeA]
    rcases sizeCore with n|n|n|n <;> simp [sizeOut,n] at eo ⊢ <;> omega

end Erdos132.FieldTables
#print axioms Erdos132.FieldTables.partition_complete

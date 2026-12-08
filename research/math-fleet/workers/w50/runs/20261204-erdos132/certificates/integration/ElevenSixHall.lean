import ElevenSixLeaf
import Mathlib.Combinatorics.Hall.Finite

namespace Erdos132.ElevenSixMaximum
open Finset Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables (avoids)
open Erdos132.DiameterIndependentHalf (nbr Upper)

private theorem insert_free {S : Finset Plane} {a : Plane} {d : ℝ}
    (free : avoids S d) (miss : ∀ b∈S,dist a b≠d) : avoids (insert a S) d := by
  intro u hu v hv ne
  rcases Finset.mem_insert.mp hu with rfl|uH
  · rcases Finset.mem_insert.mp hv with rfl|vH
    · exact (ne rfl).elim
    · exact miss _ vH
  · rcases Finset.mem_insert.mp hv with rfl|vH
    · simpa only [dist_comm u a] using miss u uH
    · exact free u uH v vH ne

/-- Hall's neighbourhood inequality is exactly the maximum-core bound on
the leaf together with the selected left sites and the nonneighbouring right sites. -/
theorem hall_four {A L R : Finset Plane} {a b : Plane} {d : ℝ}
    (ha : a∈A) (lA : L⊆A) (rA : R⊆A) (dis : Disjoint L R)
    (aL : a∉L) (aR : a∉R) (bL : b∉L) (bR : b∉R)
    (lf : avoids L d) (rf : avoids R d) (rightSize : R.card=5)
    (leaf : ∀ z∈A, dist a z=d → z=b) (cap : ∀ T⊆A, avoids T d → T.card≤6) :
    ∃ g : L → Plane, Function.Injective g ∧ ∀ u, g u∈R ∧ dist (u:Plane) (g u)=d := by
  classical
  let N (u : L) := R.filter (fun v => dist (u:Plane) v=d)
  have hall (T : Finset L) : T.card≤(T.biUnion N).card := by
    let U := T.map (Function.Embedding.subtype (fun z => z∈L))
    let W := R\(T.biUnion N)
    have uL : U⊆L := by
      intro z hz
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hz
      exact u.property
    have wR : W⊆R := Finset.sdiff_subset
    have nr : T.biUnion N⊆R := by
      intro z hz
      obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp hu).1
    have unionA : U∪W⊆A := Finset.union_subset (uL.trans lA) (wR.trans rA)
    have disuw : Disjoint U W := Finset.disjoint_left.mpr fun _ hu hw =>
      Finset.disjoint_left.mp dis (uL hu) (wR hw)
    have cross {z v : Plane} (hu : z∈U) (hw : v∈W) : dist z v≠d := by
      obtain ⟨u,ut,rfl⟩ := Finset.mem_map.mp hu
      intro e
      exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_biUnion.mpr
        ⟨u,ut,Finset.mem_filter.mpr ⟨wR hw,e⟩⟩)
    have safe : avoids (U∪W) d := by
      intro z hz v hv ne
      rcases Finset.mem_union.mp hz with zu|zw <;> rcases Finset.mem_union.mp hv with vu|vw
      · exact lf _ (uL zu) _ (uL vu) ne
      · exact cross zu vw
      · simpa only [dist_comm z v] using cross vu zw
      · exact rf _ (wR zw) _ (wR vw) ne
    have outside : a∉U∪W := by
      intro h
      rcases Finset.mem_union.mp h with hu|hw
      · exact aL (uL hu)
      · exact aR (wR hw)
    have bOut : b∉U∪W := by
      intro h
      rcases Finset.mem_union.mp h with hu|hw
      · exact bL (uL hu)
      · exact bR (wR hw)
    have ext := insert_free safe (fun z hz e => bOut ((leaf z (unionA hz) e) ▸ hz))
    have bound := cap _ (Finset.insert_subset_iff.mpr ⟨ha,unionA⟩) ext
    rw [Finset.card_insert_of_notMem outside,Finset.card_union_of_disjoint disuw] at bound
    have uc : U.card=T.card := Finset.card_map _
    have wc : W.card+(T.biUnion N).card=R.card := Finset.card_sdiff_add_card_eq_card nr
    omega
  obtain ⟨g,inj,hit⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨g,inj,fun u => Finset.mem_filter.mp (hit u)⟩

end Erdos132.ElevenSixMaximum
#print axioms Erdos132.ElevenSixMaximum.hall_four

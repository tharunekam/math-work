/- Append after LongerPairCover.lean. -/
namespace Erdos132.ExtremeLayerSupport
open Finset Erdos132.RankOneInner
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

noncomputable def nonisolatedSites (X : Finset Plane) (d : ℝ) : Finset Plane :=
  X.filter (fun x => (neighbors X d x).Nonempty)

/-- Saturation in the one-outlier estimate identifies the entire class
of nonisolates and forces every remaining core-isolate to be a d-leaf of a. -/
theorem equality_of_popular_one_outlier {X : Finset Plane} {a : Plane} {d : ℝ}
    (hd : 0<d) (absent : a ∉ X) (diam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ d)
    (popular : (insert a X).card < pairMultiplicity (insert a X) d) :
    pairMultiplicity (insert a X) d = (insert a X).card+1 ∧
    pairMultiplicity X d = (nonisolatedSites X d).card ∧
    ((nonisolatedSites X d).filter (fun x => dist x a=d)).card = 2 ∧
    ∀ x ∈ X \ nonisolatedSites X d, neighbors (insert a X) d x = {a} := by
  classical
  let P := nonisolatedSites X d
  let I := X\P
  have sub : P ⊆ X := filter_subset _ _
  have part : P∪I=X := union_sdiff_of_subset sub
  have cards : I.card+P.card=X.card := card_sdiff_add_card_eq_card sub
  have graph : (X.offDiag.filter (fun p => dist p.1 p.2=d)).card ≤ 2*P.card := by
    have all : X.offDiag.filter (fun p => dist p.1 p.2=d) ⊆
        P.offDiag.filter (fun p => dist p.1 p.2=d) := by
      rintro ⟨x,y⟩ h
      obtain ⟨off,xy⟩ := mem_filter.mp h
      obtain ⟨xs,ys,ne⟩ := mem_offDiag.mp off
      have xp : x ∈ P := mem_filter.mpr ⟨xs,⟨y,mem_filter.mpr ⟨ys,(dist_comm y x).trans xy⟩⟩⟩
      have yp : y ∈ P := mem_filter.mpr ⟨ys,⟨x,mem_filter.mpr ⟨xs,xy⟩⟩⟩
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨xp,yp,ne⟩,xy⟩
    exact (card_le_card all).trans (diameter_arcs hd (fun x hx y hy => diam x (sub hx) y (sub hy)))
  have contacts : (P.filter (fun x => dist x a=d)).card ≤ 2 := by
    have same : P.filter (fun x => dist x a=d) =
        X.filter (fun x => dist x a=d ∧ (neighbors X d x).Nonempty) := by
      ext x
      simp only [P,nonisolatedSites,mem_filter]
      tauto
    rw [same]
    exact contacts_nonisolates hd absent diam
  have unionHub : X∪{a}=insert a X := by ext x; simp [or_comm]
  have dis : Disjoint X {a} := by
    apply disjoint_left.mpr
    intro x xs hx
    exact absent ((mem_singleton.mp hx) ▸ xs)
  have block := incidences_block dis d
  rw [unionHub,incidences_self _ hd,incidences_self X hd] at block
  have hubZero : incidences {a} {a} d = 0 := by simp [incidences,hd.ne,hd.ne']
  rw [hubZero,Nat.add_zero] at block
  have splitX := incidences_union {a} d (show Disjoint P I from disjoint_sdiff)
  rw [part,incidences_swap X {a},incidences_swap P {a},incidences_swap I {a}] at splitX
  have hubCount (B : Finset Plane) : incidences {a} B d = (B.filter (fun x => dist x a=d)).card := by
    simp only [incidences,sum_singleton]
    congr 1
    ext x
    simp only [mem_filter]
    rw [dist_comm a x]
  rw [hubCount,hubCount,hubCount] at splitX
  rw [hubCount] at block
  have iso := card_filter_le I (fun x => dist x a=d)
  have ssize := card_insert_of_notMem absent
  change (insert a X).card < ((insert a X).offDiag.filter (fun p => dist p.1 p.2=d)).card/2 at popular
  have exactTotal : ((insert a X).offDiag.filter (fun p => dist p.1 p.2=d)).card/2=(insert a X).card+1 := by omega
  have exactCore : (X.offDiag.filter (fun p => dist p.1 p.2=d)).card/2=P.card := by omega
  have exactContacts : (P.filter (fun x => dist x a=d)).card=2 := by omega
  have eqI : I.filter (fun x => dist x a=d) = I :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  refine ⟨exactTotal,exactCore,exactContacts,?_⟩
  intro x hx
  have xi : x ∈ I := hx
  have edge : dist x a=d := (mem_filter.mp (show x ∈ I.filter (fun y => dist y a=d) from by rwa [eqI])).2
  have isolated : ¬ (neighbors X d x).Nonempty := by
    intro nonempty
    exact (mem_sdiff.mp xi).2 (mem_filter.mpr ⟨(mem_sdiff.mp xi).1,nonempty⟩)
  ext y
  simp only [neighbors,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨atHub|ys,adj⟩
    · exact atHub
    · exact (isolated ⟨y,mem_filter.mpr ⟨ys,adj⟩⟩).elim
  · intro eq
    subst y
    exact ⟨Or.inl rfl,(dist_comm a x).trans edge⟩

end Erdos132.ExtremeLayerSupport
#print axioms Erdos132.ExtremeLayerSupport.equality_of_popular_one_outlier

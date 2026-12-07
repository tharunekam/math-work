import CircleOldNewBudget

namespace Erdos132.CircleOutlierBudget
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum cross)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

private theorem shell_row (B : Finset Plane) (o : Plane) (r : ℝ)
    (shell : ∀x∈B,dist x o=r) {q : Plane} (away : q≠o) (d : ℝ) :
    (B.filter (fun x => dist x q=d)).card ≤ 2 := by
  classical
  by_contra! many
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp many
  have facts (x : Plane) (hx : x∈B.filter (fun b => dist b q=d)) :
      dist x o=r ∧ dist x q=d := ⟨shell x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  obtain ⟨ao,aq⟩ := facts a ha
  obtain ⟨bo,bq⟩ := facts b hb
  obtain ⟨co,cq⟩ := facts c hc
  exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (V:=Plane) finrank_euclideanSpace_fin (Ne.symm away) ab ao bo co aq bq cq).elim
      (Ne.symm ac) (Ne.symm bc)

private theorem row_away_from_radius (B : Finset Plane) (o : Plane) (r : ℝ)
    (shell : ∀x∈B,dist x o=r) (q : Plane) {d : ℝ} (dr : d≠r) :
    (B.filter (fun x => dist x q=d)).card ≤ 2 := by
  classical
  by_cases equal : q=o
  · subst q
    have empty : B.filter (fun x => dist x o=d)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hb,eq⟩ := mem_filter.mp hx
      exact dr (eq.symm.trans (shell x hb))
    simp [empty]
  · exact shell_row B o r shell equal d

/-- Every noncentral observer contributes at least half the number of
sites on the circle in distinct positive or zero spoke values. -/
theorem spoke_size (B : Finset Plane) (o : Plane) (r : ℝ)
    (shell : ∀x∈B,dist x o=r) {p : Plane} (away : p≠o) :
    B.card≤2*(spokes B p).card := by
  classical
  exact card_le_mul_card_image_of_maps_to (fun x hx => mem_image_of_mem _ hx)
    2 (fun d _ => shell_row B o r shell away d)

/-- Pin any one circle site and omit its diagonal. -/
theorem internal_size (B : Finset Plane) (o : Plane) (r : ℝ) (positive : 0<r)
    (shell : ∀x∈B,dist x o=r) (nonempty : B.Nonempty) :
    B.card-1≤2*(spectrum B).card := by
  classical
  obtain ⟨a,ha⟩ := nonempty
  have away : a≠o := dist_pos.mp (by rw [shell a ha]; exact positive)
  have sub : spokes (B.erase a) a ⊆ spectrum B := by
    intro d hd
    obtain ⟨x,hx,eq⟩ := mem_image.mp hd
    obtain ⟨ne,hb⟩ := mem_erase.mp hx
    exact mem_image.mpr ⟨(x,a),mem_offDiag.mpr ⟨hb,ha,ne⟩,eq⟩
  have cut := spoke_size (B.erase a) o r (fun x hx => shell x (mem_erase.mp hx).2) away
  rw [card_erase_of_mem ha] at cut
  exact cut.trans (Nat.mul_le_mul_left 2 (card_le_card sub))

theorem charged_spokes (B X : Finset Plane) (o : Plane) (r : ℝ)
    (shell : ∀x∈B,dist x o=r) (L : Finset ℝ) (sub : L⊆spectrum B)
    (different : ∀d∈L,d≠r) (I : ℕ)
    (overlap : ∀q∈X,q≠o → ((spokes B q) ∩ spectrum B).card≤I) :
    (∑d∈L,(cross B X d).card)≤2*X.card*I := by
  classical
  apply shared_spoke_budget B X L I
  · intro q _ d hd
    exact row_away_from_radius B o r shell q (different d hd)
  · intro q hq
    by_cases eq : q=o
    · subst q
      have empty : (spokes B o) ∩ L=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨sp,sel⟩ := mem_inter.mp hd
        obtain ⟨b,hb,toD⟩ := mem_image.mp sp
        exact (different d sel) (toD.symm.trans (shell b hb))
      simp [empty]
    · have included : (spokes B q) ∩ L ⊆ (spokes B q) ∩ spectrum B := by
        intro d hd
        obtain ⟨sp,sel⟩ := mem_inter.mp hd
        exact mem_inter.mpr ⟨sp,sub sel⟩
      exact (card_le_card included).trans (overlap q hq eq)

theorem cross_cap (B X : Finset Plane) (o : Plane) (r : ℝ)
    (shell : ∀x∈B,dist x o=r) {d : ℝ} (dr : d≠r) :
    (cross B X d).card≤2*X.card := by
  classical
  have rowIdentity := spoke_rows B X {d}
  simp only [sum_singleton,mem_singleton] at rowIdentity
  rw [rowIdentity]
  calc
    _ ≤ ∑_q ∈ X,2 := sum_le_sum (fun q _ => row_away_from_radius B o r shell q dr)
    _ = _ := by simp [Nat.mul_comm]


/-- At most 2I+k+1 of all realized lengths can be frequent. Here I bounds
only the chord/spoke overlap at each noncentral outsider. -/
theorem frequent_budget (B X : Finset Plane) (disjoint : Disjoint B X)
    (o : Plane) (r : ℝ) (shell : ∀x∈B,dist x o=r)
    (nonempty : X.Nonempty) (small : 2*X.card≤B.card)
    (I : ℕ) (overlap : ∀q∈X,q≠o → ((spokes B q) ∩ spectrum B).card≤I) :
    (spectrum (B∪X)).card≤(rareDistances (B∪X)).card+2*I+X.card+1 := by
  classical
  let S := spectrum (B∪X)
  have included : S ⊆ spectrum B ∪ S := subset_union_right
  refine (card_le_card included).trans
    (palette_budget B X disjoint (card_pos.mpr nonempty) o r shell small S (fun _ h => h) I ?_ ?_)
  · let L := (popularPart (B∪X) (spectrum B)).erase r
    have sub : L ⊆ spectrum B := fun _ hd => (mem_filter.mp (mem_erase.mp hd).2).1
    exact charged_spokes B X o r shell L sub (fun d hd => (mem_erase.mp hd).1) I overlap
  · intro d hd
    exact cross_cap B X o r shell (mem_erase.mp hd).1

/-- A noncentral observer contributes half the number of core sites in
spoke lengths before overlap. The possible centre site may stay in X. -/
theorem actual_single_observer (B X : Finset Plane) (disjoint : Disjoint B X)
    (o : Plane) (r : ℝ) (positive : 0<r) (shell : ∀x∈B,dist x o=r)
    (p : Plane) (hp : p∈X) (away : p≠o) (small : 2*X.card≤B.card)
    (I : ℕ) (overlap : ∀q∈X,q≠o → ((spokes B q) ∩ spectrum B).card≤I) :
    B.card≤(rareDistances (B∪X)).card+3*I+X.card+1 := by
  classical
  have xp : 0<X.card := card_pos.mpr ⟨p,hp⟩
  have core := internal_size B o r positive shell (card_pos.mp (by omega))
  have spoke := spoke_size B o r shell away
  have total := frequent_budget B X disjoint o r shell ⟨p,hp⟩ small I overlap
  have inside := core_realized B X
  have bound := card_le_card (union_subset inside (spokes_realized B X disjoint hp))
  have sum := card_union_add_card_inter (spokes B p) (spectrum B)
  have common := overlap p hp away
  rw [Finset.union_comm (spokes B p) (spectrum B)] at sum
  omega

end Erdos132.CircleOutlierBudget
#print axioms Erdos132.CircleOutlierBudget.spoke_size
#print axioms Erdos132.CircleOutlierBudget.internal_size
#print axioms Erdos132.CircleOutlierBudget.frequent_budget
#print axioms Erdos132.CircleOutlierBudget.actual_single_observer

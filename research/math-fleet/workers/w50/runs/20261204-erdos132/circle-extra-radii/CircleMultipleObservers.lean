import CircleSingleObserver

namespace Erdos132.CircleOutlierBudget
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- One old/spoke comparison per observer and one spoke/spoke comparison
per unordered pair of observers. -/
def comparisons : ℕ → ℕ
  | 0 => 0
  | n+1 => comparisons n+(n+1)

theorem twice_comparisons (n : ℕ) : 2*comparisons n=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [comparisons,Nat.mul_add,ih]
    ring

/-- Finite Bonferroni bound with possibly different spoke palettes. -/
theorem selected_palettes {α β : Type*} [DecidableEq α] [DecidableEq β]
    (O : Finset β) (P : Finset α) (S : α → Finset β) (I : ℕ)
    (old : ∀p∈P,(O ∩ S p).card≤I)
    (pair : ∀p∈P,∀q∈P,p≠q → (S p ∩ S q).card≤I) :
    O.card+(∑p ∈ P,(S p).card) ≤ (O ∪ P.biUnion S).card+comparisons P.card*I := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [comparisons]
  | @insert p P fresh ih =>
    have prev := ih (fun q hq => old q (mem_insert_of_mem hq))
      (fun a ha b hb ne => pair a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) ne)
    let U := O ∪ P.biUnion S
    have sub : U ∩ S p ⊆ (O ∩ S p) ∪ P.biUnion (fun q => S q ∩ S p) := by
      intro d hd
      obtain ⟨inside,rad⟩ := mem_inter.mp hd
      rcases mem_union.mp inside with left|right
      · exact mem_union_left _ (mem_inter.mpr ⟨left,rad⟩)
      · obtain ⟨q,hq,hit⟩ := mem_biUnion.mp right
        exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨hit,rad⟩⟩)
    have pairs : (P.biUnion (fun q => S q ∩ S p)).card ≤ P.card*I := calc
      _ ≤ ∑q ∈ P,(S q ∩ S p).card := by apply card_biUnion_le
      _ ≤ ∑_q ∈ P,I := by
        apply sum_le_sum
        intro q hq
        have ne : q≠p := fun eq => fresh (eq ▸ hq)
        exact pair q (mem_insert_of_mem hq) p (mem_insert_self _ _) ne
      _ = _ := by simp
    have inc := (card_le_card sub).trans (card_union_le _ _)
    have base := old p (mem_insert_self _ _)
    have identity := card_union_add_card_inter U (S p)
    have unite : O ∪ (insert p P).biUnion S = U ∪ S p := by
      ext d
      simp only [U,mem_union,mem_biUnion,mem_insert]
      constructor
      · rintro (hd|⟨q,hq,rad⟩)
        · exact Or.inl (Or.inl hd)
        · rcases hq with equal|prior
          · exact Or.inr (equal ▸ rad)
          · exact Or.inl (Or.inr ⟨q,prior,rad⟩)
      · rintro ((hd|⟨q,hq,rad⟩)|rad)
        · exact Or.inl hd
        · exact Or.inr ⟨q,Or.inr hq,rad⟩
        · exact Or.inr ⟨p,Or.inl rfl,rad⟩
    change O.card+(∑q ∈ P,(S q).card) ≤ U.card+comparisons P.card*I at prev
    rw [sum_insert fresh,card_insert_of_notMem fresh,unite,comparisons,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega

/-- Every quantity in the final bound is a count on the original planar
set, its given circle, or its chosen noncentral sites. Distinct radii are
needed only when establishing the pairwise overlap hypothesis. -/
theorem actual_many_observers (B X : Finset Plane) (disjoint : Disjoint B X)
    (o : Plane) (r : ℝ) (positive : 0<r) (shell : ∀x∈B,dist x o=r)
    (nonempty : X.Nonempty) (small : 2*X.card≤B.card)
    (P : Finset Plane) (inX : P⊆X) (away : ∀p∈P,p≠o) (I : ℕ)
    (old : ∀q∈X,q≠o → ((spokes B q) ∩ spectrum B).card≤I)
    (pair : ∀p∈P,∀q∈P,p≠q → ((spokes B p) ∩ (spokes B q)).card≤I) :
    B.card-1 + P.card*B.card ≤
      2*((rareDistances (B∪X)).card+2*I+X.card+1+comparisons P.card*I) := by
  classical
  have pos := card_pos.mpr nonempty
  have core := internal_size B o r positive shell (card_pos.mp (by omega))
  have size : P.card*B.card≤2*(∑p ∈ P,(spokes B p).card) := calc
    _ = ∑_p ∈ P,B.card := by simp
    _ ≤ ∑p ∈ P,2*(spokes B p).card := sum_le_sum (fun p hp => spoke_size B o r shell (away p hp))
    _ = _ := by rw [mul_sum]
  have united := selected_palettes (spectrum B) P (spokes B) I
    (fun p hp => by simpa only [inter_comm] using old p (inX hp) (away p hp)) pair
  have sub : spectrum B ∪ P.biUnion (spokes B) ⊆ spectrum (B∪X) := by
    intro d hd
    rcases mem_union.mp hd with one|many
    · exact core_realized B X one
    · obtain ⟨p,hp,h⟩ := mem_biUnion.mp many
      exact spokes_realized B X disjoint (inX hp) h
  have bound := card_le_card sub
  have total := frequent_budget B X disjoint o r shell nonempty small I old
  omega

end Erdos132.CircleOutlierBudget
#print axioms Erdos132.CircleOutlierBudget.twice_comparisons
#print axioms Erdos132.CircleOutlierBudget.selected_palettes
#print axioms Erdos132.CircleOutlierBudget.actual_many_observers

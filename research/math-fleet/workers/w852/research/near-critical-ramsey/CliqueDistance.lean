import CliqueComponents
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace CliqueDistance

variable {ι κ K : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] [Field K]

/-- Both orientations must match on an unordered pair. The increasing
representative discards the diagonal and counts each pair exactly once. -/
noncomputable def errors (A M : Matrix ι ι K) : Finset (ι × ι) := by
  classical
  exact Finset.univ.filter (fun p => p.1 < p.2 ∧
    (M p.1 p.2 ≠ A p.1 p.2 ∨ M p.2 p.1 ≠ A p.2 p.1))

abbrev Whole (ι κ K : Type*) := Matrix (ι ⊕ κ) (ι ⊕ κ) K

def oldBlock (M : Whole ι κ K) : Matrix ι ι K := M.submatrix Sum.inl Sum.inl

def newBlock (M : Whole ι κ K) : Matrix κ κ K := M.submatrix Sum.inr Sum.inr

noncomputable def cross (M : Whole ι κ K) (u : κ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun x =>
    M (Sum.inl x) (Sum.inr u) ≠ 0 ∨ M (Sum.inr u) (Sum.inl x) ≠ 0)

noncomputable def crossingCount (M : Whole ι κ K) : ℕ :=
  ∑ u : κ, (cross M u).card

def schur (M : Whole ι κ K) (u v : κ) : Matrix ι ι K :=
  fun x y => oldBlock M x y - M (Sum.inl x) (Sum.inr v) * M (Sum.inr u) (Sum.inl y)

def pack (x y : ι) : ι × ι := (min x y,max x y)

theorem correction_subset (A : Matrix ι ι K) (M : Whole ι κ K) (u v : κ) :
    errors A (schur M u v) ⊆ errors A (oldBlock M) ∪
      ((cross M v ×ˢ cross M u).image (fun p => pack p.1 p.2)) := by
  classical
  rintro ⟨x,y⟩ hp
  simp only [errors, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  by_cases already : (x,y) ∈ errors A (oldBlock M)
  · exact Finset.mem_union_left _ already
  · apply Finset.mem_union_right
    have correct : oldBlock M x y = A x y ∧ oldBlock M y x = A y x := by
      simpa [errors, hp.1, not_or] using already
    have build (a b : ι) (changed : schur M u v a b ≠ oldBlock M a b) :
        (a,b) ∈ cross M v ×ˢ cross M u := by
      have nz := CliqueComponents.changed_entry (oldBlock M)
        (fun z => M (Sum.inl z) (Sum.inr v)) (fun z => M (Sum.inr u) (Sum.inl z)) a b changed
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl nz.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr nz.2⟩⟩
    rcases hp.2 with h | h
    · have h' : schur M u v x y ≠ oldBlock M x y := fun eq => h (eq.trans correct.1)
      exact Finset.mem_image.mpr ⟨(x,y),build x y h', by simp [pack, le_of_lt hp.1]⟩
    · have h' : schur M u v y x ≠ oldBlock M y x := fun eq => h (eq.trans correct.2)
      exact Finset.mem_image.mpr ⟨(y,x),build y x h', by simp [pack, le_of_lt hp.1]⟩

theorem correction_card (A : Matrix ι ι K) (M : Whole ι κ K) (u v : κ) :
    (errors A (schur M u v)).card ≤ (errors A (oldBlock M)).card +
      (cross M v).card * (cross M u).card := by
  classical
  have sub := Finset.card_le_card (correction_subset A M u v)
  have union := Finset.card_union_le (errors A (oldBlock M))
    (((cross M v) ×ˢ (cross M u)).image (fun p => pack p.1 p.2))
  have rect := CliqueComponents.rectangle_card (cross M v) (cross M u) (pack (ι := ι))
  omega

/-- All distinct unordered pairs in the new clique. -/
noncomputable def insidePairs (κ : Type*) [Fintype κ] [LinearOrder κ] : Finset (κ × κ) := by
  classical
  exact Finset.univ.filter (fun p => p.1 < p.2)

theorem card_inside_pairs : (insidePairs κ).card = (Fintype.card κ).choose 2 := by
  simpa [insidePairs] using (Finset.card_product_filter_lt (s := (Finset.univ : Finset κ)))

noncomputable def goodPairs (M : Whole ι κ K) : Finset (κ × κ) := by
  classical
  exact insidePairs κ \ errors (fun _ _ => 1) (newBlock M)

/-- Count the two possible orders of every good pair. -/
theorem double_ascending (P : Finset (κ × κ)) (asc : ∀ p ∈ P, p.1 < p.2) :
    (P ∪ P.map (Equiv.prodComm κ κ).toEmbedding).card = 2 * P.card := by
  classical
  have disjoint : Disjoint P (P.map (Equiv.prodComm κ κ).toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro p hp hm
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hm
    have rev : q.2 < q.1 := asc _ hp
    exact (lt_asymm (asc q hq)) rev
  rw [Finset.card_union_of_disjoint disjoint, Finset.card_map]
  omega

theorem inside_partition (M : Whole ι κ K) :
    (goodPairs M).card + (errors (fun _ _ => 1) (newBlock M)).card =
      (insidePairs κ).card := by
  classical
  have h : errors (fun _ _ => 1) (newBlock M) ⊆ insidePairs κ := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  exact Finset.card_sdiff_add_card_eq_card h

theorem good_pair_fits (M : Whole ι κ K) {p : κ × κ} (hp : p ∈ goodPairs M) :
    p.1 < p.2 ∧ newBlock M p.1 p.2 = 1 ∧ newBlock M p.2 p.1 = 1 := by
  classical
  obtain ⟨hi,hg⟩ := Finset.mem_sdiff.mp hp
  have lt := (Finset.mem_filter.mp hi).2
  refine ⟨lt, ?_⟩
  simpa [errors,lt,not_or] using hg

/-- A genuine good pivot in the graph has a bounded number of new outside errors. -/
theorem exists_schur (A : Matrix ι ι K) (M : Whole ι κ K)
    (budget : (errors (fun _ _ => 1) (newBlock M)).card + crossingCount M ≤ (insidePairs κ).card)
    (not_all : (errors (fun _ _ => 1) (newBlock M)).card < (insidePairs κ).card) :
    ∃ u v : κ, u ≠ v ∧ newBlock M u v = 1 ∧
      (errors A (schur M u v)).card ≤ (errors A (oldBlock M)).card + crossingCount M / 2 := by
  classical
  let G := goodPairs M
  let P := G ∪ G.map (Equiv.prodComm κ κ).toEmbedding
  let d := fun u => (cross M u).card
  have split := inside_partition M
  have ordered : P.card = 2 * G.card :=
    double_ascending G (fun _ hp => (good_pair_fits M hp).1)
  have plenty : 2 * (∑ u : κ, d u) ≤ P.card := by
    change 2 * crossingCount M ≤ P.card
    change (goodPairs M).card + _ = _ at split
    change P.card = 2 * (goodPairs M).card at ordered
    omega
  have ne : P.Nonempty := by
    apply Finset.card_pos.mp
    change P.card = 2 * (goodPairs M).card at ordered
    omega
  have subset : P ⊆ (Finset.univ : Finset κ) ×ˢ Finset.univ := by simp
  obtain ⟨p,hp,prod⟩ :=
    CliqueComponents.pivot_degree_bound (Finset.univ : Finset κ) P d subset ne plenty
  have fit : p.1 ≠ p.2 ∧ newBlock M p.1 p.2 = 1 := by
    rcases Finset.mem_union.mp hp with forward | back
    · have h := good_pair_fits M forward
      exact ⟨ne_of_lt h.1, h.2.1⟩
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp back
      have h := good_pair_fits M hq
      exact ⟨(ne_of_lt h.1).symm, h.2.2⟩
  refine ⟨p.1,p.2,fit.1,fit.2,?_⟩
  have bound := correction_card A M p.1 p.2
  change 2 * ((cross M p.1).card * (cross M p.2).card) ≤ crossingCount M at prod
  rw [Nat.mul_comm (cross M p.2).card (cross M p.1).card] at bound
  omega

end CliqueDistance

#print axioms CliqueDistance.correction_subset
#print axioms CliqueDistance.correction_card
#print axioms CliqueDistance.double_ascending
#print axioms CliqueDistance.card_inside_pairs
#print axioms CliqueDistance.inside_partition
#print axioms CliqueDistance.good_pair_fits
#print axioms CliqueDistance.exists_schur

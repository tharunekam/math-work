import ExtensionCensusGeometry
import ThirteenCutCore

namespace Erdos132.ExtensionCensus

open Finset
open Erdos132.ThirteenCuts (Vertex colour)
open OMA.S_erdos_132 (rareDistances)

private def position (i j : Vertex) : ℕ :=
  i.val * (25 - i.val) / 2 + (j.val - i.val - 1)

def octalDigit (word index : ℕ) : ℕ := (word >>> (3 * index)) % 8

private theorem digit_succ (word index : ℕ) :
    octalDigit word (index + 1) = octalDigit (word / 8) index := by
  have exponent : 3 * (index + 1) = 3 + 3 * index := by omega
  unfold octalDigit
  rw [exponent,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow word 3]
  rfl

/-- The recurrence counts exactly the positions of the label in the low n octal digits. -/
theorem occurrences_positions (label n word : ℕ) :
    occurrences label n word = ((range n).filter (fun t => octalDigit word t = label)).card := by
  have summed (m w : ℕ) : occurrences label m w =
      ∑ t ∈ range m, if octalDigit w t = label then 1 else 0 := by
    induction m generalizing w with
    | zero => simp [occurrences]
    | succ m ih =>
      rw [occurrences,ih,sum_range_succ']
      have zero : octalDigit w 0 = w % 8 := by simp [octalDigit]
      simp only [digit_succ,zero,beq_iff_eq]
      omega
  simpa only [card_filter] using summed n word

set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

private theorem bounded_position : ∀ i j : Vertex, i < j → position i j < 78 := by decide
private theorem distinct_positions : ∀ i j k l : Vertex, i < j → k < l →
    position i j = position k l → i = k ∧ j = l := by decide
private theorem all_positions : ∀ t : Fin 78, ∃ i j : Vertex, i < j ∧ position i j = t.val := by
  decide

/-- Lexicographic upper-triangle edges carrying a label are in bijection
with the octal positions carrying that label. -/
theorem upper_card_occurrences (word label : ℕ) :
    ((univ : Finset (Vertex × Vertex)).filter
      (fun p => p.1 < p.2 ∧ colour word p.1 p.2 = label)).card = occurrences label 78 word := by
  rw [occurrences_positions]
  apply card_bij (fun p _ => position p.1 p.2)
  · rintro ⟨i,j⟩ h
    obtain ⟨lt,col⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_range.mpr (bounded_position i j lt),col⟩
  · rintro ⟨i,j⟩ h ⟨k,l⟩ g same
    obtain ⟨one,two⟩ := distinct_positions i j k l (mem_filter.mp h).2.1 (mem_filter.mp g).2.1 same
    exact Prod.ext one two
  · intro t h
    obtain ⟨range_t,col⟩ := mem_filter.mp h
    obtain ⟨i,j,lt,eq⟩ := all_positions ⟨t,mem_range.mp range_t⟩
    refine ⟨(i,j),mem_filter.mpr ⟨mem_univ _,lt,?_⟩,eq⟩
    change octalDigit word (position i j) = label
    rw [eq]
    exact col

open scoped Classical

private theorem twice_upper (f : Vertex ↪ Plane) (r : ℝ) :
    ((univ.map f).offDiag.filter (fun p => dist p.1 p.2 = r)).card =
      2 * ((univ : Finset (Vertex × Vertex)).filter
        (fun p => p.1 < p.2 ∧ dist (f p.1) (f p.2) = r)).card := by
  classical
  let U := (univ : Finset (Vertex × Vertex)).filter
    (fun p => p.1 < p.2 ∧ dist (f p.1) (f p.2) = r)
  let E := (univ : Finset (Vertex × Vertex)).filter
    (fun p => p.1 ≠ p.2 ∧ dist (f p.1) (f p.2) = r)
  have um (i j : Vertex) : (i,j) ∈ U ↔ i < j ∧ dist (f i) (f j) = r := by simp [U]
  have em (i j : Vertex) : (i,j) ∈ E ↔ i ≠ j ∧ dist (f i) (f j) = r := by simp [E]
  have sm (i j : Vertex) : (i,j) ∈ U.image Prod.swap ↔ (j,i) ∈ U := by
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp h
      change (b,a) = (i,j) at eq
      cases eq
      exact hab
    · intro h
      exact mem_image.mpr ⟨(j,i),h,rfl⟩
  have split : E = U ∪ U.image Prod.swap := by
    ext ⟨i,j⟩
    rw [em,mem_union,sm,um,um]
    constructor
    · rintro ⟨ne,eq⟩
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact Or.inl ⟨lt,eq⟩
      · exact Or.inr ⟨lt,(dist_comm (f j) (f i)).trans eq⟩
    · rintro (⟨lt,eq⟩|⟨lt,eq⟩)
      · exact ⟨lt.ne,eq⟩
      · exact ⟨lt.ne',(dist_comm (f i) (f j)).trans eq⟩
  have separate : Disjoint U (U.image Prod.swap) := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ h g
    exact (not_lt_of_ge ((um i j).mp h).1.le) ((um j i).mp ((sm i j).mp g)).1
  have twice : E.card = 2*U.card := by
    rw [split,card_union_of_disjoint separate,card_image_of_injective _ Prod.swap_injective]
    omega
  have toSites : E.card = ((univ.map f).offDiag.filter (fun p => dist p.1 p.2 = r)).card := by
    apply card_bij (fun p _ => (f p.1,f p.2))
    · rintro ⟨i,j⟩ h
      obtain ⟨ne,eq⟩ := (em i j).mp h
      exact mem_filter.mpr ⟨mem_offDiag.mpr
        ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,mem_map.mpr ⟨j,mem_univ _,rfl⟩,f.injective.ne ne⟩,eq⟩
    · rintro ⟨i,j⟩ _ ⟨a,b⟩ _ eq
      exact Prod.ext (f.injective (congrArg Prod.fst eq)) (f.injective (congrArg Prod.snd eq))
    · rintro ⟨x,y⟩ h
      obtain ⟨off,eq⟩ := mem_filter.mp h
      obtain ⟨xi,yj,ne⟩ := mem_offDiag.mp off
      obtain ⟨i,_,rfl⟩ := mem_map.mp xi
      obtain ⟨j,_,rfl⟩ := mem_map.mp yj
      exact ⟨(i,j),(em i j).mpr ⟨fun ij => ne (congrArg f ij),eq⟩,rfl⟩
  exact toSites.symm.trans twice

/-- Physical distances matching the packed upper triangle determine all
directed distance multiplicities, including zero for every absent label. -/
theorem realized_counts (word : ℕ) (f : Vertex ↪ Plane) (length : ℕ ↪ ℝ)
    (metric : ∀ i j : Vertex, i < j → dist (f i) (f j) = length (colour word i j))
    (label : ℕ) :
    ((univ.map f).offDiag.filter (fun p => dist p.1 p.2 = length label)).card =
      2 * occurrences label 78 word := by
  classical
  rw [twice_upper]
  have reindex : (univ : Finset (Vertex × Vertex)).filter
      (fun p => p.1 < p.2 ∧ dist (f p.1) (f p.2) = length label) =
      univ.filter (fun p => p.1 < p.2 ∧ colour word p.1 p.2 = label) := by
    ext ⟨i,j⟩
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨lt,eq⟩
      exact ⟨lt,length.injective ((metric i j lt).symm.trans eq)⟩
    · rintro ⟨lt,eq⟩
      exact ⟨lt,(metric i j lt).trans (congrArg length eq)⟩
  rw [reindex,upper_card_occurrences]

/-- Build the canonical frequency encoding directly from an indexed realization. -/
noncomputable def ofRealization (word k : ℕ) (f : Vertex ↪ Plane) (length : ℕ ↪ ℝ)
    (metric : ∀ i j : Vertex, i < j → dist (f i) (f j) = length (colour word i j)) :
    Encoding (univ.map f) 13 k word where
  size := by simp
  length := length
  counts := fun label _ => realized_counts word f length metric label

theorem three_rare_of_realized_word {word k : ℕ} (f : Vertex ↪ Plane) (length : ℕ ↪ ℝ)
    (metric : ∀ i j : Vertex, i < j → dist (f i) (f j) = length (colour word i j))
    (frequency : 3 ≤ rareCount 13 k word) : 3 ≤ (rareDistances (univ.map f)).card :=
  frequency.trans (frequency_transport (ofRealization word k f length metric))

end Erdos132.ExtensionCensus

#print axioms Erdos132.ExtensionCensus.occurrences_positions
#print axioms Erdos132.ExtensionCensus.upper_card_occurrences
#print axioms Erdos132.ExtensionCensus.realized_counts
#print axioms Erdos132.ExtensionCensus.ofRealization
#print axioms Erdos132.ExtensionCensus.three_rare_of_realized_word

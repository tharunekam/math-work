import Mathlib

namespace W50.ResidueCapacity

variable {E L R : Type*} [DecidableEq E] [DecidableEq L] [DecidableEq R]

def freq {T : Type*} [DecidableEq T] (edges : Finset E) (label : E → T) (a : T) : ℕ :=
  (edges.filter fun e => label e = a).card

def nonrare (edges : Finset E) (label : E → L) (n : ℕ) : Finset L :=
  (edges.image label).filter fun a => n < freq edges label a

def rare (edges : Finset E) (label : E → L) (n : ℕ) : Finset L :=
  (edges.image label).filter fun a => freq edges label a ≤ n

/-- The number of frequent original labels above one residue cannot exceed
the integer quotient of its total edge count by the frequent-label threshold. -/
theorem fiber_capacity (edges : Finset E) (label : E → L)
    (residue : E → R) (reduce : L → R)
    (h : ∀ e ∈ edges, reduce (label e) = residue e) (n : ℕ) (r : R) :
    ((nonrare edges label n).filter fun a => reduce a = r).card ≤
      freq edges residue r / (n+1) := by
  let t := (nonrare edges label n).filter fun a => reduce a = r
  let er := edges.filter fun e => residue e = r
  have hEach : ∀ a ∈ t, n+1 ≤ (er.filter fun e => label e = a).card := by
    intro a ha
    have ha' : a ∈ nonrare edges label n ∧ reduce a = r := Finset.mem_filter.mp ha
    have hfreq : n < freq edges label a := (Finset.mem_filter.mp ha'.1).2
    have heq : er.filter (fun e => label e = a) =
        edges.filter (fun e => label e = a) := by
      ext e
      simp only [er, Finset.mem_filter]
      constructor
      · intro he
        exact ⟨he.1.1, he.2⟩
      · intro he
        exact ⟨⟨he.1, (h e he.1).symm.trans
          (by rw [he.2, ha'.2])⟩, he.2⟩
    rw [heq]
    exact Nat.succ_le_of_lt hfreq
  have hmul : t.card * (n+1) ≤ er.card := calc
    t.card * (n+1) = ∑ a ∈ t, (n+1) := by simp
    _ ≤ ∑ a ∈ t, (er.filter fun e => label e = a).card :=
      Finset.sum_le_sum hEach
    _ = (er.filter fun e => label e ∈ t).card :=
      Finset.sum_card_fiberwise_eq_card_filter er t label
    _ ≤ er.card := Finset.card_le_card (Finset.filter_subset _ _)
  exact (Nat.le_div_iff_mul_le (by omega)).2 hmul

/-- All residue fibers together bound the total number of frequent labels.
Only actually realized residue labels are included in the capacity. -/
theorem nonrare_card_le_capacity (edges : Finset E) (label : E → L)
    (residue : E → R) (reduce : L → R)
    (h : ∀ e ∈ edges, reduce (label e) = residue e) (n : ℕ) :
    (nonrare edges label n).card ≤
      ∑ r ∈ edges.image residue, freq edges residue r / (n+1) := by
  have hm : Set.MapsTo reduce (↑(nonrare edges label n) : Set L)
      (↑(edges.image residue) : Set R) := by
    intro a ha
    have ha' : a ∈ nonrare edges label n := ha
    have haImage : a ∈ edges.image label := (Finset.mem_filter.mp ha').1
    obtain ⟨e, he, hlabel⟩ := Finset.mem_image.mp haImage
    exact Finset.mem_image.mpr ⟨e, he, by rw [← h e he, hlabel]⟩
  calc
    (nonrare edges label n).card =
        ∑ r ∈ edges.image residue,
          ((nonrare edges label n).filter fun a => reduce a = r).card :=
      Finset.card_eq_sum_card_fiberwise hm
    _ ≤ ∑ r ∈ edges.image residue, freq edges residue r / (n+1) :=
      Finset.sum_le_sum (fun r _ => fiber_capacity edges label residue reduce h n r)

/-- A palette refining the residue palette has at least its size minus
the capacity many rare realized labels. Additive form avoids truncated subtraction. -/
theorem rare_add_capacity (edges : Finset E) (label : E → L)
    (residue : E → R) (reduce : L → R)
    (h : ∀ e ∈ edges, reduce (label e) = residue e) (n : ℕ) :
    (edges.image label).card ≤ (rare edges label n).card +
      ∑ r ∈ edges.image residue, freq edges residue r / (n+1) := by
  have hpart : (rare edges label n).card + (nonrare edges label n).card =
      (edges.image label).card := by
    simpa only [rare, nonrare, not_le] using
      (Finset.card_filter_add_card_filter_not (s := edges.image label)
        (fun a => freq edges label a ≤ n))
  rw [← hpart]
  exact Nat.add_le_add_left (nonrare_card_le_capacity edges label residue reduce h n) _

theorem two_rare_of_capacity (edges : Finset E) (label : E → L)
    (residue : E → R) (reduce : L → R)
    (h : ∀ e ∈ edges, reduce (label e) = residue e) (n : ℕ)
    (hcap : (∑ r ∈ edges.image residue, freq edges residue r / (n+1)) + 2 ≤
      (edges.image label).card) :
    2 ≤ (rare edges label n).card := by
  have hbound := rare_add_capacity edges label residue reduce h n
  omega

end W50.ResidueCapacity

#print axioms W50.ResidueCapacity.fiber_capacity
#print axioms W50.ResidueCapacity.nonrare_card_le_capacity
#print axioms W50.ResidueCapacity.rare_add_capacity
#print axioms W50.ResidueCapacity.two_rare_of_capacity

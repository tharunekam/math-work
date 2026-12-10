import ClassifierNoMiddle
import ClassifierValidFrame

/-! # If either distance graph disconnects then one color has five mutually
distant vertices. No assumptions on the chosen root are needed.
Session sess-20261210-0059-a615. -/
namespace Cage70.Fiber
open Matrix Finset Erdos64Cage35 Cage70.Geometry Cage70.Excess

def HasFive (R : V → V → Bool) : Prop :=
  ∃ A : Finset V, A.card = 5 ∧ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → distant R i j

def Cut (D : Mat) : Prop :=
  ∃ S : Finset V, Closed D S ∧ S.Nonempty ∧ Sᶜ.Nonempty

lemma closed_compl {D : Mat} {S : Finset V} (h : Closed D S) : Closed D Sᶜ := by
  intro i j e
  have f (i : V) : ind Sᶜ i = 1 - ind S i := by by_cases hi : i ∈ S <;> simp [ind, hi]
  rw [f, f, h i j e]

lemma small_cut {D : Mat} (h : Cut D) :
    ∃ S : Finset V, Closed D S ∧ S.Nonempty ∧ S.card ≤ 17 := by
  obtain ⟨S,hs,ne,nc⟩ := h
  by_cases sm : S.card ≤ 17
  · exact ⟨S,hs,ne,sm⟩
  · refine ⟨Sᶜ,closed_compl hs,nc,?_⟩
    rw [card_compl, Fintype.card_fin]
    omega

lemma smallest {D E : Mat} (cut : Cut D ∨ Cut E) :
    ∃ A : Finset V, A.Nonempty ∧ A.card ≤ 17 ∧ least D A.card ∧ least E A.card ∧
      (Closed D A ∨ Closed E A) := by
  classical
  let sets : Finset (Finset V) := univ.filter fun A =>
    A.Nonempty ∧ (Closed D A ∨ Closed E A)
  have wit : ∃ S ∈ sets, S.card ≤ 17 := by
    rcases cut with hc|hc
    · obtain ⟨S,h,n,sm⟩ := small_cut hc
      exact ⟨S,mem_filter.mpr ⟨mem_univ _,n,Or.inl h⟩,sm⟩
    · obtain ⟨S,h,n,sm⟩ := small_cut hc
      exact ⟨S,mem_filter.mpr ⟨mem_univ _,n,Or.inr h⟩,sm⟩
  obtain ⟨S,hs,sm⟩ := wit
  obtain ⟨A,ha,mn⟩ := exists_min_image sets Finset.card ⟨S,hs⟩
  obtain ⟨ne,hcl⟩ := (mem_filter.mp ha).2
  refine ⟨A,ne,(mn S hs).trans sm,?_,?_,hcl⟩
  · intro T ht nt
    exact_mod_cast mn T (mem_filter.mpr ⟨mem_univ _,nt,Or.inl ht⟩)
  · intro T ht nt
    exact_mod_cast mn T (mem_filter.mpr ⟨mem_univ _,nt,Or.inr ht⟩)

lemma five_of_small {R : V → V → Bool} (h : ValidInc 35 R)
    {A : Finset V} (ha : Closed (distantMatrix R) A)
    (ne : A.Nonempty) (sm : A.card ≤ 5) : HasFive R := by
  have cover (i : V) (hi : i ∈ A) :
      (univ.filter fun j => distant R i j) = A.erase i := by
    apply eq_of_subset_of_card_le
    · intro j hj
      have d := (mem_filter.mp hj).2
      refine mem_erase.mpr ⟨d.1.symm,?_⟩
      by_contra hna
      have e := separate ha hi hna
      simp [distantMatrix,d] at e
    · rw [card_erase_of_mem hi,RootDistance.distant_card h]
      omega
  obtain ⟨i,hi⟩ := ne
  have eq := RootDistance.distant_card h i
  rw [cover i hi,card_erase_of_mem hi] at eq
  refine ⟨A,by omega,?_⟩
  intro x hx y hy nexy
  have hmem : y ∈ A.erase x := mem_erase.mpr ⟨nexy.symm,hy⟩
  rw [← cover x hx] at hmem
  exact (mem_filter.mp hmem).2

theorem five_of_cut {R : V → V → Bool} (h : ValidInc 35 R)
    (cut : Cut (distantMatrix R) ∨ Cut (distantMatrix (fun l x => R x l))) :
    HasFive R ∨ HasFive (fun l x => R x l) := by
  obtain ⟨A,ne,sm,mp,ml,cl⟩ := smallest cut
  have hp := valid_frame h
  have hl := valid_frame h.transpose
  rcases cl with c|c
  · left
    apply five_of_small h c ne
    by_contra bad
    exact no_middle hp hl c (by omega) (by omega) mp ml
  · right
    apply five_of_small h.transpose c ne
    by_contra bad
    exact no_middle hl hp c (by omega) (by omega) ml mp

end Cage70.Fiber
#print axioms Cage70.Fiber.five_of_cut

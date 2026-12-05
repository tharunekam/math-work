import OMAStatements.S_erdos_132
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

namespace Erdos132.CentralParity

open Finset
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A symmetry switching the two parts of a finite set proves that each
part has exactly half of the total cardinality. -/
private theorem twice_part {α : Type*} (S : Finset α) (P : α → Prop)
    (f : α → α) (closed : ∀ x ∈ S, f x ∈ S) (undo : ∀ x, f (f x)=x)
    (flip : ∀ x ∈ S, P (f x) ↔ ¬P x) :
    S.card=2*(S.filter P).card := by
  classical
  have e : (S.filter P).card=(S.filter fun x => ¬P x).card := by
    refine Finset.card_bij' (fun x _ => f x) (fun x _ => f x) ?_ ?_
      (fun x _ => undo x) (fun x _ => undo x)
    · intro x hx
      obtain ⟨hs,hp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨closed x hs,fun h => (flip x hs).mp h hp⟩
    · intro x hx
      obtain ⟨hs,hp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨closed x hs,(flip x hs).mpr hp⟩
  have parts := Finset.card_filter_add_card_filter_not (s:=S) P
  omega

private def positive (x : Plane) : Prop := 0 < x 0 ∨ x 0=0 ∧ 0 < x 1

private theorem positive_neg (x : Plane) (nz : x ≠ 0) : positive (-x) ↔ ¬positive x := by
  change (0 < -(x 0) ∨ -(x 0)=0 ∧ 0 < -(x 1)) ↔ ¬(0 < x 0 ∨ x 0=0 ∧ 0 < x 1)
  by_cases e : x 0=0
  · have n : x 1 ≠ 0 := by
      intro h
      apply nz
      ext i
      fin_cases i
      · exact e
      · exact h
    simpa [e,neg_pos,not_lt] using (show x 1<0 ↔ x 1≤0 from ⟨le_of_lt,fun h => lt_of_le_of_ne h n⟩)
  · simpa [e,neg_pos,not_lt] using (show x 0<0 ↔ x 0≤0 from ⟨le_of_lt,fun h => lt_of_le_of_ne h e⟩)

/-- Negation pairs all sites of a centrally symmetric set omitting the origin. -/
theorem even_card_without_origin (A : Finset Plane) (closed : ∀ x ∈ A, -x ∈ A)
    (absent : (0 : Plane) ∉ A) : ∃ m : ℕ, A.card=2*m := by
  classical
  refine ⟨(A.filter positive).card,?_⟩
  apply twice_part A positive Neg.neg closed (fun x => neg_neg x)
  intro x hx
  apply positive_neg
  rintro rfl
  exact absent hx

/-- In a centrally symmetric finite Euclidean configuration, odd unordered
multiplicity forces an antipodal realization of the distance. First orient
each edge by its displacement. Then orient its midpoint against the origin.
The second split fails exactly for antipodal edges. -/
theorem antipodal_of_odd (A : Finset Plane) (closed : ∀ x ∈ A, -x ∈ A) (d : ℝ)
    (odd : Odd (pairMultiplicity A d)) : ∃ x ∈ A, dist x (-x)=d := by
  classical
  by_contra! none
  let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
  let dir := fun p : Plane × Plane => positive (p.1-p.2)
  let O := E.filter dir
  have total : E.card=2*O.card := by
    apply twice_part E dir (fun p => (p.2,p.1))
    · rintro ⟨a,b⟩ h
      obtain ⟨mem,hd⟩ := mem_filter.mp h
      obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp mem
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,ne.symm⟩,(dist_comm b a).trans hd⟩
    · intro p
      rfl
    · rintro ⟨a,b⟩ h
      have ne := (mem_offDiag.mp (mem_filter.mp h).1).2.2
      change positive (b-a) ↔ ¬positive (a-b)
      rw [show b-a=-(a-b) by abel]
      exact positive_neg _ (sub_ne_zero.mpr ne)
  let mid := fun p : Plane × Plane => positive (p.1+p.2)
  have twice : O.card=2*(O.filter mid).card := by
    apply twice_part O mid (fun p => (-p.2,-p.1))
    · rintro ⟨a,b⟩ h
      obtain ⟨he,dirab⟩ := mem_filter.mp h
      obtain ⟨hm,hd⟩ := mem_filter.mp he
      obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hm
      apply mem_filter.mpr
      constructor
      · apply mem_filter.mpr
        constructor
        · exact mem_offDiag.mpr ⟨closed b hb,closed a ha,fun eq => ne (neg_injective eq).symm⟩
        · change dist (-b) (-a)=d
          simpa only [dist_neg_neg] using ((dist_comm b a).trans hd)
      · change positive (-b - -a)
        rw [show -b - -a = a-b by abel]
        exact dirab
    · rintro ⟨a,b⟩
      simp
    · rintro ⟨a,b⟩ h
      obtain ⟨hm,hd⟩ := mem_filter.mp (mem_filter.mp h).1
      obtain ⟨ha,_,_⟩ := mem_offDiag.mp hm
      have nz : a+b ≠ 0 := by
        intro eq
        have anti : -a=b := calc
          -a = -a+(a+b) := by rw [eq,add_zero]
          _ = b := by abel
        exact none a ha (anti.symm ▸ hd)
      change positive (-b + -a) ↔ ¬positive (a+b)
      rw [show -b + -a = -(a+b) by abel]
      exact positive_neg _ nz
  change Odd (E.card/2) at odd
  obtain ⟨m,hm⟩ := odd
  omega

end Erdos132.CentralParity

#print axioms Erdos132.CentralParity.even_card_without_origin
#print axioms Erdos132.CentralParity.antipodal_of_odd

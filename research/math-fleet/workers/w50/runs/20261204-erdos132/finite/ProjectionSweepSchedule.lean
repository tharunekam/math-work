import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic

namespace Erdos132.ProjectionSweepSchedule

open Finset
open scoped Classical

/-- The endpoints of D+1 open chambers. Boundary slots 1 through D are
the actual crossing times. Slots 0 and D+1 lie strictly outside them. -/
structure Schedule (E : Finset ℚ) where
  boundary : ℕ → ℚ
  increasing : ∀ i j, i < j → j ≤ E.card+1 → boundary i < boundary j
  locate : ∀ e∈E, ∃ i, 0 < i ∧ i < E.card+1 ∧ boundary i=e
  event : ∀ i, 0 < i → i < E.card+1 → boundary i∈E

private theorem brackets (E : Finset ℚ) :
    ∃ l r : ℚ, l < r ∧ ∀ e∈E, l < e ∧ e < r := by
  by_cases ne : E.Nonempty
  · obtain ⟨h,hh⟩ := ne
    have lower := min'_le E h hh
    have upper := le_max' E h hh
    refine ⟨E.min' ⟨h,hh⟩-1,E.max' ⟨h,hh⟩+1,by linarith,?_⟩
    intro e he
    have lo := min'_le E e he
    have hi := le_max' E e he
    constructor <;> linarith
  · exact ⟨0,1,by decide,fun x hx => (ne ⟨x,hx⟩).elim⟩

theorem exists_schedule (E : Finset ℚ) : Nonempty (Schedule E) := by
  classical
  obtain ⟨l,r,lr,bound⟩ := brackets E
  have nl : l∉E := fun h => lt_irrefl _ (bound l h).1
  have nr : r∉E := fun h => lt_irrefl _ (bound r h).2
  let F := insert l (insert r E)
  have size : F.card=E.card+2 := by simp [F,nl,nr,lr.ne,Nat.add_assoc]
  let enum := F.orderIsoOfFin size
  let b (j : ℕ) := if hj : j < E.card+2 then (enum ⟨j,hj⟩).val else 0
  have typed (i : Fin (E.card+2)) : b i.val=(enum i).val := by simp [b,i.isLt]
  have mono (i j : ℕ) (lt : i < j) (last : j ≤ E.card+1) : b i < b j := by
    have iv : i < E.card+2 := by omega
    have jv : j < E.card+2 := by omega
    simpa only [b,dif_pos iv,dif_pos jv] using
      (show (enum (⟨i,iv⟩ : Fin (E.card+2))).val<(enum (⟨j,jv⟩ : Fin (E.card+2))).val from enum.strictMono lt)
  have find (e : ℚ) (he : e∈F) : ∃ i, i ≤ E.card+1 ∧ b i=e := by
    let q : ↥F := ⟨e,he⟩
    let a := enum.symm q
    exact ⟨a.val,by have := a.isLt; omega,(typed a).trans (congrArg Subtype.val (enum.apply_symm_apply q))⟩
  have contains (i : ℕ) (iv : i ≤ E.card+1) : b i∈F := by
    let j : Fin (E.card+2) := ⟨i,by omega⟩
    exact (typed j).symm ▸ (enum j).property
  have leftmost : b 0=l := by
    obtain ⟨i,iv,eq⟩ := find l (by simp [F])
    by_contra wrong
    have pos : 0 < i := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      exact wrong eq
    have bad := mono 0 i pos iv
    rw [eq] at bad
    have mem := contains 0 (by omega)
    simp only [F,mem_insert] at mem
    rcases mem with same|same|he
    · exact wrong same
    · linarith
    · exact (not_lt_of_ge (bound _ he).1.le) bad
  have rightmost : b (E.card+1)=r := by
    obtain ⟨i,iv,eq⟩ := find r (by simp [F])
    by_contra wrong
    have less : i < E.card+1 := by
      by_contra! lo
      have same : i=E.card+1 := by omega
      exact wrong (same ▸ eq)
    have bad := mono i (E.card+1) less (le_refl _)
    rw [eq] at bad
    have mem := contains (E.card+1) (le_refl _)
    simp only [F,mem_insert] at mem
    rcases mem with same|same|he
    · linarith
    · exact wrong same
    · exact (not_lt_of_ge (bound _ he).2.le) bad
  refine ⟨⟨b,mono,?_,?_⟩⟩
  · intro e he
    obtain ⟨i,iv,eq⟩ := find e (by exact mem_insert_of_mem (mem_insert_of_mem he))
    have first : i≠0 := by
      intro zero
      have h0 : b 0=e := by simpa [zero] using eq
      exact nl ((leftmost.symm.trans h0).symm ▸ he)
    have terminal : i≠E.card+1 := by
      intro same
      apply nr
      rw [←rightmost,←same,eq]
      exact he
    exact ⟨i,by omega,by omega,eq⟩
  · intro i pos interior
    have he := contains i interior.le
    simp only [F,mem_insert] at he
    rcases he with eq|eq|he
    · have lo := mono 0 i pos interior.le
      rw [leftmost,eq] at lo
      exact (lt_irrefl _ lo).elim
    · have hi := mono i (E.card+1) interior (le_refl _)
      rw [rightmost,eq] at hi
      exact (lt_irrefl _ hi).elim
    · exact he

def Schedule.sample {E : Finset ℚ} (S : Schedule E) (i : ℕ) : ℚ :=
  (S.boundary i+S.boundary (i+1))/2

theorem Schedule.ordered {E : Finset ℚ} (S : Schedule E) {i j : ℕ}
    (le : i ≤ j) (last : j ≤ E.card+1) : S.boundary i ≤ S.boundary j := by
  rcases lt_or_eq_of_le le with smaller|rfl
  · exact (S.increasing i j smaller last).le
  · exact le_rfl

theorem Schedule.sample_inside {E : Finset ℚ} (S : Schedule E) {i : ℕ} (bound : i ≤ E.card) :
    S.boundary i < S.sample i ∧ S.sample i < S.boundary (i+1) := by
  have rise := S.increasing i (i+1) (by omega) (by omega)
  unfold Schedule.sample
  constructor <;> linarith

theorem Schedule.empty_chamber {E : Finset ℚ} (S : Schedule E) {i : ℕ} (bound : i ≤ E.card)
    {e : ℚ} (he : e∈E) : ¬(S.boundary i < e ∧ e < S.boundary (i+1)) := by
  obtain ⟨j,_,last,hit⟩ := S.locate e he
  intro inside
  by_cases earlier : j ≤ i
  · have upper := S.ordered earlier (by omega)
    rw [hit] at upper
    exact (not_lt_of_ge upper) inside.1
  · have lower := S.ordered (show i+1 ≤ j by omega) last.le
    rw [hit] at lower
    exact (not_lt_of_ge lower) inside.2

theorem Schedule.sample_regular {E : Finset ℚ} (S : Schedule E) {i : ℕ} (bound : i ≤ E.card) :
    S.sample i∉E := fun he => S.empty_chamber bound he (S.sample_inside bound)

theorem Schedule.boundary_gaps {E : Finset ℚ} (S : Schedule E) {i : ℕ} (bound : i ≤ E.card) :
    (∀ e∈E, ¬((S.sample i < e ∧ e < S.boundary i) ∨ (S.boundary i < e ∧ e < S.sample i))) ∧
    (∀ e∈E, ¬((S.sample i < e ∧ e < S.boundary (i+1)) ∨ (S.boundary (i+1) < e ∧ e < S.sample i))) := by
  have bounds := S.sample_inside bound
  constructor
  · intro e he between
    rcases between with before|after
    · exact (lt_irrefl _) (bounds.1.trans (before.1.trans before.2))
    · exact S.empty_chamber bound he ⟨after.1,after.2.trans bounds.2⟩
  · intro e he between
    rcases between with before|after
    · exact S.empty_chamber bound he ⟨bounds.1.trans before.1,before.2⟩
    · exact (lt_irrefl _) (bounds.2.trans (after.1.trans after.2))

end Erdos132.ProjectionSweepSchedule

#print axioms Erdos132.ProjectionSweepSchedule.exists_schedule

#print axioms Erdos132.ProjectionSweepSchedule.Schedule.sample_regular
#print axioms Erdos132.ProjectionSweepSchedule.Schedule.boundary_gaps

import W51SponsorMaskedPopulation

/-! Quantitative consequences of masked western reconstruction on the actual
single-seed orbit. Under a proposed center period, each geometric time window
contains an eastern disagreement at a white center tick. The input is the
checked finite-population deadline, following the masked reconstruction of
@Hee-San's reduction R2 and Erica Jen's moving-edge argument. The one-window
bound is also exactly R2's maskedDefect with a=T and b=T+p. This module
states its geometric-window and ordered-count consequences explicitly. -/
namespace W51.SponsorSingletonMaskedDefects

open Ruliology.CellularAutomata.Rule30Jen (cell)
open W51.SponsorMaskedPopulation (singleton_defect)
open W51.SponsorSingletonGateDeadline (westMass)
open W51.SponsorEtherCost (pop)

def Defect (p t : Nat) : Prop :=
  cell t 0=false ∧ cell (t+p) 1≠cell t 1

/-- The initial singleton has no black sites strictly to its west. -/
theorem window (T p : Nat) (positive : 0<p)
    (center : ∀ t, T≤t → t+p≤2*(T+p) → cell (t+p) 0=cell t 0) :
    ∃ t, T≤t ∧ t<2*T+p ∧ Defect p t := by
  obtain ⟨t,lower,upper,white,different⟩ := singleton_defect 0 (2*(T+p)) T p
    positive (by rfl) (by simp [westMass,pop]) (by
      intro t late inside
      simpa only [Nat.zero_add] using center t late inside)
  refine ⟨t,lower,by omega,?_⟩
  exact ⟨by simpa only [Nat.zero_add] using white,
    by simpa only [Nat.zero_add] using different⟩

def cut (T p : Nat) : Nat → Nat
  | 0 => T
  | n+1 => 2*cut T p n+p

theorem cut_formula (T p n : Nat) : cut T p n+p=2^n*(T+p) := by
  induction n with
  | zero => simp [cut]
  | succ n ih =>
    calc
      cut T p (n+1)+p=2*(cut T p n+p) := by simp only [cut]; omega
      _=2*(2^n*(T+p)) := congrArg (2*·) ih
      _=2^(n+1)*(T+p) := by rw [Nat.pow_succ,Nat.mul_left_comm,←Nat.mul_assoc]

private theorem cut_grows (T p n : Nat) (positive : 0<p) :
    cut T p n<cut T p (n+1) := by
  simp only [cut]
  omega

private theorem cut_mono (T p : Nat) (positive : 0<p) {i j : Nat} (le : i≤j) :
    cut T p i≤cut T p j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    exact Nat.le_trans ih (Nat.le_of_lt (cut_grows T p (i+d) positive))

theorem scheduled_defect (T p : Nat) (positive : 0<p)
    (center : ∀ t, T≤t → cell (t+p) 0=cell t 0) (n : Nat) :
    ∃ t, cut T p n≤t ∧ t<cut T p (n+1) ∧ Defect p t := by
  apply window (cut T p n) p positive
  intro t late _
  exact center t (Nat.le_trans (cut_mono T p positive (Nat.zero_le n)) late)

/-- n distinct disagreements occur before the n-th geometric boundary.
Together with cut_formula this gives an explicit logarithmic lower count. -/
theorem many_defects (T p : Nat) (positive : 0<p)
    (center : ∀ t, T≤t → cell (t+p) 0=cell t 0) (n : Nat) :
    ∃ f : Fin n → Nat,
      (∀ i, T≤f i ∧ f i<cut T p n ∧ Defect p (f i)) ∧
      (∀ i j, i<j → f i<f j) := by
  let witness := fun k => Classical.choose (scheduled_defect T p positive center k)
  have spec (k : Nat) := Classical.choose_spec (scheduled_defect T p positive center k)
  refine ⟨fun i => witness i.val,?_,?_⟩
  · intro i
    exact ⟨Nat.le_trans (cut_mono T p positive (Nat.zero_le i.val)) (spec i.val).1,
      Nat.lt_of_lt_of_le (spec i.val).2.1 (cut_mono T p positive i.isLt),
      (spec i.val).2.2⟩
  · intro i j before
    exact Nat.lt_of_lt_of_le (spec i.val).2.1
      (Nat.le_trans (cut_mono T p positive before) (spec j.val).1)

#print axioms window
#print axioms cut_formula
#print axioms scheduled_defect
#print axioms many_defects
end W51.SponsorSingletonMaskedDefects

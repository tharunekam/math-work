import W51ResetExtremalCost
import W51WeightedWave

/-! The exact worst-case reset cost yields the sharp readiness condition
for the black-wall arrival argument used in the pulse transfer. -/
namespace W51.ExtremalWave
open W51.SevenHistory W51.BlackWave W51.ShieldLightRay W51.MovingPairGrowth
open W51.ResetExtremalCost

def budget : Nat → Nat
  | 0 => 0
  | j+1 =>
    let last := maximum (j+1)-2*j
    if budget j≤last then last else budget j

theorem budget_iff (j r : Nat) :
    budget j≤r ↔ ∀ k, k<j → maximum (k+1)≤r+2*k := by
  induction j with
  | zero => simp [budget]
  | succ j ih =>
    have casesAtEnd : (∀ k, k<j+1 → maximum (k+1)≤r+2*k) ↔
        (∀ k, k<j → maximum (k+1)≤r+2*k) ∧ maximum (j+1)≤r+2*j := by
      constructor
      · intro all
        exact ⟨fun k hk => all k (by omega),all j (by omega)⟩
      · rintro ⟨prev,last⟩ k hk
        by_cases atEnd : k=j
        · subst k
          exact last
        · exact prev k (by omega)
    rw [casesAtEnd,←ih,budget]
    split <;> omega

/-- This equivalence is for uniform reset arrival times at a black
wall. Later physical pulse agreement may have additional causes. -/
theorem uniform_ready (j r : Nat) : budget j≤r ↔
    ∀ (s : Nat → Int → Bool), Evolves s → ∀ (A : Nat) (c : Int),
      (∀ t, A≤t → s t c=true) → ∀ k, k<j → arrival s A c (k+1)≤A+r+2*k := by
  rw [budget_iff]
  constructor
  · intro bound s evol A c wall k inside
    have maxTime := physical_upper (k+1) s evol A c wall
    have allowed := bound k inside
    omega
  · intro bound k inside
    obtain ⟨s,evol,wall,attains⟩ := physical_maximum (k+1)
    have ready := bound s evol 0 0 (fun t _ => wall t) k inside
    rwa [attains,Nat.zero_add] at ready

theorem deadline : W51.WeightedWave.Deadline maximum := by
  intro f k t late
  let u := black f
  let s := W51.DriverExtension.full u
  have update : Evolves s := W51.DriverExtension.evolves u (black_step f)
  have wall (j : Nat) (_ : 0≤j) : s j 0=true :=
    (W51.DriverExtension.east_value u j 0).trans (black_zero f j)
  have ready := physical_upper (k+1) s update 0 0 wall
  have pair := settled s update 0 0 wall k t (by omega)
  rw [show (0 : Int)+2*(k : Int)+1=((2*k+1 : Nat) : Int) by omega,
    show (0 : Int)+2*(k : Int)+2=((2*k+2 : Nat) : Int) by omega] at pair
  exact ⟨(W51.DriverExtension.east_value u t (2*k+1)).symm.trans pair.1,
    (W51.DriverExtension.east_value u t (2*k+2)).symm.trans pair.2⟩

theorem excludes (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T A P r j : Nat) (onset : T≤A)
    (periodic : ∀ t, T≤t → s (t+P) 0=s t 0) (run : EndRun s A r 0)
    (proper : r<P) (long : budget j≤r) (covered : P-r≤4*j) : False :=
  W51.WeightedWave.excludes maximum deadline s start update T A P r j onset periodic
    run proper ((budget_iff j r).1 long) covered

#print axioms budget_iff
#print axioms uniform_ready
#print axioms deadline
#print axioms excludes
end W51.ExtremalWave

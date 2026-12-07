prelude
import FourGate
import DiagonalReturn

namespace Rule30FourGate
open Rule30DiagonalReturn (Profile step run profile)
open Rule30PairSeparation (RuleLaw)
open Rule30PairedRecords (Agrees)

def capture (p : Profile) : Window :=
  ⟨(p.1 0,p.2 0), (p.1 1,p.2 1), (p.1 2,p.2 2), (p.1 3,p.2 3),
   (p.1 4,p.2 4), (p.1 5,p.2 5)⟩

theorem tick_capture (p : Profile) : capture (step p) = tick (capture p) := rfl

theorem ticks_capture (n : Nat) (p : Profile) : capture (run n p) = ticks n (capture p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [run,ticks,←tick_capture,ih]

private theorem blank (p : Profile) (h : ∀ i, i ≤ 5 → p.1 i = false) :
    black (capture p) = false := by
  simp only [black,capture,h 0 (by decide),h 1 (by decide),h 2 (by decide),
    h 3 (by decide),h 4 (by decide),h 5 (by decide),Bool.false_or]

theorem no_four_returns (p : Profile) (anchored : p.2 0 = true)
    (zero : ∀ i, i ≤ 5 → p.1 i = false)
    (four : ∀ i, i ≤ 5 → (run 4 p).1 i = false)
    (eight : ∀ i, i ≤ 5 → (run 8 p).1 i = false)
    (twelve : ∀ i, i ≤ 5 → (run 12 p).1 i = false) : False := by
  have initial : capture p = input (p.2 1) (p.2 2) (p.2 3) (p.2 4) (p.2 5) := by
    simp only [capture,input,anchored,zero 0 (by decide),zero 1 (by decide),
      zero 2 (by decide),zero 3 (by decide),zero 4 (by decide),zero 5 (by decide)]
  have hit := six_sites (p.2 1) (p.2 2) (p.2 3) (p.2 4) (p.2 5)
  rw [←initial,defect,←ticks_capture,←ticks_capture,←ticks_capture,
    blank _ four,blank _ eight,blank _ twelve] at hit
  exact Bool.noConfusion hit

theorem singleton_no_four (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀ z : Int, x 0 z = decide (z=0)) (m : Nat) (age : 4 ≤ m)
    (at0 : Agrees x (m+1)) (at4 : Agrees x (m+5))
    (at8 : Agrees x (m+9)) (at12 : Agrees x (m+13)) : False := by
  let p := profile x (m+12)
  have travel (t b : Nat) (eqn : b+t=m+12) : run t p=profile x b := by
    dsimp only [p]
    rw [←eqn,Rule30DiagonalReturn.travel x ux seed]
  apply no_four_returns p (Rule30DiagonalReturn.edge x ux seed _).2
  · intro i hi
    exact Rule30DiagonalReturn.white x ux seed _ i (by omega) at12
  · rw [travel 4 (m+8) (by omega)]
    intro i hi
    exact Rule30DiagonalReturn.white x ux seed _ i (by omega) at8
  · rw [travel 8 (m+4) (by omega)]
    intro i hi
    exact Rule30DiagonalReturn.white x ux seed _ i (by omega) at4
  · rw [travel 12 m (by omega)]
    intro i hi
    exact Rule30DiagonalReturn.white x ux seed _ i (by omega) at0

end Rule30FourGate
#print axioms Rule30FourGate.tick_capture
#print axioms Rule30FourGate.ticks_capture
#print axioms Rule30FourGate.no_four_returns
#print axioms Rule30FourGate.singleton_no_four

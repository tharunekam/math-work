prelude
import PulsePeriodObstruction

namespace Rule30SingleDefect
open Rule30CheckerPulse (checker orbit translated_single)
open Rule30PulseDiagonals (front)
open Rule30PulsePeriods (Period joint_upper)
open Rule30PulseObstruction (finite_obstruction)

/-- The ordinary orbit with a single even site flipped on the stationary checkerboard. -/
def trace (j r : Nat) : Bool := orbit [0] (j+r) (j:Int) ^^ checker (j:Int)

theorem translate (j r : Nat) : front (j+4) r = trace j r := by
  unfold front trace
  have time : (j+4)+r=4+(j+r) := by omega
  have h := translated_single (j+r) ((j+4:Nat):Int)
  have position : ((j+4:Nat):Int)-4=(j:Int) := by omega
  have parity : ((j+4:Nat):Int)%2=(j:Int)%2 := by omega
  rw [time,h,position]
  simp only [checker,parity]

private theorem times (f : Nat → Bool) (q : Nat) (periodic : Period f q) (s j : Nat) :
    f (j+s*q)=f j := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,periodic,ih]

/-- A spatial equality on any tail extends backwards through a known positive period. -/
private theorem restore (f : Nat → Bool) (q p a : Nat) (pos : 0<q) (periodic : Period f q)
    (tail_ : ∀ j, a≤j → f (j+p)=f j) : Period f p := by
  intro j
  have bound : a ≤ a*q := Nat.le_mul_of_pos_right a pos
  have eq := tail_ (j+a*q) (by omega)
  rw [show j+a*q+p=j+p+a*q by omega,times f q periodic a (j+p),times f q periodic a j] at eq
  exact eq

private theorem transfer {r P : Nat} (a : Nat) (tail_ : ∀ j, a≤j → trace (j+P) r=trace j r) :
    Period (fun j=>front j r) P := by
  apply restore _ (2^(r+1)) P (a+4) (Nat.pow_pos (by decide : 0 < (2:Nat))) (joint_upper r r (Nat.le_refl _))
  intro j hj
  let k := j-4
  have e : j=k+4 := by dsimp [k]; omega
  change front (j+P) r=front j r
  rw [show j+P=(k+P)+4 by omega,e,translate,translate]
  exact tail_ k (by dsimp [k]; omega)

/-- One of the first 10+3m diagonals of the actual singly perturbed orbit
distinguishes shifts by 16+4m arbitrarily far out in space. -/
theorem finite_frequent (m : Nat) : ∃ i, i≤9+3*m ∧ ∀ a, ∃ j, a≤j ∧
    trace (j+(16+4*m)) i ≠ trace j i := by
  classical
  apply Classical.byContradiction
  intro absent
  apply finite_obstruction m
  intro i hi
  have missing : ¬ (∀ a, ∃ j, a≤j ∧ trace (j+(16+4*m)) i≠trace j i) :=
    fun witness => absent ⟨i,hi,witness⟩
  obtain ⟨a, forbidden⟩ := Classical.not_forall.mp missing
  apply transfer a
  intro j hj
  exact Classical.byContradiction (fun neq => forbidden ⟨j,hj,neq⟩)

/-- Every positive spatial shift fails arbitrarily far out on a single fixed
lag of the autonomous single-defect orbit. -/
theorem no_eventual_common_period (P : Nat) (positive : 0<P) : ∃ i, ∀ a, ∃ j, a≤j ∧
    trace (j+P) i ≠ trace j i := by
  classical
  apply Classical.byContradiction
  intro absent
  apply Rule30PulseObstruction.unbounded P positive
  intro i
  have missing : ¬ (∀ a, ∃ j, a≤j ∧ trace (j+P) i≠trace j i) :=
    fun witness => absent ⟨i,witness⟩
  obtain ⟨a, forbidden⟩ := Classical.not_forall.mp missing
  apply transfer a
  intro j hj
  exact Classical.byContradiction (fun neq => forbidden ⟨j,hj,neq⟩)

end Rule30SingleDefect
#print axioms Rule30SingleDefect.translate
#print axioms Rule30SingleDefect.finite_frequent
#print axioms Rule30SingleDefect.no_eventual_common_period

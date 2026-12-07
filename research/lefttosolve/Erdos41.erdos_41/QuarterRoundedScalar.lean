module
prelude
public import QuarterGeometricSafety

@[expose] public section
namespace Erdos41.QuarterGeometricScalar
set_option maxRecDepth 32768
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1000000
def lowerTerm (d : Nat) : Nat :=
  let s := shift d
  (if d=0 then 1 else 2)*(J-d-s)*(QuarterRoundedPowers.approx (4*d+6*s)+QuarterRoundedPowers.approx (2*d+6*s))
def lowerZ := ((List.range (M+1)).map lowerTerm).sum
def remHigh := (8*J*(A^4-B^4)+16*A^4)*(J*(A^12-B^12)+2*A^12)

theorem shifted_bound (x : Nat) (hx : x≤E) :
    A^E*QuarterRoundedPowers.approx x ≤ QuarterRoundedPowers.D^2*(B^x*A^(E-x)) := by
  have h := QuarterRoundedPowers.sound x hx
  change QuarterRoundedPowers.approx x*A^x ≤ QuarterRoundedPowers.D^2*B^x at h
  calc A^E*QuarterRoundedPowers.approx x = (QuarterRoundedPowers.approx x*A^x)*A^(E-x) := by
         have e : A^E=A^x*A^(E-x) := by rw [← Nat.pow_add];congr 1;omega
         rw [e]; ac_rfl
       _ ≤ (QuarterRoundedPowers.D^2*B^x)*A^(E-x) := Nat.mul_le_mul_right _ h
       _ = _ := by ac_rfl

theorem term_bound (d : Nat) (hd : d≤M) : A^E*lowerTerm d ≤ QuarterRoundedPowers.D^2*term d := by
  obtain ⟨_,hx,hy,_⟩ := safe_of_le d hd
  have h := Nat.add_le_add (shifted_bound _ hx) (shifted_bound _ hy)
  rw [← Nat.mul_add,← Nat.mul_add] at h
  let v := (if d=0 then 1 else 2)*(J-d-shift d)
  have h' := Nat.mul_le_mul_left v h
  unfold lowerTerm term
  dsimp [v] at h'
  simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using h'

theorem summed (xs : List Nat) (hx : ∀d∈xs,d≤M) :
    A^E*(xs.map lowerTerm).sum ≤ QuarterRoundedPowers.D^2*(xs.map term).sum := by
  induction xs with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (term_bound _ (hx d List.mem_cons_self))
      (ih (fun e he => hx e (List.mem_cons_of_mem _ he)))

theorem lower_numeric :
    5*remHigh*(QuarterRoundedPowers.D^2)^2 < 4*(A^4-B^4)^4*lowerZ^2 := by decide +kernel

end Erdos41.QuarterGeometricScalar
#print axioms Erdos41.QuarterGeometricScalar.summed
#print axioms Erdos41.QuarterGeometricScalar.lower_numeric

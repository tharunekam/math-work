prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77Saturated

def good (k : Nat) : Prop :=
  (4*(k*k))*20^(2*k) < 2^((k-2)/2)*17^(2*k)

private theorem coefficient (k : Nat) (large : 724≤k) :
    20^4*((k+2)*(k+2)) ≤ (2*17^4)*(k*k) := by
  have floor : 100*k≤k*k := Nat.mul_le_mul_right k (by omega)
  have sq : (k+2)*(k+2)=k*k+4*k+4 := by
    simp only [Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm k 2]
    omega
  rw [sq]
  change 160000*(k*k+4*k+4)≤167042*(k*k)
  omega

private theorem two_step (k : Nat) (large : 724≤k) (prev : good k) : good (k+2) := by
  have exp : 2*(k+2)=2*k+4 := by omega
  have half : ((k+2)-2)/2=(k-2)/2+1 := by omega
  unfold good at *
  rw [exp,half,Nat.pow_add 20,Nat.pow_add 17,Nat.pow_succ 2 ((k-2)/2)]
  calc
    _ = (4*20^(2*k))*(20^4*((k+2)*(k+2))) := by ac_rfl
    _ ≤ (4*20^(2*k))*((2*17^4)*(k*k)) :=
      Nat.mul_le_mul_left _ (coefficient k large)
    _ = ((4*(k*k))*20^(2*k))*(2*17^4) := by ac_rfl
    _ < (2^((k-2)/2)*17^(2*k))*(2*17^4) :=
      Nat.mul_lt_mul_of_pos_right prev (by decide)
    _ = _ := by ac_rfl

set_option exponentiation.threshold 4000 in
set_option maxRecDepth 12000 in
theorem exponential_threshold (k : Nat) (large : 724≤k) :
    (4*(k*k))*20^(2*k) < 2^((k-2)/2)*17^(2*k) := by
  have all : ∀ i : Nat, good (724+i) ∧ good (725+i) := by
    intro i
    induction i with
    | zero => exact ⟨by unfold good; decide,by unfold good; decide⟩
    | succ i ih =>
      rw [show 724+(i+1)=725+i by omega,show 725+(i+1)=(724+i)+2 by omega]
      exact ⟨ih.2,two_step (724+i) (by omega) ih.1⟩
  have h := (all (k-724)).1
  rw [show 724+(k-724)=k by omega] at h
  exact h

end Erdos77Saturated

#print axioms Erdos77Saturated.exponential_threshold

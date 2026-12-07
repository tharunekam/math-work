prelude
import RamseyTensorSums
import RamseyPaleyDuality

namespace Erdos77PaleyTensor

open Erdos77PaleyBase

def charged : List Nat := [1,2,2,3,4,6,7,7,9]
def fiber (i : Nat) := witnessSet (witnesses[i]?.getD (0,0))
def restrictSum (i : Nat) (f : List Nat → Nat) (t : List Nat) := total (fiber i) (fun v => f (v::t))

/-- A lower two-cover of the twelve actual vertices by nine priced witnesses.
This is a statement for arbitrary multiplicities on the actual graph. -/
theorem one_factor (f : Nat → Nat) : 2*total outside f ≤ total charged (fun i => total (fiber i) f) := by
  change 2*(f 2+(f 4+(f 5+(f 6+(f 9+(f 10+(f 11+(f 12+(f 13+(f 14+(f 15+(f 16+(0))))))))))))) ≤ (f 6+(f 10+(f 14+(0))))+((f 2+(f 5+(f 16+(0))))+((f 2+(f 5+(f 16+(0))))+((f 10+(f 12+(f 14+(0))))+((f 4+(f 12+(f 13+(0))))+((f 4+(f 9+(f 16+(0))))+((f 11+(f 13+(f 15+(0))))+((f 11+(f 13+(f 15+(0))))+((f 6+(f 9+(f 16+(0))))+(0)))))))))
  omega

/-- Every Cartesian block of charged witnesses has mass at most K.
The input f may be the indicator of an arbitrary correlated subset. -/
def BlockCap : Nat → Nat → (List Nat → Nat) → Prop
  | 0,K,f => f []≤K
  | s+1,K,f => ∀ i, i∈charged → BlockCap s K (restrictSum i f)

/-- Any arbitrary thinning of a witness product, even with multiplicities,
loses exponentially much mass if every Cartesian block has bounded size. -/
theorem weighted_tensor_cap (s K : Nat) (f : List Nat → Nat) (cap : BlockCap s K f) :
    2^s*wordSum outside s f ≤ 9^s*K := by
  induction s generalizing f with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul,wordSum,BlockCap] using cap
  | succ s ih =>
    let sumO (t : List Nat) := total outside (fun v => f (v::t))
    have single : 2*wordSum outside (s+1) f ≤ total charged (fun i => wordSum outside s (restrictSum i f)) := calc
      _ = wordSum outside s (fun t => 2*sumO t) := (word_scale outside s sumO 2).symm
      _ ≤ wordSum outside s (fun t => total charged (fun i => restrictSum i f t)) :=
        word_mono outside s _ _ (fun t => one_factor (fun v => f (v::t)))
      _ = _ := word_comm outside charged s (fun i => restrictSum i f)
    calc
      _ = 2^s*(2*wordSum outside (s+1) f) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ 2^s*total charged (fun i => wordSum outside s (restrictSum i f)) := Nat.mul_le_mul_left _ single
      _ = total charged (fun i => 2^s*wordSum outside s (restrictSum i f)) := (total_scale _ _ _).symm
      _ ≤ total charged (fun _ => 9^s*K) := total_mono _ _ _ (fun i hi => ih _ (cap i hi))
      _ = 9^(s+1)*K := by rw [total_const,Nat.pow_succ]; change 9*(9^s*K)=(9^s*9)*K; rw [← Nat.mul_assoc,Nat.mul_comm 9 (9^s)]

end Erdos77PaleyTensor
#print axioms Erdos77PaleyTensor.one_factor
#print axioms Erdos77PaleyTensor.weighted_tensor_cap

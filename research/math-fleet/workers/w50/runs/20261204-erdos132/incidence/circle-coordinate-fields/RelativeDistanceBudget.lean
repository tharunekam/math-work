import Mathlib.Tactic

namespace Erdos132.RelativeDistanceBudget

/-- Exact finite summation for rank-one and rank-two extensions, in
subtraction-free form. The local gain includes every earlier site and
the entire initial distance count. -/
theorem square_budget (h n : ℕ) (rank distances weight : ℕ→ℕ)
    (start:rank 0=0) (nextRank:∀i<n,rank (i+1)=rank i+weight i)
    (atMostTwo:∀i<n,weight i≤2)
    (step:∀i<n,2*distances i+weight i*(h+i)≤2*distances (i+1)) :
    (rank n)^2+4*h*rank n+8*distances 0≤8*distances n+2*rank n := by
  have bound (i:ℕ) (hi:i≤n) :
      rank i≤2*i ∧ (rank i)^2+4*h*rank i+8*distances 0≤8*distances i+2*rank i := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have prev := ih (by omega)
      have lt : i<n := by omega
      have maxw := atMostTwo i lt
      have d := nextRank i lt
      have localGain := step i lt
      have adding : 2*rank i*weight i+(weight i)^2≤(4*i+2)*weight i := by
        calc
          _=(2*rank i+weight i)*weight i := by ring
          _≤_ := Nat.mul_le_mul_right _ (by omega)
      constructor
      · omega
      · rw [d]
        nlinarith only [prev.2,adding,localGain]
  exact (bound n le_rfl).2

/-- The finite integer budget including its sharp parity correction. -/
theorem floor_budget {h r t : ℕ} (positive:1≤h)
    (sq:r^2+4*h*r≤8*t+2*r) :
    (h-1)*r+(r+1)^2/4≤2*t := by
  have hs : h=(h-1)+1 := by omega
  have expand : (r+1)^2=r^2+2*r+1 := by ring
  have term : h*r=(h-1)*r+r := by
    calc
      _=((h-1)+1)*r := congrArg (fun q:ℕ => q*r) hs
      _=_ := by ring
  have normalized : 4*((h-1)*r)+r^2+2*r≤8*t := by nlinarith only [sq,term]
  rw [expand]
  omega

end Erdos132.RelativeDistanceBudget
#print axioms Erdos132.RelativeDistanceBudget.square_budget
#print axioms Erdos132.RelativeDistanceBudget.floor_budget

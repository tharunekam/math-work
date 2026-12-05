import ErdosRamseyModel
import ErdosFirstMomentFinite
import Mathlib.Tactic.Ring

namespace Erdos77Model

/-- This certificate evaluates falling factorials in k multiplication
steps, even when the candidate order n is an enormous numeral. -/
theorem first_falling (n k : ℕ) (hk : 2≤k)
    (certificate : 2*n.descFactorial k<k.factorial*2^(k.choose 2)) :
    n<SimpleGraph.diagonalRamsey k := by
  apply Erdos77FirstMoment.classical_first_moment n k hk
  by_contra! bad
  have weighted:=Nat.mul_le_mul_left k.factorial bad
  have eq : k.factorial*(2*n.choose k)=2*n.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose];ring
  rw [eq] at weighted
  omega

theorem alteration_falling (m n k : ℕ) (hk : 2≤k) (mn : m≤n)
    (certificate : 2*n.descFactorial k≤k.factorial*((n-m)*2^(k.choose 2))) :
    m<SimpleGraph.diagonalRamsey k := by
  apply alteration m n k hk mn
  apply Nat.le_of_mul_le_mul_left (c:=k.factorial) _ (Nat.factorial_pos k)
  calc
    k.factorial*(2*n.choose k)=2*n.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose];ring
    _ ≤ k.factorial*((n-m)*2^(k.choose 2)) := certificate

/-- The unrounded deletion budget, scaled by the number of possible
colorings of the edges of a (k+1)-clique. -/
def scaled_retained (k n : ℕ) : ℤ :=
  (n:ℤ)*(2:ℤ)^((k+1).choose 2)-2*(n.choose (k+1):ℤ)

theorem scaled_retained_jump (k n : ℕ) :
    scaled_retained k (n+1)-scaled_retained k n=
      (2:ℤ)^((k+1).choose 2)-2*(n.choose k:ℤ) := by
  unfold scaled_retained
  rw [Nat.choose_succ_succ' n k]
  push_cast
  ring

private theorem increments (f : ℕ→ℤ) (x t : ℕ) (mono : ∀i,i<t → f (x+i)≤f (x+i+1)) :
    f x≤f (x+t) := by
  induction t with
  | zero => exact le_refl _
  | succ t ih => exact (ih (fun i hi=>mono i (by omega))).trans (mono t (by omega))

/-- Two neighboring exact binomial tests certify a global maximum
of the discrete alteration objective over every candidate order. -/
theorem optimal_alteration_order (k p : ℕ)
    (below : 2*(p-1).choose k≤2^((k+1).choose 2))
    (above : 2^((k+1).choose 2)≤2*p.choose k) (n : ℕ) :
    scaled_retained k n≤scaled_retained k p := by
  by_cases early:n≤p
  · have bound:=increments (scaled_retained k) n (p-n) (by
      intro i hi
      have raw:2*(n+i).choose k≤2^((k+1).choose 2) :=
        (Nat.mul_le_mul_left _ (Nat.choose_le_choose k (by omega : n+i≤p-1))).trans below
      have lift:(2:ℤ)*((n+i).choose k:ℤ)≤(2:ℤ)^((k+1).choose 2) := by exact_mod_cast raw
      have jump:=scaled_retained_jump k (n+i)
      omega)
    rwa [show n+(p-n)=p by omega] at bound
  · have bound:=increments (fun z=> -scaled_retained k z) p (n-p) (by
      intro i _
      have raw:2^((k+1).choose 2)≤2*(p+i).choose k :=
        above.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose k (by omega : p≤p+i)))
      have lift:(2:ℤ)^((k+1).choose 2)≤2*((p+i).choose k:ℤ) := by exact_mod_cast raw
      have jump:=scaled_retained_jump k (p+i)
      omega)
    rw [show p+(n-p)=n by omega] at bound
    omega

end Erdos77Model

#print axioms Erdos77Model.first_falling
#print axioms Erdos77Model.alteration_falling
#print axioms Erdos77Model.scaled_retained_jump
#print axioms Erdos77Model.optimal_alteration_order

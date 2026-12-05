prelude
import RamseyInducedBias

namespace Erdos77CliqueEnergy

open Erdos77TripleEnergy Erdos77InducedBias

private theorem nonneg_square (z : Int) : 0≤z*z := by
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using Int.sq_nonneg z

private theorem signs_score {v d c s y : Int} (hv : v=1 ∨ v= -1)
    (hd : d=1 ∨ d= -1) (hc : c=1 ∨ c= -1) (hs : 2≤s)
    (eq : y=c*v*s+(d-c)*v) : (s-2)*(s-2)≤y*y := by
  have bound : s-2≤y ∨ s-2≤ -y := by
    rcases hv with h|h <;> rcases hd with h'|h' <;> rcases hc with h''|h''
      <;> simp [h,h',h''] at eq <;> omega
  rcases bound with plus|minus
  · exact Int.mul_self_le_mul_self (by omega) plus
  · simpa only [Int.neg_mul_neg] using Int.mul_self_le_mul_self (by omega : 0≤s-2) minus

/-- An active row of a signed homogeneous support sees all other active rows with the chosen sign. -/
theorem clique_correlation {n : Nat} (a : Nat → Nat → Int) (v : Nat → Int) (c : Int)
    (ternary : ∀ j, j<n → v j=0 ∨ v j=1 ∨ v j= -1)
    (hom : ∀ i j, i<n → j<n → i≠j → v i≠0 → v j≠0 → a i j=c*(v i*v j))
    {i : Nat} (hi : i<n) (nz : v i≠0) :
    correlation n a v i = c*v i*total n (fun j => v j*v j)+(a i i-c)*v i := by
  have active : v i=1 ∨ v i= -1 := (ternary i hi).resolve_left nz
  unfold correlation
  calc
    _ = total n (fun j => (c*v i)*(v j*v j)+(if i=j then (a i i-c)*v i else 0)) := by
      apply total_congr
      intro j hj
      by_cases same : i=j
      · subst j
        rcases active with h|h <;> simp [h] <;> omega
      · by_cases zero : v j=0
        · simp [zero,same]
        · rw [hom i j hi hj same nz zero]
          simp only [if_neg same,Int.add_zero,Int.mul_assoc]
    _ = _ := by rw [total_add,total_scale,total_single,if_pos hi]

/-- A homogeneous signed support of size s in any orthogonal sign table of order n satisfies
(s-2)² ≤ n. Its size is the squared norm of its zero-or-unit signed indicator. -/
theorem clique_squared_bound {n : Nat} (a : Nat → Nat → Int) (v : Nat → Int) (c : Int)
    (color : c=1 ∨ c= -1) (ternary : ∀ j, j<n → v j=0 ∨ v j=1 ∨ v j= -1)
    (diag : ∀ j, j<n → a j j=1 ∨ a j j= -1)
    (gram : ∀ x, x<n → ∀ y, y<n →
      total n (fun i => a i x*a i y)=if x=y then (n:Int) else 0)
    (hom : ∀ i j, i<n → j<n → i≠j → v i≠0 → v j≠0 → a i j=c*(v i*v j))
    (size : 2≤total n (fun j => v j*v j)) :
    let s := total n (fun j => v j*v j)
    (s-2)*(s-2)≤(n:Int) := by
  let s := total n (fun j => v j*v j)
  let b := (s-2)*(s-2)
  change b≤(n:Int)
  have rows (i : Nat) (hi : i<n) :
      b*(v i*v i)≤correlation n a v i*correlation n a v i := by
    by_cases zero : v i=0
    · simpa only [zero,Int.zero_mul,Int.mul_zero] using nonneg_square (correlation n a v i)
    · have active := (ternary i hi).resolve_left zero
      have hscore := signs_score active (diag i hi) color size (clique_correlation a v c ternary hom hi zero)
      have unit : v i*v i=1 := by rcases active with h|h <;> rw [h] <;> decide
      simpa only [unit,Int.mul_one] using hscore
  have h := sum_mono rows
  rw [total_scale,correlation_energy n a v gram] at h
  exact cancel_pos (m:=s) (by simpa only [Int.mul_comm] using h) (by dsimp [s]; omega)

end Erdos77CliqueEnergy

#print axioms Erdos77CliqueEnergy.clique_correlation
#print axioms Erdos77CliqueEnergy.clique_squared_bound

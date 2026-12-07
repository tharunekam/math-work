module
prelude
public import CriticalGapConsecutiveStrips
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Data.List.Perm
public import Init.Classical

@[expose] public section
namespace Erdos41.CriticalGapExceptionalSites

/-- An arbitrary list of at most d exceptional sites misses a point of each
consecutive run of length d+1. It need not be sorted or duplicate-free. -/
theorem outside (bad : List Nat) (d start : Nat) (small : bad.length≤d) :
    ∃ i≤d, start+i ∉ bad := by
  apply Classical.byContradiction
  intro none
  have covers : List.range' start (d+1) ⊆ bad := by
    intro h hh
    obtain ⟨i,less,eq⟩ := List.mem_range'.mp hh
    have ident : h=start+i := by simpa only [Nat.one_mul] using eq
    rw [ident]
    exact Classical.byContradiction fun without => none ⟨i,by omega,without⟩
  have card := (List.nodup_range' (s:=start) (n:=d+1) 1).length_le_of_subset covers
  rw [List.length_range'] at card
  omega

/-- If all pairs in the two runs are separated, all but d exceptional sites cannot
belong to one class whose pairwise normalized values are close. -/
theorem count (G : Nat → Nat) (t R a : Nat) (bad : List Nat)
    (separate : ∀ i j : Nat, i≤R/(t+1) → j≤R/(t+1) →
      t*(G (a+R-j))^3*(a+i)^2 < (t-16)*(G (a+i))^3*(a+R-j)^2)
    (close : ∀ x z : Nat, a≤x → x≤a+R → a≤z → z≤a+R → x∉bad → z∉bad →
      (t-16)*(G x)^3*z^2 ≤ t*(G z)^3*x^2) :
    R/(t+1)<bad.length := by
  apply Nat.lt_of_not_ge
  intro small
  let d := R/(t+1)
  have dr : d≤R := Nat.div_le_self R (t+1)
  obtain ⟨i,il,goodX⟩ := outside bad d a small
  obtain ⟨k,kl,goodZ⟩ := outside bad d (a+R-d) small
  let j := d-k
  have je : j≤d := Nat.sub_le d k
  have zi : a+R-j=a+R-d+k := by dsimp [j]; omega
  have cut := separate i j il je
  rw [zi] at cut
  apply Nat.not_lt_of_ge (close (a+i) (a+R-d+k) (by omega) (by omega)
    (by omega) (by omega) goodX goodZ)
  exact cut

end Erdos41.CriticalGapExceptionalSites
#print axioms Erdos41.CriticalGapExceptionalSites.outside
#print axioms Erdos41.CriticalGapExceptionalSites.count

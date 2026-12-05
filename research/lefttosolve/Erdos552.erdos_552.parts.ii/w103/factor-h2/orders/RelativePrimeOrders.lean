import PartialOrderBounds

/-! The degree in the truncated prime square divided by sqrt n tends to one when relative prime gaps tend to zero. -/
namespace Ramsey552.RelativePrimeOrders
open RegularOrders

/-- Finite integer version of the asymptotic lower bound, with an explicit rounding error. -/
theorem degree_ratio {n p d : Nat} (large : 6≤n.sqrt) (pos : 0<d)
    (above : n.sqrt<p) (twice : p≤2*n.sqrt) (close : d*p≤(d+1)*n.sqrt) :
    ∃ k, 2≤k ∧ k%2=0 ∧ (k+1)*p≤n ∧ n≤p*p ∧ d*n.sqrt≤(d+1)*(k+3) := by
  let s := n.sqrt
  let t := n/p
  have zero : 0<p := by omega
  have ss : s*s≤n := Nat.sqrt_le n
  have six : 6*s≤s*s := Nat.mul_le_mul_right s large
  have tp : 3≤t := by
    apply (Nat.le_div_iff_mul_le zero).mpr
    change p≤2*s at twice
    omega
  let k := 2*((t-1)/2)
  have kt : k+1≤t := by dsimp [k];omega
  have tk : t+1≤k+3 := by dsimp [k];omega
  have remaining := Nat.mod_lt n zero
  have divided := Nat.mod_add_div n p
  have ceiling : n<p*(t+1) := by dsimp [t];rw [Nat.mul_add,Nat.mul_one];omega
  have s1 := Nat.lt_succ_sqrt n
  change n<(s+1)*(s+1) at s1
  have np : n≤p*p := Nat.le_trans (Nat.le_of_lt s1) (Nat.mul_self_le_mul_self above)
  have weighted : (d*s)*s < ((d+1)*(t+1))*s := calc
    _ = d*(s*s) := Nat.mul_assoc _ _ _
    _ ≤ d*n := Nat.mul_le_mul_left d ss
    _ < d*(p*(t+1)) := Nat.mul_lt_mul_of_pos_left ceiling pos
    _ = (d*p)*(t+1) := (Nat.mul_assoc _ _ _).symm
    _ ≤ ((d+1)*s)*(t+1) := Nat.mul_le_mul_right (t+1) close
    _ = _ := by grind
  have ratio := Nat.lt_of_mul_lt_mul_right weighted
  refine ⟨k,by dsimp [k];omega,by dsimp [k];omega,?_,np,?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_right p kt) (Nat.div_mul_le_self n p)
  · exact Nat.le_trans (Nat.le_of_lt ratio) (Nat.mul_le_mul_left (d+1) tk)

theorem dense_at_order {prime : Nat→Prop}
    (build : ∀ {k n p : Nat},2≤k → k%2=0 → prime p → (k+1)*p≤n → n≤p*p → ExistsAt k n)
    {n p d : Nat} (primeP : prime p) (large : 6≤n.sqrt) (pos : 0<d)
    (above : n.sqrt<p) (twice : p≤2*n.sqrt) (close : d*p≤(d+1)*n.sqrt) :
    ∃ k, k%2=0 ∧ ExistsAt k n ∧ d*n.sqrt≤(d+1)*(k+3) := by
  obtain ⟨k,hk,even,lo,hi,ratio⟩ := degree_ratio large pos above twice close
  exact ⟨k,even,build hk even primeP lo hi,ratio⟩

/-- The usual relative prime interval property suffices uniformly at all large orders. -/
theorem every_large_order {prime : Nat→Prop}
    (build : ∀ {k n p : Nat},2≤k → k%2=0 → prime p → (k+1)*p≤n → n≤p*p → ExistsAt k n)
    (primes : ∀ d,0<d → ∃ B,∀ s, B≤s → ∃ p, prime p ∧ s<p ∧ d*p≤(d+1)*s)
    (d : Nat) (pos : 0<d) :
    ∃ B, ∀ n, B≤n.sqrt → ∃ k, k%2=0 ∧ ExistsAt k n ∧ d*n.sqrt≤(d+1)*(k+3) := by
  obtain ⟨B,dense⟩ := primes d pos
  refine ⟨B+6,?_⟩
  intro n large
  obtain ⟨p,hp,above,near⟩ := dense n.sqrt (by omega)
  have twice : p≤2*n.sqrt := by
    apply Nat.le_of_not_gt;intro bad
    have more := Nat.mul_lt_mul_of_pos_left bad pos
    have high := Nat.mul_le_mul_right n.sqrt (by omega : d+1≤2*d)
    have high' : (d+1)*n.sqrt≤d*(2*n.sqrt) := by
      calc
        _ ≤ (2*d)*n.sqrt := high
        _ = _ := by grind
    omega
  exact dense_at_order build hp (by omega) pos above twice near

#print axioms degree_ratio
#print axioms dense_at_order
#print axioms every_large_order
end Ramsey552.RelativePrimeOrders

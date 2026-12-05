import PartialOrderBounds

/-! A prime interval that certifies every order of a fixed scheduled degree simultaneously. -/
namespace Ramsey552.ObstructionPrimeGap
open RegularOrders

theorem cover {k c n p : Nat} (lo : (k+c+1)^2≤n) (hi : n<(k+c+3)^2)
    (left : k+c+3≤p) (right : p≤k+2*c+1) : (k+1)*p≤n ∧ n≤p*p := by
  have first := Nat.mul_le_mul_left (k+1) right
  have lower : (k+1)*(k+2*c+1)≤(k+c+1)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    grind
  have upper := Nat.mul_self_le_mul_self left
  simp only [Nat.pow_two] at hi
  exact ⟨Nat.le_trans first (Nat.le_trans lower lo),Nat.le_trans (Nat.le_of_lt hi) upper⟩

/-- One missing order forces a prime-free interval of length c−1 independent of that order. -/
theorem missing_forces_gap {prime : Nat→Prop}
    (build : ∀ {k n p : Nat},2≤k → k%2=0 → prime p → (k+1)*p≤n → n≤p*p → ExistsAt k n)
    {k c n : Nat} (positive : 2≤k) (even : k%2=0) (lo : (k+c+1)^2≤n) (hi : n<(k+c+3)^2)
    (missing : ¬ ExistsAt k n) : ∀ p, k+c+3≤p → p≤k+2*c+1 → ¬prime p := by
  intro p left right primeP
  have ⟨base,ceiling⟩ := cover lo hi left right
  exact missing (build positive even primeP base ceiling)

/-- For a prime p at or above sqrt n, the degree loss is at most its distance from sqrt n plus two. -/
theorem additive_deficit {n p : Nat} (pos : 0<p) (above : n.sqrt≤p) :
    n.sqrt≤2*((n/p-1)/2)+(p-n.sqrt)+2 := by
  let s := n.sqrt
  let h := p-s
  have equal : p=s+h := by dsimp [h,s];omega
  by_cases enough : h≤s
  · have product : (s-h)*p≤s*s := by
      have identity (a b : Nat) : a*((a+b)+b)+b*b=(a+b)*(a+b) := by grind
      have use := identity (s-h) h
      rw [Nat.sub_add_cancel enough,←equal] at use
      omega
    have t := (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans product (Nat.sqrt_le n))
    dsimp [s,h] at *
    omega
  · dsimp [s,h] at enough
    omega

#print axioms cover
#print axioms missing_forces_gap
#print axioms additive_deficit
end Ramsey552.ObstructionPrimeGap

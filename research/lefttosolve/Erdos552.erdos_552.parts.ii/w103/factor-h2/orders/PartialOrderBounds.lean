import PrimeOrderBounds
import PrimeBandArithmetic

/-! Arithmetic consequences of an interval of regular orders for a single prime. -/
namespace Ramsey552.PartialOrderBounds
open RegularOrders

/-- Bertrand at floor(sqrt(n)) gives a prime in exactly the interval needed by the construction. -/
theorem find_prime {prime : Nat→Prop}
    (bertrand : ∀ s : Nat, s≠0 → ∃ p, prime p ∧ s<p ∧ p≤2*s)
    {k n : Nat} (room : (2*(k+1))^2≤n) :
    ∃ p, prime p ∧ (k+1)*p≤n ∧ n≤p*p := by
  let s := n.sqrt
  have size : 2*(k+1)≤s := by
    by_cases h : 2*(k+1)≤s
    · exact h
    · have small := Nat.mul_self_le_mul_self (show s+1≤2*(k+1) by omega)
      have top := Nat.lt_succ_sqrt n
      simp only [Nat.pow_two] at room
      change n<(s+1)*(s+1) at top
      omega
  obtain ⟨p,hp,lower,upper⟩ := bertrand s (by omega)
  have sq := Nat.sqrt_le n
  change s*s≤n at sq
  have order : (k+1)*p≤n := calc
    _ ≤ (k+1)*(2*s) := Nat.mul_le_mul_left (k+1) upper
    _ = (2*(k+1))*s := by grind
    _ ≤ s*s := Nat.mul_le_mul_right s size
    _ ≤ n := sq
  have step := Nat.lt_succ_sqrt n
  change n<(s+1)*(s+1) at step
  exact ⟨p,hp,order,Nat.le_trans (Nat.le_of_lt step) (Nat.mul_self_le_mul_self lower)⟩

theorem all_after {prime : Nat→Prop}
    (bertrand : ∀ s : Nat, s≠0 → ∃ p, prime p ∧ s<p ∧ p≤2*s)
    (build : ∀ {k n p : Nat},2≤k → k%2=0 → prime p → (k+1)*p≤n → n≤p*p → ExistsAt k n)
    {k n : Nat} (hk : 2≤k) (even : k%2=0) (room : (2*(k+1))^2≤n) : ExistsAt k n := by
  obtain ⟨p,prime,lo,hi⟩ := find_prime bertrand room
  exact build hk even (p:=p) prime lo hi

/-- One prime covers the entire scheduled band when the degree lies at a fixed odd offset. -/
theorem square_band {k c p : Nat} (hc : 2≤c) (eq : p=k+PrimeBandArithmetic.gap c) :
    (k+1)*p≤(k+c+1)^2 ∧ (k+c+3)^2≤p*p := by
  let g := PrimeBandArithmetic.gap c
  have low : c+3≤g := by dsimp [g,PrimeBandArithmetic.gap];omega
  have bound : g≤c+4 := by dsimp [g,PrimeBandArithmetic.gap];omega
  have coef : g+1≤2*(c+1) := by dsimp [g,PrimeBandArithmetic.gap];omega
  have constant : g≤(c+1)*(c+1) := by
    have scaled := Nat.mul_le_mul_right c hc
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
    omega
  have linear := Nat.mul_le_mul_left k coef
  change p=k+g at eq
  constructor
  · rw [eq]
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
    grind
  · simp only [Nat.pow_two]
    exact Nat.mul_self_le_mul_self (by omega)

#print axioms find_prime
#print axioms all_after
#print axioms square_band
end Ramsey552.PartialOrderBounds

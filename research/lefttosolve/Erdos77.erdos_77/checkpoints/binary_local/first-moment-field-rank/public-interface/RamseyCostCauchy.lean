module
prelude
public import RamseyHeightSublinear
public import Init.Omega

public section

namespace Erdos77RankCost

/-- The Cauchy condition for the ratios u(k)/k, written in integers.
Swapping m and n supplies the other direction of the absolute value. -/
@[expose] def RatioCauchy (u : Nat → Nat) : Prop :=
  ∀ p : Nat, ∃ start : Nat, ∀ m n, start≤m → start≤n →
    p*(u m*n)≤p*(u n*m)+m*n

private theorem transfer {u v : Nat → Nat}
    (forward : ∀ n,0<n → v n≤u n+height n)
    (reverse : ∀ n,0<n → u n≤v n+height n) (cauchy : RatioCauchy u) :
    RatioCauchy v := by
  intro p
  obtain ⟨start,h⟩ := cauchy (3*p)
  let bound := (3*p+6)*(3*p+1)
  refine ⟨start+bound+1,?_⟩
  intro m n hm hn
  have gap (a b : Nat) (large : bound≤a) (x y : Nat) (close : x≤y+height a) :
      (3*p)*(x*b)≤(3*p)*(y*b)+a*b := by
    have h1 := Nat.mul_le_mul_right b close
    rw [Nat.add_mul] at h1
    have h2 := Nat.mul_le_mul_left (3*p) h1
    rw [Nat.mul_add] at h2
    have h3 := Nat.mul_le_mul_right b (eventually_small_height (3*p) a large)
    rw [Nat.mul_assoc] at h3
    omega
  have l := gap m n (by omega) _ _ (forward m (by omega))
  have middle := h m n (by omega) (by omega)
  have r := gap n m (by omega) _ _ (reverse n (by omega))
  rw [Nat.mul_comm n m] at r
  simp only [Nat.mul_assoc] at l middle r
  omega

/-- For optimal field-rank/edit budgets within the proved window, normalized
Cauchy behavior is equivalent to normalized dyadic log-order Cauchy behavior. -/
theorem cost_cauchy_iff {cost order : Nat → Nat}
    (window : ∀ k, 0<k → cost k≤height (order k) ∧
      height (order k)≤cost k+height k) :
    RatioCauchy cost ↔ RatioCauchy (fun k => height (order k)) := by
  have hi (k : Nat) (hk : 0<k) := (window k hk).2
  have lo (k : Nat) (hk : 0<k) : cost k≤height (order k)+height k := by
    have h := (window k hk).1
    omega
  exact ⟨transfer hi lo,transfer lo hi⟩

end Erdos77RankCost

#print axioms Erdos77RankCost.cost_cauchy_iff

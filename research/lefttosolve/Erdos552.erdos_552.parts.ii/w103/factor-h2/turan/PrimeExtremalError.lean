import TuranExtrema

/-! A finite additive bound, in terms of a single prime, on the edge cost of
regularity in a quadrilateral-free graph. Counts here are twice ordinary edges. -/
namespace Ramsey552.PrimeExtremalError
open EdgePentagons RegularOrders TuranComparison TuranExtrema

theorem realized_degree {n p : Nat} (prime : TruncatedOrders.Prime p)
    (above : n.sqrt<p) (room : 3*p≤n) :
    ∃ k : Nat, 2≤k ∧ k%2=0 ∧ ExistsAt k n ∧ n.sqrt≤k+(p-n.sqrt)+2 := by
  let k := 2*((n/p-1)/2)
  have pos : 0<p := by omega
  have long : 3≤n/p := (Nat.le_div_iff_mul_le pos).mpr room
  have two : 2≤k := by dsimp [k];omega
  have even : k%2=0 := by dsimp [k];omega
  have cover : (k+1)*p≤n := Nat.le_trans (Nat.mul_le_mul_right p (show k+1≤n/p by dsimp [k];omega))
    (Nat.div_mul_le_self n p)
  have high : n<(n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
  have square : (n.sqrt+1)*(n.sqrt+1)≤p*p := Nat.mul_self_le_mul_self above
  exact ⟨k,two,even,TruncatedOrders.realizes two even prime cover (Nat.le_trans (Nat.le_of_lt high) square),
    ObstructionPrimeGap.additive_deficit pos (by omega)⟩

theorem loss {n p : Nat} (prime : TruncatedOrders.Prime p) (above : n.sqrt<p)
    (room : 3*p≤n) :
    0≤exDirected n-rexDirected n ∧
      exDirected n-rexDirected n≤(n:Int)*((p-n.sqrt : Nat)+4) := by
  obtain ⟨k,_,_,⟨H,regular⟩,quality⟩ := realized_degree prime above room
  have cap := upper (extremalGraph n)
  change exDirected n≤_ at cap
  have lower := rex_dominates H regular
  rw [regular_count H regular] at lower
  have room' : (n.sqrt:Int)+2≤(k:Int)+((p-n.sqrt : Nat):Int)+4 := by omega
  have times := Int.mul_le_mul_of_nonneg_left room' (show 0≤(n:Int) by omega)
  have monotone := rex_le_ex n
  constructor
  · omega
  · simp only [Int.mul_add] at times cap ⊢
    omega

#print axioms realized_degree
#print axioms loss
end Ramsey552.PrimeExtremalError

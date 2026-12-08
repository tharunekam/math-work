import Std

namespace Erdos132.PolygonPaletteCount

/-- If each pair of successive steps skips an index in at least one of two ordered
palettes, the two index spans grow by at least five every two rows. -/
theorem sum_span {L : Nat} {x y : Nat → Nat}
    (inc : ∀ i, i+1<L → x i<x (i+1) ∧ y i<y (i+1))
    (skip : ∀ i, i+2<L → x i+2<x (i+2) ∨ y i+2<y (i+2))
    (k : Nat) (hk : 2*k<L) : 5*k+x 0+y 0 ≤ x (2*k)+y (2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have next : 2*k+2<L := by omega
    have h := ih (by omega)
    have g := inc (2*k) (by omega)
    have g' := inc (2*k+1) (by omega)
    have sk := skip (2*k) next
    have two : 2*(k+1)=2*k+2 := by omega
    rw [two]
    rcases sk with hx | hy <;> omega

/-- L old rank matches among input size N and old palette size s force a
simultaneous consecutive triple as soon as 5L exceeds 2(N+s+1). -/
theorem matched_count {N s L : Nat} {x y : Nat → Nat}
    (bound : ∀ i, i<L → x i<N ∧ y i<s)
    (inc : ∀ i, i+1<L → x i<x (i+1) ∧ y i<y (i+1))
    (skip : ∀ i, i+2<L → x i+2<x (i+2) ∨ y i+2<y (i+2)) :
    5*L≤2*(N+s+1) := by
  by_cases empty : L=0
  · omega
  let k := (L-1)/2
  have hk : 2*k<L := by dsimp [k]; omega
  have span := sum_span inc skip k hk
  have ends := bound (2*k) hk
  have sizes : L=2*k+1 ∨ L=2*k+2 := by dsimp [k]; omega
  rcases sizes with odd | even
  · omega
  · have extra := inc (2*k) (by omega)
    have last := bound (2*k+1) (by omega)
    omega

theorem new_value_lower_bound {N s L t : Nat} (size : s≤N)
    (loss : N≤L+t) (matched : 5*L≤2*(N+s+1)) : s≤5*t+2 := by omega

theorem two_new_when_large {N s L t : Nat} (large : 8≤s) (size : s≤N)
    (loss : N≤L+t) (matched : 5*L≤2*(N+s+1)) : 2≤t := by
  have h := new_value_lower_bound size loss matched
  omega

end Erdos132.PolygonPaletteCount

#print axioms Erdos132.PolygonPaletteCount.sum_span
#print axioms Erdos132.PolygonPaletteCount.matched_count
#print axioms Erdos132.PolygonPaletteCount.new_value_lower_bound
#print axioms Erdos132.PolygonPaletteCount.two_new_when_large

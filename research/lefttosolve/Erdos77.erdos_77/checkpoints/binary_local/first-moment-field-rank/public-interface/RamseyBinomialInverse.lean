module
public import RamseyCenteredFactorial

public section

namespace Erdos77BinomialInverse

/-- Invert a binomial threshold to at most two consecutive integers.
The threshold parameter u is the floor of the scaled rth root. -/
theorem two_candidate_bracket (r B u : ℕ) (hr : 0<r)
    (root_lo : u^r≤2^r*(r.factorial*B)) (root_hi : 2^r*(r.factorial*B)<(u+1)^r)
    (fits : r≤(u+r-1)/2+1)
    (wide : (r-1)^2+1≤2*(2*((u+r-1)/2)+1-r)) :
    ((u+r-1)/2).choose r≤B ∧ (∀ n, n.choose r≤B → n≤(u+r)/2) := by
  let L := (u+r-1)/2
  have scales : 0<2^r*r.factorial := Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) r.factorial_pos
  have w := centered_choose L r fits wide
  have center : 2*L+1-r≤u := by dsimp [L]; omega
  have low : L.choose r≤B := by
    have z := (w.2.trans (Nat.pow_le_pow_left center r)).trans root_lo
    apply Nat.le_of_mul_le_mul_left (c:=2^r*r.factorial) _ scales
    simpa only [Nat.mul_assoc] using z
  refine ⟨low,?_⟩
  intro n hn
  by_cases small : n≤L
  · dsimp only [L] at small
    omega
  have order : 2*L+1-r≤2*n+1-r := by omega
  have ww := centered_choose n r (by omega) (Nat.le_trans wide (Nat.mul_le_mul_left 2 order))
  have lim : (2*n-r)^r<(u+1)^r :=
    (ww.1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn))).trans_lt root_hi
  have top : 2*n-r≤u := by
    by_contra bad
    have v := Nat.pow_le_pow_left (show u+1≤2*n-r by omega) r
    omega
  omega

/-- A single test of the upper candidate resolves the exact largest
integer, including the case when both candidate expressions coincide. -/
theorem choose_exact_maximum (r B u : ℕ) (hr : 0<r)
    (root_lo : u^r≤2^r*(r.factorial*B)) (root_hi : 2^r*(r.factorial*B)<(u+1)^r)
    (fits : r≤(u+r-1)/2+1)
    (wide : (r-1)^2+1≤2*(2*((u+r-1)/2)+1-r)) :
    let winner := if ((u+r)/2).choose r≤B then (u+r)/2 else (u+r-1)/2
    winner.choose r≤B ∧ (∀ n,n.choose r≤B → n≤winner) := by
  have b := two_candidate_bracket r B u hr root_lo root_hi fits wide
  dsimp only
  split
  next h => exact ⟨h,b.2⟩
  next h =>
    refine ⟨b.1,?_⟩
    intro n hn
    have ceiling := b.2 n hn
    by_contra above
    have tie : n=(u+r)/2 := by omega
    exact h (tie ▸ hn)

end Erdos77BinomialInverse

#print axioms Erdos77BinomialInverse.two_candidate_bracket
#print axioms Erdos77BinomialInverse.choose_exact_maximum

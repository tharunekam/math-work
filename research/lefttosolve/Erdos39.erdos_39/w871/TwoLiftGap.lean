module
prelude
public import Init.ByCases
public import Init.RCases
public import Init.Omega
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Int.Pow

public section

namespace Erdos39.TwoLiftGap

/-- In a pair-comparison, a rank gap difference of at least k costs at least c*k. -/
private theorem scaled_step {c g h k : Int} (hc : 0 ≤ c) (hs : g+k ≤ h) :
    c*g+c*k ≤ c*h := by
  have hmul := Int.mul_le_mul_of_nonneg_left hs hc
  rwa [Int.mul_add] at hmul

/-- Two (possibly distinct) ordinary arcs have unique high differences whenever
the two possible low increments cannot be a full slope apart. -/
theorem narrow_gap {c g h a b s t : Int} (hc : 0 ≤ c) (hst : s+t ≤ c)
    (ha : -s<a ∧ a<s) (hb : -t<b ∧ b<t) (he : c*g+a=c*h+b) : g=h := by
  by_cases hg : g<h
  · have hs := scaled_step hc (show g+1≤h by omega)
    rw [Int.mul_one] at hs
    omega
  · by_cases hh : h<g
    · have hs := scaled_step hc (show h+1≤g by omega)
      rw [Int.mul_one] at hs
      omega
    · omega

/-- Equal-parity rank gaps can only differ by at least two. Therefore the
recoverable width of each arc can be as large as the common slope. -/
theorem lifted_gap {c g h a b : Int} (hc : 0≤c)
    (ha : -c<a ∧ a<c) (hb : -c<b ∧ b<c) (hp : g%2=h%2)
    (he : c*g+a=c*h+b) : g=h := by
  by_cases hg : g<h
  · have hs := scaled_step hc (show g+2≤h by omega)
    omega
  · by_cases hh : h<g
    · have hs := scaled_step hc (show h+2≤g by omega)
      omega
    · omega

@[expose] def polynomial (i : Int) : Int := 4*(i*i)+i

private theorem parity_polynomial (i : Int) : polynomial i % 2 = i % 2 := by
  unfold polynomial
  rw [Int.add_emod, Int.mul_emod 4 (i*i) 2]
  change ((0*(i*i%2))%2+i%2)%2=i%2
  simp only [Int.zero_mul, Int.zero_emod, Int.zero_add, Int.emod_emod]

@[expose] def low (p u i : Int) : Int := (polynomial i-u)%(2*p)

@[expose] def mark (c p u i : Int) : Int := c*i+low p u i

theorem parity_mark {c : Int} (hc : c%2=0) (p u i : Int) :
    (mark c p u i)%2 = (i-u)%2 := by
  unfold mark low
  rw [Int.add_emod, Int.mul_emod c i 2, hc, Int.zero_mul]
  simp only [Int.zero_emod, Int.zero_add, Int.emod_emod]
  rw [Int.emod_emod_of_dvd _ (show (2:Int)∣2*p from ⟨p,rfl⟩)]
  rw [Int.sub_emod (polynomial i), parity_polynomial, ← Int.sub_emod]

theorem parity_difference {c : Int} (hc : c%2=0) (p u i j : Int) :
    (mark c p u i - mark c p u j)%2 = (i-j)%2 := by
  rw [Int.sub_emod, parity_mark hc, parity_mark hc, ← Int.sub_emod]
  congr 1
  omega

/-- Equal encoded differences in separate lifted arcs recover the integer rank
gap without requiring digit increments to lie in a half-slope interval. -/
theorem recover_lifted {c p u v i j a b : Int} (hc : 0≤c) (hce : c%2=0)
    (hx : -c<low p u i-low p u j ∧ low p u i-low p u j<c)
    (hy : -c<low p v a-low p v b ∧ low p v a-low p v b<c)
    (he : mark c p u i-mark c p u j = mark c p v a-mark c p v b) : i-j=a-b := by
  have hpar := congrArg (fun z : Int => z%2) he
  change (_-_)%2 = (_-_)%2 at hpar
  rw [parity_difference hce, parity_difference hce] at hpar
  apply lifted_gap hc hx hy hpar
  rw [Int.mul_sub, Int.mul_sub]
  unfold mark at he
  omega

end Erdos39.TwoLiftGap

import NaturalShade
import TrialPrime
import DivisorFamily

namespace Erickson.EnumeratedPalette

/-- A divisor-table witness over any prime residue field yields an actual
symmetric exact coloring on the natural numbers avoiding m on every infinite set. -/
theorem avoiding_of_prime_interval {lo hi m g a q L d : Nat}
    (prime : EricksonParallel.PrimeDivisors q) (hd : 0 < d) (ha : 0 < a) (hg : 0 < g)
    (mlo : lo ≤ m) (mhi : m ≤ hi) (left : hi ≤ L+q+2) (right : L+2 ≤ lo)
    (cut : a*q < L) (congruent : (L+g)%a=0) (plane : g≤a*q*q-L)
    (cap : g≤(a*L-1)/d-L) (maximum : ∀ x, x≤a → x∣L → x≤d) : Avoiding (m+g) m := by
  obtain ⟨b,r,large,room,positive,bound,count,avoid⟩ :=
    Erickson.AffineDivisor.from_interval_general hd ha hg mlo mhi left right cut congruent plane cap maximum
  obtain ⟨shade,sym,onto,sat⟩ :=
    EricksonParallel.prime_residue_shade prime room large positive bound
  exact avoiding_of_shade count shade sym onto sat avoid

/-- For each target in the stated interval the order-1039 plane supplies an
exact (m+405,000,000)-coloring of the infinite complete graph avoiding m. -/
theorem gap405000000 {m : Nat} (lo : 1349646 ≤ m) (hi : m ≤ 1350685) :
    Avoiding (m+405000000) m := by
  obtain ⟨b,r,large,room,positive,bound,count,avoid⟩ := Erickson.AffineDivisor.example_interval lo hi
  obtain ⟨shade,sym,onto,sat⟩ := EricksonParallel.prime_residue_shade EricksonParallel.prime_1039_by_trial room large positive bound
  exact avoiding_of_shade count shade sym onto sat avoid

/-- In total 1,040 targets and 336,367 distinct gaps. -/
theorem gap_family {m k : Nat} (lo : 1349646 ≤ m) (hi : m ≤ 1350685) (hk : k < 336367) :
    Avoiding (m+(1292+1294*k)) m := by
  obtain ⟨b,r,large,room,positive,bound,count,avoid⟩ := Erickson.AffineDivisor.example_family lo hi hk
  obtain ⟨shade,sym,onto,sat⟩ := EricksonParallel.prime_residue_shade EricksonParallel.prime_1039_by_trial room large positive bound
  exact avoiding_of_shade count shade sym onto sat avoid

end Erickson.EnumeratedPalette

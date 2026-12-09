import SierpinskiOptimalLower
import SierpinskiOptimalUpper

namespace SierpinskiMinimax

abbrev passes (n : Nat) := SierpinskiOptimalFiniteRange.passes
  (SierpinskiOptimalBitmap.headMasks++SierpinskiOptimalBitmap.tailMasks) n

/-- Every eligible argument has some valid Type I triple of width at most B. -/
def Suffices (eligible : Nat → Prop) (lo hi B : Nat) : Prop :=
  ∀ n : Nat, lo<n → n≤hi → eligible n → n%278460=1 → passes n=true →
    ∃ a d f : Nat, 0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧ 5*a*d ∣ n+f ∧ 5*a*d≤B

private theorem extremal_input : SierpinskiOptimalLower.p%278460=1 ∧
    passes SierpinskiOptimalLower.p=true := by decide +kernel

theorem exact_on_interval {eligible : Nat → Prop} {lo hi B : Nat}
    (present : eligible SierpinskiOptimalLower.p) (nonunit : 1≤lo)
    (low : lo<SierpinskiOptimalLower.p) (high : SierpinskiOptimalLower.p≤hi) (cap : hi≤10^17) :
    Suffices eligible lo hi B ↔ 11845≤B := by
  constructor
  · intro cover
    obtain ⟨a,d,f,ha,hd,_,factor,hit,cost⟩ :=
      cover _ low high present extremal_input.1 extremal_input.2
    exact le_trans (SierpinskiOptimalLower.lowest_width ha hd factor hit) cost
  · intro width n below above _ base masks
    obtain ⟨⟨a,d,f⟩,_,ha,hd,hf,factor,hit,cost⟩ :=
      SierpinskiOptimalFiniteRange.bounded_cover (lt_of_le_of_lt nonunit below)
        (le_trans above cap) base masks
    exact ⟨a,d,f,ha,hd,hf,factor,hit,le_trans cost width⟩

theorem registered (B : Nat) :
    Suffices (fun _ => True) (10^15) (10^17) B ↔ 11845≤B :=
  exact_on_interval True.intro (by decide) (by decide +kernel) (by decide +kernel) (le_refl _)

theorem full_nonunit (B : Nat) : Suffices (fun _ => True) 1 (10^17) B ↔ 11845≤B :=
  exact_on_interval True.intro (le_refl _) (by decide +kernel) (by decide +kernel) (le_refl _)

theorem registered_primes (B : Nat) :
    Suffices Nat.Prime (10^15) (10^17) B ↔ 11845≤B :=
  exact_on_interval SierpinskiOptimalLower.prime (by decide) (by decide +kernel)
    (by decide +kernel) (le_refl _)

#print axioms exact_on_interval
#print axioms registered
#print axioms full_nonunit
#print axioms registered_primes

end SierpinskiMinimax

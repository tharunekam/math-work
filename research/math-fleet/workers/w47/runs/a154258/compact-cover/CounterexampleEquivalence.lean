module

public import FibonacciCriterion
public import LocalCriterion
import all Positive

@[expose] public section
namespace A154258.Compact

def BoundedFrequently (k ε : Nat) : Prop :=
  ∀ N, ∃ n ≥ N, n%2 = ε ∧ ∃ P : Finset Nat,
    P.card ≤ k ∧ (∀ p ∈ P, p.Prime ∧ Odd p) ∧
    ∀ x ∈ Shifts ε, x+3 ≤ n → ∃ p ∈ P, p ∣ n-x

def BadProgression (ε : Nat) : Prop := ∃ b d : Nat, 5 ≤ b ∧ 0 < d ∧
  ∀ j, (b+d*j)%2 = ε ∧ ¬SunRep (b+d*j)

/-- A bounded number of odd prime divisors can hit all eligible residuals at
arbitrarily large inputs exactly if a full progression of counterexamples
exists in that input parity. -/
theorem bounded_frequently_iff_bad_progression {ε : Nat} (he : ε < 2) :
    (∃ k, BoundedFrequently k ε) ↔ BadProgression ε := by
  constructor
  · rintro ⟨k,h⟩
    exact progression_of_shift_cover he ((frequently_covered_iff k ε he _).mp h)
  · rintro ⟨b,d,hb,hd,all⟩
    let P := (Finset.range (d+1)).filter (fun p => p.Prime ∧ Odd p)
    have bad : A154258.Criterion.CounterexampleProgression b d :=
      ⟨hb,hd,fun j => (all j).2⟩
    have unsupported := A154258.Criterion.unsupported_of_progression bad
    refine ⟨P.card,?_⟩
    intro N
    let n := b+d*N
    have dn : N ≤ d*N := by simpa using Nat.mul_le_mul_right N hd
    have par : n%2=ε := (all N).1
    refine ⟨n,by dsimp [n]; omega,par,P,le_refl _,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
    intro x hx small
    obtain ⟨s,t,hs,ht,od,hx,parx⟩ := hx
    have nmod : n ≡ b [MOD d] := by dsimp [n,Nat.ModEq]; simp [Nat.add_mod]
    have notunit : ¬ (n-x).Coprime d := by
      intro cop
      apply unsupported
      refine ⟨n-x,s,t,cop,hs,ht,od,?_⟩
      have eqn : (n-x)+Nat.fib s+(Nat.fib t)^2=n := by omega
      rw [eqn]
      exact nmod
    obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd notunit
    have ha := hg.trans (Nat.gcd_dvd_left (n-x) d)
    have hm := hg.trans (Nat.gcd_dvd_right (n-x) d)
    have primeOdd : Odd p := hp.odd_of_ne_two (by
      rintro rfl
      obtain ⟨j,hj⟩ := ha
      omega)
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have le := Nat.le_of_dvd hd hm
      omega),hp,primeOdd⟩,ha⟩

end A154258.Compact

#print axioms A154258.Compact.bounded_frequently_iff_bad_progression

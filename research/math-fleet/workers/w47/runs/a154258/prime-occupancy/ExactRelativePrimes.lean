module

public import EveryRelativePrimes
public import PrimeSupply
public import Mathlib.Data.Nat.Fib.Basic

public section
namespace A154258.Multiplicity

/-- For every exponent q≥1, many inputs below X admit logarithmically many
distinct odd primes p with (n−p)^q ≤ n, measured against the represented
input itself. Both indices in each witness grow with log X. -/
theorem exact_sun_relative_prime_deficit (q X : ℕ) (hq : 0<q) (large : 26000*q+1≤X.log2) :
    ∃ ns : List ℕ, ns.Nodup ∧ X≤320*X.log2*ns.length ∧
      ∀ n ∈ ns, 300<n ∧ n≤X ∧ X≤320*X.log2*(n+1) ∧
        ∃ pp : List ℕ, pp.Nodup ∧ X.log2<4000000*q*q*pp.length ∧
          ∀ p ∈ pp, p.Prime ∧ Odd p ∧ (n-p)^q≤n ∧ ∃ s t : ℕ,
            X.log2<202*q*s ∧ X.log2<202*q*t ∧ 1<s ∧ 1<t ∧ Odd (Nat.fib s) ∧
            p+Nat.fib s+Nat.fib t^2=n := by
  have laws : Core.FibonacciLaws Nat.fib := {
    zero := Nat.fib_zero
    one := Nat.fib_one
    recurrence := fun _ => Nat.fib_add_two
    mono := fun h => Nat.fib_mono h
    strict := fun ha hab => (Nat.fib_lt_fib ha).mpr hab
    pos := fun n => Nat.fib_pos.mpr (Nat.succ_pos _)
    lower := fun h => Nat.le_fib_self h
    double := Nat.fib_two_mul_add_one }
  obtain ⟨ns,hns,hsize,all⟩ := Core.every_prefix_relative_primes Nat.fib laws (fun p => p.Prime ∧ Odd p)
    (fun m hm => by
      obtain ⟨ps,hu,hn,hp,hc⟩ := odd_prime_supply m hm
      exact ⟨ps,hu,hn,fun p h => ⟨⟨(hp p h).1,(hp p h).2.1⟩,(hp p h).2.2⟩,hc⟩)
    q X hq large
  refine ⟨ns,hns,hsize,?_⟩
  intro n hn
  obtain ⟨hn0,hnX,hnlow,pp,hpp,hdeg,point⟩ := all n hn
  refine ⟨hn0,hnX,hnlow,pp,hpp,hdeg,?_⟩
  intro p hp
  obtain ⟨⟨hprime,hodd⟩,hpow,s,t,hs,ht,hs1,ht1,hpar,he⟩ := point p hp
  exact ⟨hprime,hodd,hpow,s,t,hs,ht,hs1,ht1,Nat.odd_iff.mpr hpar,he⟩

end A154258.Multiplicity

#print axioms A154258.Multiplicity.exact_sun_relative_prime_deficit

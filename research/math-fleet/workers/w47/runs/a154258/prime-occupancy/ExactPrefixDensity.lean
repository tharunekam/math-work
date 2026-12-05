module

public import EveryLargePrefix
public import PrimeSupply
public import Mathlib.Data.Nat.Fib.Basic

public section
namespace A154258.Multiplicity

/-- For every sufficiently large X, on the order of X/log(X) different
genuine Sun inputs at most X have on the order of log(X) different odd
prime summands. Both Fibonacci indices exceed a fixed multiple of log(X). -/
theorem exact_sun_every_large_prefix (X : ℕ) (large : 13000≤X.log2) :
    ∃ ns : List ℕ, ns.Nodup ∧ X≤(2^43*20)*X.log2*ns.length ∧
      ∀ n ∈ ns, 300<n ∧ n≤X ∧ ∃ pp : List ℕ, pp.Nodup ∧
        X.log2<258000*pp.length ∧ ∀ p ∈ pp, p.Prime ∧ Odd p ∧ ∃ s t : ℕ,
          X.log2<43*s ∧ X.log2<43*t ∧ 1<s ∧ 1<t ∧ Odd (Nat.fib s) ∧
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
  obtain ⟨ns,hns,hsize,all⟩ := Core.every_large_prefix Nat.fib laws (fun p => p.Prime ∧ Odd p)
    (fun m hm => by
      obtain ⟨ps,hu,hn,hp,hc⟩ := odd_prime_supply m hm
      exact ⟨ps,hu,hn,fun p h => ⟨⟨(hp p h).1,(hp p h).2.1⟩,(hp p h).2.2⟩,hc⟩)
    X large
  refine ⟨ns,hns,hsize,?_⟩
  intro n hn
  obtain ⟨hn0,hnX,pp,hpp,hdeg,point⟩ := all n hn
  refine ⟨hn0,hnX,pp,hpp,hdeg,?_⟩
  intro p hp
  obtain ⟨⟨hprime,hodd⟩,s,t,hs,ht,hs1,ht1,hpar,he⟩ := point p hp
  exact ⟨hprime,hodd,s,t,hs,ht,hs1,ht1,Nat.odd_iff.mpr hpar,he⟩

end A154258.Multiplicity

#print axioms A154258.Multiplicity.exact_sun_every_large_prefix

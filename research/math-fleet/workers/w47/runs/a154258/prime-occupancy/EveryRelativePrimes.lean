module

prelude
public import RelativeDeficit
import Init.RCases
import Init.Data.Int.Pow

@[expose] public section
namespace A154258.Multiplicity.Core

/-- For any fixed positive integer exponent, many inputs in every large
initial segment have logarithmically many distinct prime witnesses with
(n-p)^q ≤ n. -/
theorem every_prefix_relative_primes (f : Nat → Nat) (hf : FibonacciLaws f) (P : Nat → Prop)
    (supply : ∀ m : Nat, 2≤m → ∃ ps : List Nat, ps.Nodup ∧ 0<ps.length ∧
      (∀ p ∈ ps, P p ∧ p≤2^m) ∧ 2^m≤5*m*ps.length)
    (q X : Nat) (hq : 0<q) (large : 26000*q+1≤X.log2) :
    ∃ ns : List Nat, ns.Nodup ∧ X≤320*X.log2*ns.length ∧
      ∀ n ∈ ns, 300<n ∧ n≤X ∧ X≤320*X.log2*(n+1) ∧
        ∃ pp : List Nat, pp.Nodup ∧ X.log2<4000000*q*q*pp.length ∧
          ∀ p ∈ pp, P p ∧ (n-p)^q≤n ∧ ∃ s t : Nat,
            X.log2<202*q*s ∧ X.log2<202*q*t ∧ 1<s ∧ 1<t ∧ f s%2=1 ∧ p+f s+f t^2=n := by
  have hdouble : 0<2*q := Nat.mul_pos (by decide) hq
  have hlarge : 13000*(2*q)+1≤X.log2 := by
    rw [←Nat.mul_assoc]
    exact large
  obtain ⟨ns,hu,hsize,points⟩ := every_prefix_near_primes f hf P supply (2*q) X hdouble hlarge
  refine ⟨ns,hu,hsize,?_⟩
  intro n hn
  obtain ⟨hmin,hnX,hnsize,ps,hps,hcount,witness⟩ := points n hn
  have prod : 1000000*(2*q)*(2*q)=4000000*q*q := by
    calc
      _ = (1000000*2*2)*(q*q) := by
        simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ = _ := (Nat.mul_assoc 4000000 q q).symm
  rw [prod] at hcount
  refine ⟨hmin,hnX,hnsize,ps,hps,hcount,?_⟩
  intro p hp
  obtain ⟨hprime,hpow,s,t,hs,ht,hsi,hti,hpar,he⟩ := witness p hp
  have h64 : 64≤X.log2 := by omega
  rw [←Nat.mul_assoc 101 2 q] at hs ht
  exact ⟨hprime,relative_deficit h64 hnsize hpow,s,t,hs,ht,hsi,hti,hpar,he⟩

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.every_prefix_relative_primes

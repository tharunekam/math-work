module
public import MultiCore65535
public import MultiCore1000000
public import CoreMathlib

@[expose] public section
set_option exponentiation.threshold 1200000
namespace A154258.Bits.Multiplicity

def ActualWitness (p n : Nat) := p.Prime ∧ Odd p ∧ ∃ s t : Nat, 1<s ∧ 1<t ∧
  (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p+Nat.fib s+Nat.fib t^2=n

theorem actual {n p : Nat} (h : PrimeWitness p n) : ActualWitness p n := by
  obtain ⟨hp,fac,ho,s,t,hs,ht,par,eq⟩ := h
  refine ⟨(Core.prime_iff_unit_factors p).2 ⟨hp,fac⟩,Nat.odd_iff.mpr ho,
    s,t,hs,ht,?_,?_⟩
  · simpa only [Core.fibPair_eq,Nat.odd_iff] using par
  · simpa only [Core.fibPair_eq] using eq

theorem million_witnesses (i : Fin 6) (n : Nat) (lo : Bound1000000.lower i ≤ n)
    (hi : n ≤ 1000000) :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length=i.val+1 ∧ ∀ p∈ps, ActualWitness p n := by
  obtain ⟨ps,hd,hn,all⟩ := Bound1000000.at_least i n lo hi
  exact ⟨ps,hd,hn,fun p hp => actual (all p hp)⟩

theorem short_witnesses (i : Fin 6) (n : Nat) (lo : Bound65535.lower i ≤ n)
    (hi : n ≤ 65535) :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length=i.val+1 ∧ ∀ p∈ps, ActualWitness p n := by
  obtain ⟨ps,hd,hn,all⟩ := Bound65535.at_least i n lo hi
  exact ⟨ps,hd,hn,fun p hp => actual (all p hp)⟩

end A154258.Bits.Multiplicity
#print axioms A154258.Bits.Multiplicity.million_witnesses
#print axioms A154258.Bits.Multiplicity.short_witnesses

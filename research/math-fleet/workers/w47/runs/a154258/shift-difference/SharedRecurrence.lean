module

public import LeastGap98
public import ModularDifference98

public section
namespace A154258.ShiftDifference

/-- Every existing representation recurs with the same summand and the same square
index arbitrarily far to the right on every arithmetic progression through it. -/
theorem shared_summand_recurs {n p s t d : Nat} (B : Nat) (hd : 0<d)
    (eligible : Eligible s t) (base : p+shift s t=n) :
    ∃ k b, B<k ∧ s<b ∧ Eligible b t ∧ p+shift b t=n+k*d := by
  obtain ⟨T,hT,period⟩ := A154258.ModularDifference98.period (2*d) (by omega)
  let G := Nat.fib s+B*d+5
  let b := s+G*T
  have mult : G≤G*T := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left G (show 1≤T by omega)
  have big : Nat.fib s+B*d+5≤b := by dsimp [b,G] at *; omega
  have after : s<b := by dsimp [b,G] at *; omega
  have hf : b≤Nat.fib b := Nat.le_fib_self (by omega)
  have high : Nat.fib s+B*d<Nat.fib b := by omega
  have ret : Nat.ModEq (2*d) (Nat.fib b) (Nat.fib s) := period s G
  have parity : Nat.fib b%2=Nat.fib s%2 :=
    Nat.ModEq.of_dvd (show 2∣2*d from ⟨d,rfl⟩) ret
  have er : Nat.ModEq d (Nat.fib b) (Nat.fib s) :=
    Nat.ModEq.of_dvd (show d∣2*d from ⟨2,Nat.mul_comm 2 d⟩) ret
  obtain ⟨k,hk⟩ := er.symm.dvd'
  have hk' : Nat.fib b-Nat.fib s=k*d := hk.trans (Nat.mul_comm d k)
  have gap : B*d<k*d := by omega
  have next : B<k := by
    by_contra! small
    have q := Nat.mul_le_mul_right d small
    omega
  obtain ⟨hs,ht,hodd⟩ := eligible
  have eb : Eligible b t := by
    refine ⟨by omega,ht,?_⟩
    rcases hodd with h|h
    · exact Or.inl (Nat.odd_iff.mpr (parity.trans (Nat.odd_iff.mp h)))
    · exact Or.inr h
  refine ⟨k,b,next,after,eb,?_⟩
  dsimp [shift] at base ⊢
  omega

/-- In particular no fixed positive step yields universal odd-prime
disjointness on an infinite progression. The one base input 5 and prime 3
suffice to witness arbitrarily distant collisions for every fixed step. -/
theorem shared_odd_prime_on_every_ray (d B : Nat) (hd : 0<d) :
    ∃ k, B<k ∧ SharesOddPrime (k*d) := by
  have eligible : Eligible 2 2 := ⟨by decide,by decide,Or.inl ⟨0,rfl⟩⟩
  obtain ⟨k,b,hk,_,eb,eq⟩ :=
    shared_summand_recurs (n:=5) (p:=3) B hd eligible (by decide)
  exact ⟨k,hk,5,3,2,2,b,2,by decide,⟨1,rfl⟩,eligible,eb,by decide,eq⟩

#print axioms shared_summand_recurs
#print axioms shared_odd_prime_on_every_ray

end A154258.ShiftDifference

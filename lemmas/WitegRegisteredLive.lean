import WitegRegisteredStart
import WitegRegisteredBalance
import WitegGenuineDispatch

/-! Construct the initial abundance-search state from the registered unitary-perfect hypotheses. -/

namespace WitegRegisteredLive
open WitegForest WitegGenuineDispatch

/-- The original H3 hypotheses supply all semantic fields at the concrete
root, including the multiplier from the actual exponents and the minimum
size of every member of the combined tag and pending pool. -/
theorem initial {n w z : ℕ} (c : Config) (base : c.w=w) (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=w ∨ q=z)
    (wlo : 2100 ≤ w) (whi : w ≤ 24989) (zlo : 54525953 ≤ z)
    (forced : ∀ q ∈ ([3,5,7,19,31,223,607] : List ℕ), q ∣ n)
    (small : ∀ q, q.Prime → q ∣ n → q < 2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (binary : 128 ≤ padicValNat 2 n) :
    let u := 2^n.factorization 2
    let v := w^n.factorization w
    let t := z^n.factorization z
    Live c z ((u+1)*(v+1)*(t+1)) (u*v*t) (fun p => OrdinaryProduct.strip w z (p+1))
      ⟨2048,[31,223,607],Fraction.one⟩ (WitegRegisteredStart.pending n w z) := by
  obtain ⟨sorted,distinct,prime,ledger,actual⟩ :=
    WitegRegisteredStart.initial_state unit rep wlo whi zlo forced small binary
  obtain ⟨_,hw2,_⟩ := (rep w).mpr (Or.inl rfl)
  obtain ⟨_,hz2,_⟩ := (rep z).mpr (Or.inr rfl)
  have hzw : z ≠ w := by omega
  refine ⟨by decide,by decide,WitegRegisteredBalance.from_registered unit rep wlo whi zlo forced binary,
    distinct,sorted.pairwise,?_,?_,ledger,?_⟩
  · intro q hq
    exact ⟨(prime q hq).1.pos,fun t => (Nat.dvd_prime (prime q hq).1).mp⟩
  · exact fun q hq => (prime q hq).1.two_le
  · intro p hp
    obtain ⟨lo,even,_,_,allowed⟩ := actual p hp
    obtain ⟨hk,odd,form⟩ := WitegStripSupport.split_successor hw2 hz2 hzw even
    rw [base]
    exact ⟨(by decide : 2048 ≤ 2100).trans lo,allowed,(p+1).factorization 2,
      (p+1).factorization w,(p+1).factorization z,hk,odd,form⟩

#print axioms initial
end WitegRegisteredLive

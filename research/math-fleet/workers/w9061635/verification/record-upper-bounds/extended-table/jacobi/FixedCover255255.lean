import MultiplierCover
import SixPrimeMultiplierTable

namespace WilsonJacobi
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- Six fixed primes are supplied by 149 multipliers. The character
denominator factors as 19*41*61, disjoint from the six fixed primes. -/
theorem witness_255255 {D : ℕ} (T : Finset ℕ) (large : 2≤D)
    (val : D=∏p∈T,p) (tprime : ∀p∈T,p.Prime)
    (dis : Disjoint T ({3,5,7,11,13,17} : Finset ℕ)) (oddT : 2∉T)
    (div : 47519∣D) :
    ∃r : ℕ,1≤r ∧ r≤44713*D-1 ∧ ∃S : Finset ℕ,
      S.card=T.card+6+2 ∧ (∀p∈S,p.Prime) ∧ (∏p∈S,p)∣r*(r+1) := by
  let B : Finset ℕ := {3,5,7,11,13,17}
  have card : B.card=6 := by decide +kernel
  have one : ∀p∈insert 2 B,jacobiSym (p:ℤ) 47519=1 := by
    intro p hp
    simp only [B,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨r,pos,upper,S,size,prime,factors⟩ :=
    witness_of_multiplier_cover (Q:=47519) (C:=44713) (M:=255255)
      T B WilsonSixPrimeTable.multipliers large val tprime
      (by decide +kernel) dis oddT (by decide +kernel)
      (by decide) (by decide +kernel) div (by norm_num) one
      WilsonSixPrimeTable.bounds WilsonSixPrimeTable.cover
  exact ⟨r,pos,upper,S,by simpa only [card] using size,prime,factors⟩

#print axioms witness_255255
end WilsonJacobi

module
prelude
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Lemmas
public import Init.Omega
public import Init.Tactics
public import Init.RCases
public import Init.ByCases

@[expose] public section
namespace Uniform53Certified

/-- A certified starting cofactor and step supply arbitrarily large cofactors and prime
seeds, with the same congruences and coprimality simultaneously. -/
theorem progression {P : Nat → Prop}
    (primes : ∀ (n : Nat) {q a : Nat}, q ≠ 0 → a.Coprime q →
      ∃ p : Nat, n < p ∧ P p ∧ p%q=a%q) (L S a M B : Nat) (hl : 1 < L) (hS : 0 < S)
    (small : L*a+1 < L*S) (unit : (L*a+1).Coprime (L*S))
    (cop : a.Coprime M) (mstep : M ∣ S)
    (odd : a%2=1) (two : 2 ∣ S)
    (r53 : (L*a+1)%53=2) (m53 : 53 ∣ L*S)
    (r9 : (L*a+1)%9=8) (m9 : 9 ∣ L*S) :
    ∃ d q : Nat, B < d ∧ d%2=1 ∧ d.Coprime M ∧ P q ∧
      q=L*d+1 ∧ q%53=2 ∧ 9 ∣ q+1 := by
  have pos : 0 < L*S := Nat.mul_pos (by omega) hS
  obtain ⟨q, big, hq, eq⟩ := primes (L*B+1) (by omega : L*S ≠ 0) unit
  have residue : q%(L*S) = L*a+1 := eq.trans (Nat.mod_eq_of_lt small)
  let t := q/(L*S)
  let d := a+S*t
  have exactForm : q = L*d+1 := by
    have h := Nat.div_add_mod q (L*S)
    rw [residue] at h
    change q = L*(a+S*t)+1
    rw [Nat.mul_add, ← Nat.mul_assoc]
    dsimp [t]
    omega
  have isbig : B<d := by
    by_cases h : d ≤ B
    · have hbad := Nat.mul_le_mul_left L h
      omega
    · omega
  obtain ⟨u, hu⟩ := mstep
  have dcop : d.Coprime M := by
    change (a+S*t).gcd M = 1
    rw [hu, Nat.mul_assoc, Nat.gcd_add_mul_left_left]
    exact cop
  have dq : d%2=1 := by
    obtain ⟨v, hv⟩ := two
    change (a+S*t)%2=1
    rw [hv, Nat.mul_assoc, Nat.add_mul_mod_self_left, odd]
  have qr {z : Nat} (hd : z ∣ L*S) : q%z = (L*a+1)%z := by
    calc q%z = (q%(L*S))%z := (Nat.mod_mod_of_dvd q hd).symm
         _ = (L*a+1)%z := congrArg (fun x : Nat => x%z) residue
  have qnine := (qr m9).trans r9
  refine ⟨d,q,isbig,dq,dcop,hq,exactForm,(qr m53).trans r53, ?_⟩
  exact Nat.dvd_of_mod_eq_zero (by omega)
end Uniform53Certified

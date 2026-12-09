module
prelude
public import ElementaryBinaryParameters

@[expose] public section
namespace ElementaryBinaryParameters

theorem arbitrarily_large {P : Nat → Prop}
    (primes : ∀ (n : Nat) {q a : Nat}, q ≠ 0 → a.Coprime q →
      ∃ p : Nat, n < p ∧ P p ∧ p%q=a%q) (M B : Nat) (posM : 0 < M) :
    ∃ d q : Nat, B < d ∧ d%2=1 ∧ d.Coprime M ∧ P q ∧
      q=4*d+1 ∧ q≠53 ∧ 9∣q+1 := by
  let L := 4
  obtain ⟨a,S,hS,small,odd,cop,unit,mstep,two,m9,r9⟩ := parameters M posM
  have hl : 1 < L := by decide
  have pos : 0 < L*S := Nat.mul_pos (by omega) hS
  obtain ⟨q, big, hq, eq⟩ := primes (4*(B+54)+1) (by omega : L*S ≠ 0) unit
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
    · change q = 4*d+1 at exactForm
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
  refine ⟨d,q,isbig,dq,dcop,hq,exactForm,by omega, ?_⟩
  exact Nat.dvd_of_mod_eq_zero (by omega)
end ElementaryBinaryParameters

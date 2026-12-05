module

prelude
public import BitFactors
import Init.RCases

@[expose] public section
namespace A154258.Bits.Core

/-- The adjacent Fibonacci sequence, starting with (0,1). -/
def fibPair : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => let p := fibPair n; (p.2,p.1+p.2)

def rowTest (row : Nat × Nat × Nat) : Bool :=
  let s := row.2.1
  let t := row.2.2
  decide (1<s ∧ 1<t ∧ ((fibPair s).1 % 2=1 ∨ (fibPair t).1 % 2=1) ∧
    (fibPair s).1 + (fibPair t).1^2 = row.1)

/-- Prime means at least two with a unit factor in every natural factorization.
Oddness and the Fibonacci sequence are expressed using core natural arithmetic. -/
def Represents (n : Nat) : Prop :=
  ∃ p s t : Nat, 2 ≤ p ∧ (∀ a b : Nat, a*b=p → a=1 ∨ b=1) ∧ p%2=1 ∧
    1<s ∧ 1<t ∧ ((fibPair s).1 % 2=1 ∨ (fibPair t).1 % 2=1) ∧
    p+(fibPair s).1+(fibPair t).1^2=n

theorem represents_of_certificate {P B qs n : Nat} {rows : List (Nat × Nat × Nat)}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (hcut : B < qs^2) (checked : (List.range qs).all (factorTest P B) = true)
    (hrows : rows.all rowTest = true)
    (cover : ((shiftedUnion P (rows.map Prod.fst) ||| (2^5-1)) &&& (2^(B+1)-1)) =
      2^(B+1)-1) (hn : 5 ≤ n) (hB : n ≤ B) : Represents n := by
  obtain ⟨u,hu,hun,hp⟩ := witness_of_shiftedUnion (interval_bits cover hn hB)
  obtain ⟨⟨v,s,t⟩,hm,he⟩ := List.mem_map.mp hu
  change v = u at he
  subst v
  have hr := List.all_eq_true.mp hrows (u,s,t) hm
  change decide (1<s ∧ 1<t ∧ ((fibPair s).1%2=1 ∨ (fibPair t).1%2=1) ∧
    (fibPair s).1+(fibPair t).1^2=u) = true at hr
  obtain ⟨hs,ht,ho,hval⟩ := of_decide_eq_true hr
  let p := n-u
  have hpB : p ≤ B := by dsimp [p]; omega
  change P.testBit p = true at hp
  have hp2 : 2 ≤ p := by
    cases Nat.lt_or_ge p 2 with
    | inr h => exact h
    | inl h =>
      rcases (show p=0 ∨ p=1 by omega) with hz|hz
      · simp [hz,h0] at hp
      · simp [hz,h1] at hp
  have hfac := unit_factor_of_mark hp2 hcut checked hpB hp
  have hodd : p%2=1 := by
    cases (show p%2=0 ∨ p%2=1 by omega) with
    | inr h => exact h
    | inl h =>
      have hm := Nat.mod_add_div p 2
      have he : 2*(p/2)=p := by omega
      have hor := hfac 2 (p/2) he
      have hv : p=2 := by omega
      simp [hv,h2] at hp
  exact ⟨p,s,t,hp2,hfac,hodd,hs,ht,ho,by dsimp [p]; omega⟩

end A154258.Bits.Core

#print axioms A154258.Bits.Core.represents_of_certificate

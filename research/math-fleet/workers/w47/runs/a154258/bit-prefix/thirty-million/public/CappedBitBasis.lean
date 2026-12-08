module
prelude
public import TranslatedCore
import Init.RCases

public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits A154258.Bits.Core

/-- A prime bitset and a capped Fibonacci row menu preserve the bound in the extracted witness. -/
theorem bounded_of_bit_certificate {cap P B qs n : Nat} {rows : List (Nat × Nat × Nat)}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (hcut : B < qs^2) (checked : (List.range qs).all (factorTest P B) = true)
    (hrows : rows.all rowTest = true)
    (limits : rows.all (fun r => decide (r.1 ≤ cap)) = true)
    (cover : ((shiftedUnion P (rows.map Prod.fst) ||| (2^5-1)) &&& (2^(B+1)-1)) =
      2^(B+1)-1) (hn : 5 ≤ n) (hB : n ≤ B) : CoreBounded cap n := by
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
  have huCap : u ≤ cap := of_decide_eq_true (List.all_eq_true.mp limits (u,s,t) hm)
  exact ⟨p,s,t,hp2,hfac,hodd,hs,ht,ho,by omega,by dsimp [p]; omega⟩

#print axioms bounded_of_bit_certificate
end A154258.SegmentedPrimeCover

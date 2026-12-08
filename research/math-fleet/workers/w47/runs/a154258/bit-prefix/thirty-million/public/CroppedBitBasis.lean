module
prelude
public import TranslatedCore
import Init.RCases

public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits A154258.Bits.Core

/-- A slice of a verified prime bitset supplies original bounded witnesses on that input interval. -/
theorem bounded_of_cropped_basis {cap P B qs n origin flags lo hi : Nat} {rows : List (Nat × Nat × Nat)}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (hcut : B < qs^2) (checked : (List.range qs).all (factorTest P B) = true)
    (hrows : rows.all rowTest = true)
    (limits : rows.all (fun r => decide (r.1 ≤ cap)) = true)
    (crop : flags = (P >>> origin) &&& (2^(hi+1)-1))
    (cover : coverTest flags lo hi rows = true)
    (hn : origin + lo ≤ n) (htop : n ≤ origin + hi) (hB : n ≤ B) : CoreBounded cap n := by
  have low : lo ≤ n-origin := by omega
  have high : n-origin ≤ hi := by omega
  obtain ⟨u,hu,hun,marked⟩ := witness_of_shiftedUnion (interval_bits (of_decide_eq_true cover) low high)
  obtain ⟨⟨v,s,t⟩,hm,he⟩ := List.mem_map.mp hu
  change v = u at he
  subst v
  have hr := List.all_eq_true.mp hrows (u,s,t) hm
  change decide (1<s ∧ 1<t ∧ ((fibPair s).1%2=1 ∨ (fibPair t).1%2=1) ∧
    (fibPair s).1+(fibPair t).1^2=u) = true at hr
  obtain ⟨hs,ht,ho,hval⟩ := of_decide_eq_true hr
  let p := n-u
  have hpB : p ≤ B := by dsimp [p]; omega
  change flags.testBit (n-origin-u) = true at marked
  rw [crop, Nat.testBit_and, Nat.testBit_shiftRight] at marked
  rw [Bool.and_eq_true] at marked
  have hp : P.testBit p = true := by
    simpa only [show origin+(n-origin-u) = p by dsimp [p]; omega] using marked.1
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

#print axioms bounded_of_cropped_basis
end A154258.SegmentedPrimeCover

import DyadicPrimeCount
import Mathlib.Data.Set.Card
import Mathlib.Tactic

namespace DenseSidon.PrimeCount

/-- Count retained prime labels in any injective encoding. -/
theorem retained {word : ℕ → ℕ} {survives : ℕ → Prop} (erased : List ℕ) (B L N : ℕ)
    (admissible : ∀ p : ℕ, p.Prime → 2^B ≤ p → p ≤ 2^(L-1) → p ∉ erased →
      survives p ∧ 0 < word p ∧ word p ≤ N)
    (injective : ∀ {p r : ℕ}, survives p → survives r → word p=word r → p=r) :
    Nat.primeCounting (2^(L-1)) ≤ (Set.Icc 1 N ∩ (word '' {p | survives p})).ncard + erased.length + 2^B := by
  classical
  let n := 2^(L-1)
  let U := Nat.primesLE n \ Finset.range (2^B)
  let D := erased.toFinset
  let S := U \ D
  have info {p : ℕ} (hp : p∈S) : survives p ∧ 0<word p ∧ word p≤N := by
    obtain ⟨hu,hd⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr,hcut⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hpr
    exact admissible p prime (Nat.le_of_not_gt (fun x => hcut (Finset.mem_range.mpr x))) le
      (fun h => hd (List.mem_toFinset.mpr h))
  have captured : S.card ≤ (Set.Icc 1 N ∩ (word '' {p | survives p})).ncard := by
    rw [←Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn word
    · intro p hp
      obtain ⟨safe,wpos,wbound⟩ := info hp
      exact ⟨⟨wpos,wbound⟩,p,safe,rfl⟩
    · intro p hp r hr eq
      exact injective (info hp).1 (info hr).1 eq
    · exact (Set.finite_Icc _ _).subset Set.inter_subset_left
  have pcount := (Finset.card_le_card_sdiff_add_card (s:=Nat.primesLE n) (t:=Finset.range (2^B)))
  rw [Nat.primesLE_card_eq_primeCounting,Finset.card_range] at pcount
  change Nat.primeCounting n ≤ U.card+2^B at pcount
  have deletion : U.card≤S.card+D.card := Finset.card_le_card_sdiff_add_card
  have dcount : D.card≤erased.length := List.toFinset_card_le
  exact le_trans pcount (Nat.add_le_add_right (le_trans deletion (Nat.add_le_add captured dcount)) _)

/-- The prime numerator survives whenever the erased labels and the initial
threshold each use at most one sixteenth of the unsieved exponential supply. -/
theorem after_deletion {B L D M w : ℕ} (size : B+2*w+5≤L) (height : L≤2^(2*w))
    (budget : 16*(L*D)≤2^L) (count : Nat.primeCounting (2^(L-1))≤M+D+2^B) :
    2^(L-2) ≤ L*M := by
  have factor : (2:ℕ)^L = 16*2^(L-4) := calc
    _ = 2^(4+(L-4)) := by congr 1; omega
    _ = _ := Nat.pow_add _ _ _
  rw [factor] at budget
  have erasedSmall : L*D ≤ 2^(L-4) := by omega
  have initial : 2^B+1 ≤ 2^(B+1) := by
    have positive : 0<(2:ℕ)^B := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega
  have fixed := Nat.mul_le_mul height initial
  rw [←Nat.pow_add] at fixed
  have initialSmall := fixed.trans (Nat.pow_le_pow_right (by decide : 0<2) (show 2*w+(B+1)≤L-4 by omega))
  have combine : L*(D+2^B+1) ≤ 2^(L-2) := by
    have reshape : L*(D+2^B+1)=L*D+L*(2^B+1) := by ring
    rw [reshape]
    have doubled : (2:ℕ)^(L-2)=2^(L-4)*4 := calc
      _ = 2^((L-4)+2) := by congr 1; omega
      _ = _ := Nat.pow_add _ _ _
    rw [doubled]
    omega
  have estimate := dyadic (L-1)
  rw [show L-1+1=L by omega] at estimate
  have cap := Nat.mul_le_mul (show L-1≤L by omega) count
  have enough := estimate.trans (Nat.add_le_add_right cap L)
  rw [show L*(M+D+2^B)+L=L*M+L*(D+2^B+1) by ring] at enough
  have double : (2:ℕ)^(L-1)=2^(L-2)*2 := calc
    _ = 2^((L-2)+1) := by congr 1; omega
    _ = _ := Nat.pow_succ _ _
  rw [double] at enough
  omega

end DenseSidon.PrimeCount

#print axioms DenseSidon.PrimeCount.retained
#print axioms DenseSidon.PrimeCount.after_deletion

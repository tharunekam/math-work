import ActualModulusDensity

namespace DenseSidon.MixedRadix

open ActualVolume (coords height primeLabel labels erased erased_mem height_le height_large erased_room labels_le_square supply_height)
open LogCritical (width width_small width_cap)

/-- Any injective encoding of the same surviving prime labels, with its
strict word-size cutoff. The cardinality estimate uses only these data. -/
structure SurvivorEncoding where
  word : ℕ → ℕ
  capacity : ℕ → ℕ
  positive : ∀ {p}, primeLabel p → 0<word p
  bounded : ∀ {p k}, primeLabel p → height p≤k → word p<capacity k
  injective : ∀ {p r}, primeLabel p → primeLabel r → word p=word r → p=r

namespace SurvivorEncoding

def values (E : SurvivorEncoding) : Set ℕ := E.word '' {p | coords.survives primeLabel p}

set_option exponentiation.threshold 71000 in
private theorem labelled_count (E : SurvivorEncoding) (k N : ℕ) (hk : 100000≤k) (low : E.capacity k≤N) :
    let L := labels k
    Nat.primeCounting (2^(L-1)) ≤ (Set.Icc 1 N ∩ E.values).ncard + (erased k).length + 2^70000 := by
  classical
  let L := labels k
  let n := 2^(L-1)
  let U := Nat.primesLE n \ Finset.range (2^70000)
  let D := (erased k).toFinset
  let S := U \ D
  have info {p : ℕ} (hp : p∈S) : coords.survives primeLabel p ∧ height p≤k := by
    obtain ⟨hu,hd⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr,hcut⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hpr
    have big : 2^70000 ≤ p := Nat.le_of_not_gt (fun x => hcut (Finset.mem_range.mpr x))
    have eligible : primeLabel p := ⟨prime,big⟩
    have power : n ≤ 2^(labels k) := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le _ _)
    have level : height p ≤ k := height_le (le.trans power)
    have good : ¬coords.discard primeLabel p := by
      intro bad
      exact hd (List.mem_toFinset.mpr (erased_mem eligible level bad))
    exact ⟨⟨eligible,good⟩,level⟩
  have captured : S.card ≤ (Set.Icc 1 N ∩ E.values).ncard := by
    rw [←Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn E.word
    · intro p hp
      obtain ⟨safe,level⟩ := info hp
      have wpos := E.positive safe.1
      have wbound := E.bounded safe.1 level
      exact ⟨⟨wpos,le_trans (Nat.le_of_lt wbound) low⟩,p,safe,rfl⟩
    · intro p hp r hr eq
      exact E.injective (info hp).1.1 (info hr).1.1 eq
    · exact (Set.finite_Icc _ _).subset Set.inter_subset_left
  have pcount := (Finset.card_le_card_sdiff_add_card (s:=Nat.primesLE n) (t:=Finset.range (2^70000)))
  rw [Nat.primesLE_card_eq_primeCounting,Finset.card_range] at pcount
  change Nat.primeCounting n ≤ U.card+2^70000 at pcount
  have deletion : U.card≤S.card+D.card := Finset.card_le_card_sdiff_add_card
  have dcount : D.card≤(erased k).length := List.toFinset_card_le
  exact le_trans pcount (Nat.add_le_add_right (le_trans deletion (Nat.add_le_add captured dcount)) _)

set_option exponentiation.threshold 71000 in
/-- After the exceptional prime labels are discarded, the counting function
keeps the prime supply up to its original logarithmic denominator. -/
theorem logarithmic_stage_count (E : SurvivorEncoding) {k N : ℕ} (hk : 100000 ≤ k)
    (low : E.capacity k ≤ N) :
    let L := labels k
    2^(L-2) ≤ L * (Set.Icc 1 N ∩ E.values).ncard := by
  let L := labels k
  let D := (erased k).length
  let M := (Set.Icc 1 N ∩ E.values).ncard
  let t := L-4*width k-2
  have sq := supply_height hk
  have ws := width_small k
  have wpos : 1 ≤ width k := by unfold width; omega
  have large : 70000 ≤ t := by dsimp [t,L]; omega
  have two : 2≤L := by dsimp [L]; omega
  have estimate := DenseSidon.PrimeCount.dyadic (L-1)
  rw [show L-1+1=L by omega] at estimate
  have total := labelled_count E k N hk low
  change Nat.primeCounting (2^(L-1)) ≤ M+D+2^70000 at total
  have small : D ≤ 2^t := (erased_room (k:=k) (by omega)).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [t,L]; omega))
  have cutoff : 2^70000 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide) large
  have powpos : 0<(2:ℕ)^t := Nat.pow_pos (by decide)
  have kb : k ≤ (2:ℕ)^(width k) := (Nat.le_succ k).trans (width_cap k)
  have kk := Nat.mul_le_mul kb kb
  rw [←Nat.pow_add] at kk
  have lb : L ≤ (2:ℕ)^(width k+width k) := (labels_le_square k).trans kk
  have base := Nat.mul_le_mul lb (show D+2^70000+1 ≤ 4*2^t by omega)
  have id : (2:ℕ)^(width k+width k)*(4*2^t) = 2^(width k+width k+2+t) := by
    rw [Nat.pow_add 2 (width k+width k+2) t, Nat.pow_add 2 (width k+width k) 2, Nat.mul_assoc]
  have spill : L*(D+2^70000+1) ≤ 2^(L-2) := by
    rw [id] at base
    exact base.trans (Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega))
  have cap := Nat.mul_le_mul (show L-1 ≤ L by omega) total
  have algebra : L*(M+D+2^70000)+L = L*M+L*(D+2^70000+1) := by simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
  have enough := estimate.trans (Nat.add_le_add_right cap L)
  rw [algebra] at enough
  have double : (2:ℕ)^(L-1) = 2^(L-2)*2 := by
    rw [show L-1 = (L-2)+1 by omega, Nat.pow_succ]
  rw [double] at enough
  change 2^(L-2) ≤ L*M
  omega



theorem infinite (E : SurvivorEncoding) : E.values.Infinite := by
  intro finite
  let k := max 100000 (E.values.ncard+2)
  have huge : 100000≤k := le_max_left _ _
  have count : E.values.ncard+2≤k := le_max_right _ _
  have lower := logarithmic_stage_count E (N:=E.capacity k) huge le_rfl
  have cap := Set.ncard_le_ncard (s:=Set.Icc 1 (E.capacity k) ∩ E.values)
    Set.inter_subset_right finite
  let L := labels k
  have contrary : 2^(L-2) ≤ L*E.values.ncard :=
    lower.trans (Nat.mul_le_mul_left _ cap)
  have large : 10*k+70010 ≤ L := supply_height huge
  have a : L ≤ 2^(2*width k) := by
    have step := Nat.mul_le_mul ((Nat.le_succ k).trans (width_cap k)) ((Nat.le_succ k).trans (width_cap k))
    rw [←Nat.pow_add] at step
    exact (labels_le_square k).trans (by simpa only [two_mul] using step)
  have b : E.values.ncard ≤ 2^(width k) := (show E.values.ncard ≤ k+1 by omega).trans (width_cap k)
  have bound := contrary.trans (Nat.mul_le_mul a b)
  rw [←Nat.pow_add] at bound
  have w := width_small k
  have exp : 2*width k+width k < L-2 := by omega
  exact (Nat.not_lt_of_ge bound) (Nat.pow_lt_pow_right (by decide : 1<2) exp)



end SurvivorEncoding
end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.SurvivorEncoding.logarithmic_stage_count

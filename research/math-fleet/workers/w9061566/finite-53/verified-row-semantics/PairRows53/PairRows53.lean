import OffsetValues53

open Finset AdditiveCombinatorics

namespace Erdos28.Sparse53

set_option maxRecDepth 10000

def choice (axis : Axis) (n mask : ℕ) (p : PairMask.Pair) : Bool :=
  mask.testBit (siteIndex axis n p)

def rowTerm (T : Finset ℕ) (side : Side) (pick : PairMask.Pair → Bool) (p : PairMask.Pair) : ℤ :=
  match side with
  | .lower => PairMask.lowerTerm T pick p
  | .upper => -PairMask.upperTerm T pick p

private theorem atom_pair (T : Finset ℕ) (axis : Axis) (n mask : ℕ)
    (side : Side) (p : PairMask.Pair) (hp : p ∈ sites axis n) :
    Form.value (actual T) (pairAtom side mask (fromPair axis n p)) -
      pairCharge side mask (fromPair axis n p) =
      siteMult axis p * rowTerm T side (choice axis n mask) p := by
  obtain ⟨ha,hb⟩ := endpoints axis n p hp
  have ra := read_member T p.1 ha
  have rb := read_member T p.2 hb
  cases side <;> by_cases hd : p.1=p.2 <;> by_cases pick : mask.testBit (siteIndex axis n p)=true <;>
    simp [pairAtom,pairCharge,fromPair,rowTerm,choice,PairMask.lowerTerm,
      PairMask.upperTerm,Form.value,hd,pick,ra,rb] <;> ring

private theorem masked_bound (T : Finset ℕ) (ht : Hyp T) (axis : Axis) (n mask : ℕ) :
    (∑ p ∈ sites axis n, siteMult axis p * PairMask.lowerTerm T (choice axis n mask) p)
        ≤ count T axis n ∧
    count T axis n ≤
      (∑ p ∈ sites axis n, siteMult axis p * PairMask.upperTerm T (choice axis n mask) p) := by
  cases axis with
  | sum => exact PairMask.sumRep_rows T 328 n ht.contained _ _
  | diff => simpa only [sites,siteMult,count,one_mul] using
      PairMask.differenceRep_rows T 328 n ht.contained (choice .diff n mask) (choice .diff n mask)

theorem pair_row (t : Tables) (T : Finset ℕ) (ht : Hyp T) (axis : Axis) (n mask : ℕ)
    (hn : boundedIndex axis n) (side : Side) : UpperRow t (.pair axis n side mask) T := by
  let ps := offsets axis n
  have acc : Form.value (actual T) (ps.flatMap (pairAtom side mask)) -
      (ps.map (pairCharge side mask)).sum =
      ∑ p ∈ sites axis n, siteMult axis p * rowTerm T side (choice axis n mask) p := by
    rw [flat_difference]
    change ((offsets axis n).map _).sum = _
    rw [offsets_sum axis n hn]
    exact Finset.sum_congr rfl fun p hp => atom_pair T axis n mask side p hp
  have hb := masked_bound T ht axis n mask
  cases side with
  | lower =>
      change Form.value (actual T)
        (ps.flatMap (pairAtom .lower mask) ++ fiberForm axis n (-1)) ≤
          (ps.map (pairCharge .lower mask)).sum
      rw [Form.value_append,fiber_value T ht axis n hn]
      simp only [rowTerm] at acc
      linarith only [acc,hb.1]
  | upper =>
      change Form.value (actual T)
        (ps.flatMap (pairAtom .upper mask) ++ fiberForm axis n 1) ≤
          (ps.map (pairCharge .upper mask)).sum
      rw [Form.value_append,fiber_value T ht axis n hn]
      simp only [rowTerm,mul_neg,Finset.sum_neg_distrib] at acc
      linarith only [acc,hb.2]

def known : Finset ℕ := {0,1}

private theorem in_known (a : ℕ) : a ∈ known ↔ a<2 := by
  simp only [known,Finset.mem_insert,Finset.mem_singleton]
  omega

private theorem atom_fixed (T : Finset ℕ) (axis : Axis) (n : ℕ) (p : PairMask.Pair)
    (hp : p ∈ sites axis n) :
    Form.value (actual T) (fixedAtom (fromPair axis n p)) -
      fixedCharge (fromPair axis n p) = siteMult axis p * PairMask.fixedTerm T known p := by
  obtain ⟨ha,hb⟩ := endpoints axis n p hp
  by_cases a : p.1<2 <;> by_cases b : p.2<2 <;>
    simp [fromPair,fixedAtom,fixedCharge,PairMask.fixedTerm,in_known,a,b,Form.value,
      read_member T p.1 ha,read_member T p.2 hb]

theorem fixed_row (t : Tables) (T : Finset ℕ) (ht : Hyp T) (axis : Axis) (n : ℕ)
    (hn : boundedIndex axis n) : UpperRow t (.fixed axis n) T := by
  let ps := offsets axis n
  have sub : known ⊆ T := by
    intro a ha
    have h := (in_known a).mp ha
    have cases : a=0 ∨ a=1 := by omega
    rcases cases with rfl|rfl
    · exact ht.zero_mem
    · exact ht.one_mem
  have acc : Form.value (actual T) (ps.flatMap fixedAtom) - (ps.map fixedCharge).sum =
      ∑ p ∈ sites axis n, siteMult axis p * PairMask.fixedTerm T known p := by
    rw [flat_difference]
    change ((offsets axis n).map _).sum = _
    rw [offsets_sum axis n hn]
    exact Finset.sum_congr rfl fun p hp => atom_fixed T axis n p hp
  have hb : (∑ p ∈ sites axis n, siteMult axis p * PairMask.fixedTerm T known p) ≤
      count T axis n := by
    cases axis with
    | sum => exact PairMask.fixed_sum_row T known 328 n sub ht.contained
    | diff => simpa only [sites,siteMult,count,one_mul] using
        PairMask.fixed_difference_row T known 328 n sub ht.contained
  change Form.value (actual T) (ps.flatMap fixedAtom ++ fiberForm axis n (-1)) ≤
    (ps.map fixedCharge).sum
  rw [Form.value_append,fiber_value T ht axis n hn]
  linarith only [acc,hb]

end Erdos28.Sparse53

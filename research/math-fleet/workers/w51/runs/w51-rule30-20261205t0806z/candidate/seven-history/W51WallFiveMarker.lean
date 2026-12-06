import W51WallDelayedMarker
import W51WallFiveLanguage
import W51WallFullFibre

/-! An arbitrary suffix of k−1 observations is allowed after a fixed
marker at inverse depth k=5(n+1). Only 14n+15 specified bits are
needed in the terminal row. The physical agreement starts after
the complete 19(n+1)-cell block. -/
namespace W51.WallFiveMarker

open W51.WallCascade W51.WallFiveReset W51.WallDelayedMarker
open W51.WallFiveLanguage W51.WallFiveMinimum

def depth : Nat → Nat
  | 0 => 5
  | n+1 => 5+depth n

theorem depth_eq (n : Nat) : depth n=5*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [depth,ih,Nat.mul_succ 5 (n+1)]; omega

private theorem base_resets (ys : List Bool) (len : ys.length=4) : Resets (start++ys) := by
  cases ys with
  | nil => contradiction
  | cons a as =>
    cases as with
    | nil => contradiction
    | cons b bs =>
      cases bs with
      | nil => contradiction
      | cons c cs =>
        cases cs with
        | nil => contradiction
        | cons d ds =>
          cases ds with
          | nil => exact every_ending a b c d
          | cons z zs => simp at len

structure Construction (n : Nat) where
  marker : Marker (depth n)
  begins : ∃ x, marker.prefix=prefix++x
  count : marker.prefix.length=14*n+15
  free : marker.free=5*n+4

def construction : (n : Nat) → Construction n
  | 0 => {
      marker := ⟨start,4,fun ys len => base_resets ys len⟩
      begins := ⟨start.drop 5,rfl⟩
      count := rfl
      free := rfl }
  | n+1 => by
    let prev := construction n
    let m := prev.marker
    let target := m.prefix++List.replicate m.free false
    have long : 5≤m.prefix.length := by
      have h := prev.count
      change m.prefix.length=14*n+15 at h
      omega
    have align : signal mark (encode mark target)=target := by
      obtain ⟨s,head⟩ := prev.begins
      change signal mark (encode mark (prev.marker.prefix++_))=prev.marker.prefix++_
      rw [head,List.append_assoc]
      exact sends_prefixed _
    let next := W51.WallDelayedMarker.extend block mark (d:=5) rfl five m long align
    change Construction (n+1)
    refine ⟨next,?_,?_,?_⟩
    · let rest := (encode mark target).take (m.prefix.length-5)
      change ∃ x, block++rest=prefix++x
      refine ⟨block.drop 5++rest,?_⟩
      rfl
    · change (block++(encode mark target).take (m.prefix.length-5)).length=14*(n+1)+15
      have count : m.prefix.length=14*n+15 := prev.count
      have total : (encode mark target).length=m.prefix.length+m.free := by
        rw [encode_length]
        change (m.prefix++List.replicate m.free false).length=_
        rw [List.length_append,List.length_replicate]
      rw [List.length_append,List.length_take,total,show block.length=19 by rfl]
      omega
    · change m.free+5=5*(n+1)+4
      have h : m.free=5*n+4 := prev.free
      omega

theorem specified_length (n : Nat) : (construction n).marker.prefix.length=14*n+15 :=
  (construction n).count

theorem unconstrained_length (n : Nat) : (construction n).marker.free=5*n+4 :=
  (construction n).free

theorem resets_with_arbitrary_suffix (n : Nat) (tail : List Bool) (size : tail.length=5*n+4)
    (a b : List Pair) (ha : a.length=5*(n+1)) (hb : b.length=5*(n+1)) :
    run ((construction n).marker.prefix++tail) a=run ((construction n).marker.prefix++tail) b := by
  apply (construction n).marker.resets
  · exact size.trans (unconstrained_length n).symm
  · exact ha.trans (depth_eq n).symm
  · exact hb.trans (depth_eq n).symm

private theorem read_length (y : Nat → Bool) (d L : Nat) : (W51.WallCascadePhysical.read y d L).length=L := by
  induction L generalizing d with
  | zero => rfl
  | succ n ih => simp only [W51.WallCascadePhysical.read,List.length_cons,ih]

private theorem read_append (y : Nat → Bool) (d l r : Nat) :
    W51.WallCascadePhysical.read y d (l+r)=
      W51.WallCascadePhysical.read y d l++W51.WallCascadePhysical.read y (d+l) r := by
  induction l generalizing d with
  | zero => simp [W51.WallCascadePhysical.read]
  | succ l ih =>
    rw [show (l+1)+r=(l+r)+1 by omega,W51.WallCascadePhysical.read,W51.WallCascadePhysical.read,ih]
    rw [show d+1+l=d+(l+1) by omega]
    rfl

open W51.ForcedHalf W51.WallFullFibre W51.WallReverse W51.WallCascadePhysical

theorem physical_histories {w X} (ex : Evolves w X) (n d : Nat)
    (finite : ∃ K, ∀ j, K≤j → X 0 j=false)
    (hit : read (X (5*(n+1))) d (14*n+15)=(construction n).marker.prefix) (v b : Nat → Bool) :
    let k := 5*(n+1)
    let u := lift v b k (X k)
    (∃ K, ∀ j, K≤j → u j=false) ∧
      simulate v u k=X k ∧ (∀ t, t<k → simulate v u t 0=b t) ∧
      ∀ j, d+19*(n+1)≤j → u j=X 0 j := by
  let k := 5*(n+1)
  let s := read (X k) (d+(14*n+15)) (5*n+4)
  let word := (construction n).marker.prefix++s
  have size : s.length=5*n+4 := read_length _ _ _
  apply all_histories_of_reset ex k d (19*(n+1)) word
    (fun a b ha hb => resets_with_arbitrary_suffix n s size a b ha hb) (by dsimp [k]; omega) finite _ v b
  rw [show 19*(n+1)=(14*n+15)+(5*n+4) by omega,read_append,hit]

#print axioms depth_eq
#print axioms specified_length
#print axioms unconstrained_length
#print axioms resets_with_arbitrary_suffix
#print axioms physical_histories
end W51.WallFiveMarker

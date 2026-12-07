prelude
import Arc123Arithmetic
import StationaryGeometry
import Init.Data.List.Range
import Init.Data.List.Pairwise
import Init.Data.List.TakeDrop
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.Lemmas
import Init.Data.Fin.Lemmas

namespace Erdos39.StationaryFamily

open Arc123Arithmetic
open TwoLiftGap

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

def left (j : Nat) := (site j).center+(site j).low
def right (j : Nat) := (site j).center+(site j).high

def origin (j : Nat) := (polynomial (site j).center % (2*(p:Int))).toNat

private def pieceSize (i : Nat) := ((piece i).high-(piece i).low+1).toNat
private def pieceRanks (i : Nat) :=
  List.range' (((site (piece i).region).center+(piece i).low).toNat) (pieceSize i)

private def pool (j : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if (piece n).region=j then pool j n ++ pieceRanks n else pool j n

private def capacity (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if (piece n).region=j then capacity j n+pieceSize n else capacity j n

def ranks (j : Nat) := (pool j 32).take (quota (72+j))

private theorem pool_length (j n : Nat) : (pool j n).length=capacity j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases he : (piece n).region=j <;>
      simp only [pool,capacity,he,if_true,if_false,List.length_append,
        pieceRanks,List.length_range',ih]

private theorem in_pool {n j x : Nat} (h : x ∈ pool j n) :
    ∃ i, i<n ∧ (piece i).region=j ∧ x∈pieceRanks i := by
  induction n with
  | zero => simp [pool] at h
  | succ n ih =>
    by_cases he : (piece n).region=j
    · rw [pool,if_pos he] at h
      rcases List.mem_append.mp h with hx|hx
      · obtain ⟨i,hi,hr,hx⟩ := ih hx
        exact ⟨i,by omega,hr,hx⟩
      · exact ⟨n,by omega,he,hx⟩
    · rw [pool,if_neg he] at h
      obtain ⟨i,hi,hr,hx⟩ := ih h
      exact ⟨i,by omega,hr,hx⟩

private theorem piece_bounds {i x : Nat} (hi : i<32) (hx : x∈pieceRanks i) :
    (site (piece i).region).center+(piece i).low ≤ (x:Int) ∧
    (x:Int) ≤ (site (piece i).region).center+(piece i).high := by
  obtain ⟨hr,hlo,horder,_,_⟩ := pieces i hi
  have hnonneg := (four_sites _ hr).2.1
  obtain ⟨t,ht,he⟩ := List.mem_range'.mp hx
  unfold pieceSize at ht
  simp only [Nat.one_mul] at he
  omega

private theorem distinct_range (s n : Nat) : (List.range' s n).Nodup := by
  induction n generalizing s with
  | zero => simp [List.range']
  | succ n ih =>
    rw [List.range'_succ,List.nodup_cons]
    refine ⟨fun h => ?_,ih _⟩
    obtain ⟨t,_,ht⟩ := List.mem_range'.mp h
    omega

private theorem separated {i k : Nat} (hk : k<32) (hi : i<k)
    (he : (piece i).region=(piece k).region) : (piece i).high < (piece k).low := by
  have table : ∀ a b : Fin 32, a.val < b.val → (piece a.val).region=(piece b.val).region →
      (piece a.val).high < (piece b.val).low := by decide
  exact table ⟨i,by omega⟩ ⟨k,hk⟩ hi he

private theorem pool_nodup (j n : Nat) (hn : n≤32) : (pool j n).Nodup := by
  induction n with
  | zero => simp [pool]
  | succ n ih =>
    by_cases he : (piece n).region=j
    · rw [pool,if_pos he,List.nodup_append]
      refine ⟨ih (by omega),distinct_range _ _,?_⟩
      intro a ha b hb hab
      obtain ⟨i,hi,hr,hm⟩ := in_pool ha
      have h₁ := (piece_bounds (by omega) hm).2
      have h₂ := (piece_bounds (by omega) hb).1
      have hg := separated (by omega) hi (hr.trans he.symm)
      rw [hr] at h₁
      rw [he] at h₂
      omega
    · rw [pool,if_neg he]
      exact ih (by omega)

theorem rank_count {j : Nat} (hj : j<4) :
    (ranks j).Nodup ∧ (ranks j).length=quota (72+j) := by
  have table : ∀ i : Fin 4, capacity i.val 32=available i.val := by decide
  have hq := (four_sites j hj).2.2.2.2.2.2.2
  dsimp [ranks]
  refine ⟨(pool_nodup j 32 (by decide)).take, List.length_take_of_le ?_⟩
  rwa [pool_length,table ⟨j,hj⟩]

private theorem origin_cast (j : Nat) : (origin j:Int)=polynomial (site j).center % (2*(p:Int)) := by
  have hn := Int.emod_nonneg (polynomial (site j).center) (by decide : (2*(p:Int))≠0)
  unfold origin
  omega

theorem origin_bound (j : Nat) : origin j < 2*p := by
  have hh := Int.emod_lt_of_pos (polynomial (site j).center) (by decide : (0:Int)<2*(p:Int))
  have he := origin_cast j
  omega

private theorem poly (t : Int) : StationaryDigit.value 1 t = polynomial t := by
  simp only [StationaryDigit.value, polynomial, Int.mul_assoc, Int.one_mul]

theorem member {j r : Nat} (hr : r∈ranks j) :
    left j ≤ (r:Int) ∧ (r:Int) ≤ right j ∧ low p (origin j) r < (c:Int) := by
  obtain ⟨i,hi,he,hx⟩ := in_pool (List.mem_of_mem_take hr)
  obtain ⟨hl,hu⟩ := piece_bounds hi hx
  obtain ⟨_,hlo,_,hhi,_⟩ := pieces i hi
  obtain rfl := he
  let a := (site (piece i).region).center
  have hm := every_piece_eligible i hi ((r:Int)-a) (by dsimp [a]; omega) (by dsimp [a]; omega)
  change (StationaryDigit.value 1 (a+((r:Int)-a))-StationaryDigit.value 1 a)%_ < _ at hm
  rw [show a+((r:Int)-a)=(r:Int) by omega,poly,poly] at hm
  refine ⟨by unfold left; omega,by unfold right; omega,?_⟩
  rw [low,origin_cast,Int.sub_emod_emod]
  exact hm

theorem physical_bound {j r : Nat} (hj : j<4) (hr : r∈ranks j) : r < 2*p := by
  have hb := (four_sites j hj).2.2.1
  have ht := (member hr).2.1
  unfold right at ht
  omega

private def Apart (x y a b : Int) : Prop :=
  (y<a ∨ b<x) ∧ (y+(p:Int)<a ∨ b<x+(p:Int)) ∧ (y<a+(p:Int) ∨ b+(p:Int)<x)

private instance (x y a b : Int) : Decidable (Apart x y a b) := by
  unfold Apart
  infer_instance

private theorem three_lifts {x y : Nat} (hx : x<2*p) (hy : y<2*p) (he : x%p=y%p) :
    (x:Int)=y ∨ (x:Int)+(p:Int)=y ∨ (y:Int)+(p:Int)=x := by
  have hm : (x:Int)%(p:Int)=(y:Int)%(p:Int) := by
    rw [Int.ofNat_mod_ofNat,Int.ofNat_mod_ofNat,he]
  obtain ⟨t,ht⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm)
  change (x:Int)-(y:Int)=775000000000019*t at ht
  change x<1550000000000038 at hx
  change y<1550000000000038 at hy
  change (x:Int)=y ∨ (x:Int)+775000000000019=y ∨ (y:Int)+775000000000019=x
  omega

private theorem apart_classes {x y : Nat} {L H A B : Int} (hx : x<2*p) (hy : y<2*p)
    (hl : L≤(x:Int)) (hh : (x:Int)≤H) (ha : A≤(y:Int)) (hb : (y:Int)≤B)
    (sep : Apart L H A B) : x%p≠y%p := by
  intro he
  obtain ⟨h₁,h₂,h₃⟩ := sep
  rcases three_lifts hx hy he with t|t|t <;> omega

/-- A stationary rank determines its site and physical representative from
its residue class modulo the lifted prime. -/
theorem class_exclusive {j k r s : Nat} (hj : j<4) (hk : k<4)
    (hr : r∈ranks j) (hs : s∈ranks k) (he : r%p=s%p) : j=k ∧ r=s := by
  obtain ⟨hl,hh,_⟩ := member hr
  obtain ⟨ha,hb,_⟩ := member hs
  have hx := physical_bound hj hr
  have hy := physical_bound hk hs
  by_cases hsame : j=k
  · subst k
    have hw := (four_sites j hj).2.2.2.1
    simp only [left,right] at hl hh ha hb
    rcases three_lifts hx hy he with t|t|t <;> exact ⟨rfl,by omega⟩
  · have table : ∀ m n : Fin 4, m.val≠n.val →
        Apart (left m.val) (right m.val) (left n.val) (right n.val) := by decide
    exact False.elim ((apart_classes hx hy hl hh ha hb (table ⟨j,hj⟩ ⟨k,hk⟩ hsame)) he)

/-- These four stationary sites spend no residue class belonging to the
physical pool for scales 76 through 98. -/
theorem avoids_short {j r s : Nat} (hj : j<4) (hr : r∈ranks j)
    (hl : 6274606≤s) (hh : s<833894346545) : r%p≠s%p := by
  have table : ∀ m : Fin 4, Apart (left m.val) (right m.val) 6274606 833894346544 := by decide
  obtain ⟨ha,hb,_⟩ := member hr
  exact apart_classes (physical_bound hj hr) (by change s<1550000000000038; omega)
    ha hb (by omega) (by omega) (table ⟨j,hj⟩)

theorem gap_bounds {j r s : Nat} (hj : j<4) (hr : r∈ranks j) (hs : s∈ranks j) (hrs : r<s) :
    (old:Int) < mark c p (origin j) s - mark c p (origin j) r ∧
    mark c p (origin j) s - mark c p (origin j) r < (2:Int)^(72+j) := by
  obtain ⟨h₁,_,h₂⟩ := member hr
  obtain ⟨_,h₃,h₄⟩ := member hs
  exact StationaryGeometry.gap_bounds hj h₁ h₃ (by omega) h₂ h₄

end Erdos39.StationaryFamily

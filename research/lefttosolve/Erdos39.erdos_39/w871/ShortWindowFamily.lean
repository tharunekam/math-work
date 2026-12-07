prelude
import CircularWindowSelection
import TwoLiftSmallWindow
import Arc123Arithmetic
import DyadicRowPlacement
import Init.Data.List.Range

namespace Erdos39.ShortWindowFamily

open Erdos39.ArcOriginSelection (accepts)
open Erdos39.Arc123Arithmetic (p c old quota)
open Erdos39.TwoLiftGap (low mark polynomial)
open Erdos39.CircularWindowSelection (eligible winner winner_spec)

def length (i : Nat) := (quota (76+i)-1)*(2*p)/c+1

def start : Nat → Nat
  | 0 => 6274606
  | i+1 => start i+length i

def window (i : Nat) := List.range' (start i) (length i)

private def value (r : Nat) := 4*(r*r)+r

def origin (i : Nat) := winner (2*p) c value (window i)

def ranks (i : Nat) :=
  (eligible (2*p) c value (window i) (origin i)).take (quota (76+i))

private theorem lift_iff {u i : Nat} (hu : u<2*p) :
    accepts (2*p) (value i%(2*p)) c u = true ↔ low p u i < (c:Int) := by
  let q := 2*p
  let s := value i%q
  have hns : u ≤ s+q := by unfold q at *; omega
  have hpoly : ((value i : Nat) : Int) = polynomial i := by simp [value, polynomial]
  have hc : (((s+q-u)%q : Nat):Int) = low p u i := by
    rw [← Int.ofNat_mod_ofNat, Int.ofNat_sub hns]
    have hs : (s:Int) = polynomial i % (q:Int) := by
      unfold s
      rw [← Int.ofNat_mod_ofNat, hpoly]
    simp only [Int.natCast_add, hs]
    rw [show polynomial i % (q:Int) + (q:Int) - (u:Int) =
      (polynomial i % (q:Int) - (u:Int)) + (q:Int) from by omega,
      Int.add_emod_right, Int.emod_sub_emod]
    simp [q, low]
  change decide ((s+q-u)%q<c) = true ↔ _
  rw [decide_eq_true_iff]
  omega

private theorem monotone {i j : Nat} (h : i≤j) : start i≤start j := by
  induction j with
  | zero =>
    have he : i=0 := by omega
    exact he ▸ Nat.le_refl _
  | succ j ih =>
    by_cases he : i=j+1
    · exact he ▸ Nat.le_refl _
    · have ht := ih (by omega)
      rw [start]
      omega

theorem interval_bounds (i : Nat) (hi : i<23) : 6274606≤start i ∧ start (i+1)≤833894346545 := by
  have hlo := monotone (i:=0) (j:=i) (Nat.zero_le _)
  have hhi := monotone (i:=i+1) (j:=23) (by omega)
  have final : start 23=833894346545 := by decide
  exact ⟨hlo, final ▸ hhi⟩

private theorem range_nodup (s n : Nat) : (List.range' s n).Nodup := by
  induction n generalizing s with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range'_succ, List.nodup_cons]
    refine ⟨?_,ih _⟩
    intro hx
    obtain ⟨t,_,he⟩ := List.mem_range'.mp hx
    omega

theorem origin_bound (i : Nat) : origin i<2*p :=
  (winner_spec (2*p) c value (window i) (by decide) (by decide)).1

theorem rank_count (i : Nat) (hi : i<23) :
    (ranks i).Nodup ∧ (ranks i).length=quota (76+i) := by
  have h := (winner_spec (2*p) c value (window i) (by decide) (by decide)).2
  rw [show (window i).length=length i from List.length_range'] at h
  have cap : quota (76+i)≤(length i*c+2*p-1)/(2*p) :=
    (Erdos39.Arc123Arithmetic.short_windows i hi).2.1
  have nd : (eligible (2*p) c value (window i) (origin i)).Nodup :=
    List.Nodup.sublist List.filter_sublist (range_nodup _ _)
  exact ⟨List.Nodup.sublist (List.take_sublist _ _) nd,List.length_take_of_le (Nat.le_trans cap h)⟩

theorem member {i r : Nat} (hr : r∈ranks i) :
    start i≤r ∧ r<start (i+1) ∧ 0≤low p (origin i) r ∧ low p (origin i) r<(c:Int) := by
  have hm := List.mem_filter.mp (List.mem_of_mem_take hr)
  obtain ⟨t,ht,he⟩ := List.mem_range'.mp hm.1
  have pos : 0≤low p (origin i) r := Int.emod_nonneg _ (by decide)
  refine ⟨by omega,?_,pos,(lift_iff (origin_bound i)).mp hm.2⟩
  change r<start i+length i
  omega

theorem pool_bounds {i r : Nat} (hi : i<23) (hr : r∈ranks i) :
    6274606≤r ∧ r<833894346545 := by
  have hs := interval_bounds i hi
  have hm := member hr
  omega

/-- The physical short windows are already inside [0,p), so no two short rows
can claim the same residue class. -/
theorem class_exclusive {i j r s : Nat} (hi : i<23) (hj : j<23)
    (hr : r∈ranks i) (hs : s∈ranks j) (he : r%p=s%p) : i=j ∧ r=s := by
  have h1 := pool_bounds hi hr
  have h2 := pool_bounds hj hs
  have hp : 833894346545<p := by decide
  rw [Nat.mod_eq_of_lt (by omega : r<p),Nat.mod_eq_of_lt (by omega : s<p)] at he
  have a := member hr
  have b := member hs
  by_cases h : i<j
  · have := monotone (i:=i+1) (j:=j) (by omega); omega
  · by_cases h' : j<i
    · have := monotone (i:=j+1) (j:=i) (by omega); omega
    · omega

private theorem span_cap (i : Nat) (hi : i<23) :
    (c:Int)*((length i:Int)-1)+(c:Int)-1 < ((2^(76+i):Nat):Int) := by
  let ok := fun j => decide ((c:Int)*((length j:Int)-1)+(c:Int)-1 < ((2^(76+j):Nat):Int))
  have all : (List.range' 0 23).all ok=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range'.mpr ⟨i,hi,by omega⟩))

theorem gap_bounds {i x y : Nat} (hi : i<23) (hx : x∈ranks i) (hy : y∈ranks i) (hxy : x<y) :
    (old:Int)<mark c p (origin i) y-mark c p (origin i) x ∧
    mark c p (origin i) y-mark c p (origin i) x < ((2^(76+i):Nat):Int) := by
  obtain ⟨xmin,_,_,dx⟩ := member hx
  obtain ⟨_,ymax,_,dy⟩ := member hy
  obtain ⟨lo,hi'⟩ := interval_bounds i hi
  change y<start i+length i at ymax
  change start i+length i≤833894346545 at hi'
  have geo := TwoLiftSmallWindow.scale76to98 (u:=(origin i:Int)) (lo:=(start i:Int))
    (hi:=(start i:Int)+(length i:Int)-1) (i:=(x:Int)) (j:=(y:Int))
    (by omega) (by omega) (by omega) (by omega) (by omega) dx dy
  have id : (start i:Int)+(length i:Int)-1-(start i:Int)=(length i:Int)-1 := by omega
  rw [id] at geo
  exact ⟨geo.1,Int.lt_of_le_of_lt geo.2 (span_cap i hi)⟩

theorem ranked_placement (i : Nat) (hi : i<23) :
    let j:=76+i
    let val:=fun x : Nat => mark c p (origin i) x
    ∃ base ∈ ranks i, ((ranks i).map (DyadicRowPlacement.place j val base)).Nodup ∧
      ((ranks i).map (DyadicRowPlacement.place j val base)).length=(ranks i).length ∧
      (∀ z ∈ (ranks i).map (DyadicRowPlacement.place j val base), 2^j≤z ∧ z<2^(j+1)) ∧
      ∀ x ∈ ranks i, ∀ y ∈ ranks i, (DyadicRowPlacement.place j val base y:Int)-
        (DyadicRowPlacement.place j val base x:Int)=val y-val x := by
  have hp := (Erdos39.Arc123Arithmetic.quota_spec (76+i) (by omega)).1
  obtain ⟨nd,sz⟩ := rank_count i hi
  apply DyadicRowPlacement.row _ _ (fun he => by rw [he] at sz; simp at sz; omega) nd
  intro x hx y hy hxy
  obtain ⟨hg,hs⟩ := gap_bounds hi hx hy hxy
  have ho : 0≤(old:Int) := by decide
  exact ⟨by omega,hs⟩

end Erdos39.ShortWindowFamily

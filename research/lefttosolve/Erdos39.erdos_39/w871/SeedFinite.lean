prelude
import Arc123Arithmetic
import Init.Data.List.Lemmas
import Init.Data.List.Impl
import Init.Omega

/-! Exact finite dyadic seed from SeedBlocks, on lists of natural numbers. -/
namespace Erdos39.SeedFinite

open Erdos39.Arc123Arithmetic (quota quota_spec)

/-- The relative marks at dyadic scales 0 through 22. -/
def offsets : Nat → List Nat
  | 17 => [0,1]
  | 18 => [0,2]
  | 19 => [0,3]
  | 20 => [0,4,9]
  | 21 => [0,6,13]
  | 22 => [0,8,18,29]
  | _ => [0]

def points (j : Nat) : List Nat := (offsets j).map (2^j + ·)

private def indices : Nat → List Nat
  | 0 => []
  | n+1 => n :: indices n

private theorem mem_indices {j n : Nat} (h : j<n) : j ∈ indices n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hj : j=n
    · exact hj ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

/-- A positive within-block difference remembers its actual translated endpoints. -/
structure Pair where
  scale : Nat
  left : Nat
  right : Nat
  deriving DecidableEq

def gap (a : Pair) := a.right-a.left

def pairs (j : Nat) : List Pair :=
  (points j).flatMap fun a =>
    ((points j).filter fun b => decide (a<b)).map (fun b => ⟨j,a,b⟩)

def allPairs : List Pair := (indices 23).flatMap pairs

def pairAt (d : Nat) : Option Pair := allPairs.find? (fun a => gap a == d)

private theorem complete {j a b : Nat} (hj : j<23) (ha : a∈points j)
    (hb : b∈points j) (hab : a<b) : Pair.mk j a b ∈ allPairs :=
  List.mem_flatMap_of_mem (mem_indices hj) (List.mem_flatMap_of_mem ha
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨hb,decide_eq_true hab⟩)))

private def rowOK (j : Nat) : Bool :=
  decide ((points j).Nodup ∧ (points j).length=quota j) &&
    (points j).all (fun x => decide (2^j≤x ∧ x<2^(j+1) ∧ x≤2^j+29))

set_option maxRecDepth 8192 in
private theorem rows_checked : (indices 23).all rowOK = true := by decide

set_option maxRecDepth 8192 in
private theorem table_checked :
    allPairs.all (fun a => decide (pairAt (gap a) = some a)) = true := by decide

/-- Every row has distinct points, the exact registered minimum size, its dyadic
location, and an upper endpoint at most 29 beyond the start. -/
theorem row_spec {j : Nat} (hj : j<23) : (points j).Nodup ∧ (points j).length=quota j ∧
    ∀ x ∈ points j, 2^j≤x ∧ x<2^(j+1) ∧ x≤2^j+29 := by
  have hr := List.all_eq_true.mp rows_checked j (mem_indices hj)
  unfold rowOK at hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨hnum,hpts⟩ := hr
  obtain ⟨nodup,size⟩ := of_decide_eq_true hnum
  exact ⟨nodup,size,fun x hx => of_decide_eq_true (List.all_eq_true.mp hpts x hx)⟩

theorem exact_quota {j : Nat} (hj : j<23) :
    0<(points j).length ∧ ((points j).length-1)^2*(j+2)^4 < 2^j ∧
      2^j ≤ (points j).length^2*(j+2)^4 := by
  rw [(row_spec hj).2.1]
  exact quota_spec j (by omega)

theorem gap_le_29 {j a b : Nat} (hj : j<23) (ha : a∈points j) (hb : b∈points j) :
    b-a≤29 := by
  have left := (row_spec hj).2.2 a ha
  have right := (row_spec hj).2.2 b hb
  omega

/-- An equal positive difference recovers the scale and both ordered endpoints. -/
theorem gap_unique {j k a b c d : Nat} (hj : j<23) (hk : k<23)
    (ha : a∈points j) (hb : b∈points j) (hc : c∈points k) (hd : d∈points k)
    (hab : a<b) (hcd : c<d) (he : b-a=d-c) : j=k ∧ a=c ∧ b=d := by
  have left := of_decide_eq_true (List.all_eq_true.mp table_checked _ (complete hj ha hb hab))
  have right := of_decide_eq_true (List.all_eq_true.mp table_checked _ (complete hk hc hd hcd))
  change pairAt (b-a) = some ⟨j,a,b⟩ at left
  change pairAt (d-c) = some ⟨k,c,d⟩ at right
  rw [he,right] at left
  have h := Option.some.inj left.symm
  exact ⟨congrArg Pair.scale h, congrArg Pair.left h, congrArg Pair.right h⟩

theorem row_sidon {j a b c d : Nat} (hj : j<23) (ha : a∈points j) (hb : b∈points j)
    (hc : c∈points j) (hd : d∈points j) (he : a+b=c+d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  by_cases h : a<c
  · have hg := gap_unique hj hj ha hc hd hb h (by omega) (by omega)
    omega
  · by_cases h' : c<a
    · have hg := gap_unique hj hj hc ha hb hd h' (by omega) (by omega)
      omega
    · omega

/-- The seed uses 33 points and 15 positive within-block differences. -/
theorem seed_totals : ((indices 23).flatMap points).length=33 ∧ allPairs.length=15 := by decide

end Erdos39.SeedFinite

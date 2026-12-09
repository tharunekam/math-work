module
prelude
public import Repeated41ForestGroups
public import Repeated41UniqueSupplier
import Init.Data.List.Pairwise
import Init.Data.List.Perm
import Init.Data.List.Nat.Basic
import Init.Omega
import Init.RCases

@[expose] public section
namespace Repeated41SectorCount
open Repeated41ForestSplit

/-- Ordinary vertices inherit their binary root's sector. The removed factor
five and binary roots outside the selected family receive no sector. -/
def owner (M : Nat) (source : Nat → Supplier) (rootTag : Nat → Option Nat)
    (p : Nat) : Option Nat :=
  match source p with
  | .binary => rootTag p
  | .repeated => none
  | .ordinary q => if _ : p < q ∧ q ≤ M then owner M source rootTag q else none
termination_by M-p
decreasing_by omega

def touches (tag : Nat → Option Nat) (i : Nat) : Bool :=
  core10.any (fun p => decide (tag p = some i))

private def reps : List Nat := [7,163,3361,8191]

private theorem in_reps {tag : Nat → Option Nat} (five : tag 5 = none)
    (edge : ∀ p ∈ core10, ∀ q ∈ core10, q ∣ p+1 → tag p = tag q)
    {i : Nat} (hit : touches tag i = true) : i ∈ reps.filterMap tag := by
  have three := (edge 5 (by decide) 3 (by decide) (by decide)).symm.trans five
  have h13 := edge 13 (by decide) 7 (by decide) (by decide)
  have h3301 := (edge 3301 (by decide) 13 (by decide) (by decide)).trans h13
  have h127 := (edge 3301 (by decide) 127 (by decide) (by decide)).symm.trans h3301
  have h1303 := edge 1303 (by decide) 163 (by decide) (by decide)
  obtain ⟨p, hp, yes⟩ := List.any_eq_true.mp hit
  have tagP := of_decide_eq_true yes
  simp only [core10,List.mem_cons,List.not_mem_nil,or_false] at hp
  apply List.mem_filterMap.mpr
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [three] at tagP
  · simp [five] at tagP
  · exact ⟨7,by decide,tagP⟩
  · exact ⟨7,by decide,h13.symm.trans tagP⟩
  · exact ⟨7,by decide,h127.symm.trans tagP⟩
  · exact ⟨7,by decide,h3301.symm.trans tagP⟩
  · exact ⟨163,by decide,tagP⟩
  · exact ⟨163,by decide,h1303.symm.trans tagP⟩
  · exact ⟨3361,by decide,tagP⟩
  · exact ⟨8191,by decide,tagP⟩

/-- Distinct sectors meeting the known support inject into four representatives.
The same count works for any subfamily of the selected sectors. -/
theorem count {tag : Nat → Option Nat} (five : tag 5 = none)
    (edge : ∀ p ∈ core10, ∀ q ∈ core10, q ∣ p+1 → tag p = tag q)
    (ids : List Nat) (distinct : ids.Nodup) :
    (ids.filter (touches tag)).length ≤ 4 ∧
      ids.length-4 ≤ (ids.filter (fun i => !(touches tag i))).length := by
  have sub : ids.filter (touches tag) ⊆ reps.filterMap tag :=
    fun i hi => in_reps five edge (List.mem_filter.mp hi).2
  have nd : (ids.filter (touches tag)).Nodup := List.Pairwise.filter _ distinct
  have le := List.Nodup.length_le_of_subset nd sub
  have cap : (reps.filterMap tag).length ≤ 4 := List.length_filterMap_le tag reps
  have total := (List.filter_append_perm (touches tag) ids).length_eq
  rw [List.length_append] at total
  omega

/-- Unique ordinary suppliers and the stripped binary root five suffice for
both sector-count premises in the joint Euler budget. Each prime divisor
contributes two distinct sectors and one no-five sector. -/
theorem supplier_counts {M k : Nat} {source : Nat → Supplier} {rootTag : Nat → Option Nat}
    (five : source 5 = .binary) (stripped : rootTag 5 = none)
    (bounded : ∀ p ∈ core10, p ≤ M)
    (parent : ∀ p ∈ core10, ∀ q ∈ core10, q ∣ p+1 → source q = .ordinary p ∧ q < p)
    (all noFive : List Nat) (nd : all.Nodup) (ndFive : noFive.Nodup)
    (two : all.length = 2*k) (one : noFive.length = k) :
    let tag := owner M source rootTag
    (all.filter (touches tag)).length ≤ 4 ∧
      2*k-4 ≤ (all.filter (fun i => !(touches tag i))).length ∧
      k-4 ≤ (noFive.filter (fun i => !(touches tag i))).length := by
  let tag := owner M source rootTag
  have tag5 : tag 5 = none := by simp [tag,owner,five,stripped]
  have edge : ∀ p ∈ core10, ∀ q ∈ core10, q ∣ p+1 → tag p = tag q := by
    intro p hp q hq dv
    obtain ⟨hqsrc,lt⟩ := parent p hp q hq dv
    symm
    change owner M source rootTag q = owner M source rootTag p
    rw [owner,hqsrc]
    simp [lt,bounded p hp]
  have a := count tag5 edge all nd
  have n := count tag5 edge noFive ndFive
  exact ⟨a.1,two ▸ a.2,one ▸ n.2⟩

/-- Assign label 2r to the sector without a removed five and 2r+1 to its companion. -/
def noFiveIds (rs : List Nat) : List Nat := rs.map (fun r => 2*r)
def allIds (rs : List Nat) : List Nat := noFiveIds rs ++ rs.map (fun r => 2*r+1)

private theorem id_counts {rs : List Nat} (nd : rs.Nodup) :
    (allIds rs).Nodup ∧ (noFiveIds rs).Nodup ∧ (allIds rs).length = 2*rs.length ∧
    (noFiveIds rs).length = rs.length := by
  have even : (noFiveIds rs).Nodup := List.pairwise_map.mpr (nd.imp (by
    intro a b h eq
    apply h
    change 2*a=2*b at eq
    omega))
  have odd : (rs.map (fun r => 2*r+1)).Nodup := List.pairwise_map.mpr (nd.imp (by
    intro a b h eq
    apply h
    change 2*a+1=2*b+1 at eq
    omega))
  have disj : (allIds rs).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨even,odd,?_⟩
    intro x hx y hy eq
    obtain ⟨r,_,hr⟩ := List.mem_map.mp hx
    obtain ⟨s,_,hs⟩ := List.mem_map.mp hy
    change 2*r=x at hr
    change 2*s+1=y at hs
    omega
  exact ⟨disj,even,by simp [allIds,noFiveIds,Nat.two_mul],by simp [noFiveIds]⟩

/-- The multiplicity-one ordinary prime cover constructs the supplier map.
Only the tags of exceptional binary roots are chosen. All ordinary sector
memberships, the number of sectors, and the two lower bounds follow. -/
theorem cover_counts {P rootsB rootsR : List Nat} {children : Nat → List Nat}
    (nd : P.Nodup) (cover : P.Perm ((rootsB++rootsR)++P.flatMap children))
    (five : 5 ∈ rootsB) (known : ∀ p ∈ core10, p ∈ P)
    (coreChild : ∀ p ∈ core10, ∀ q ∈ core10, q ∣ p+1 → q ∈ children p)
    (decreases : ∀ p ∈ P, ∀ q ∈ children p, q < p)
    (rs : List Nat) (distinct : rs.Nodup) (rootTag : Nat → Option Nat)
    (stripped : rootTag 5 = none) :
    ∃ source : Nat → Supplier,
      (∀ q ∈ rootsB, source q = .binary) ∧ (∀ q ∈ rootsR, source q = .repeated) ∧
      (∀ p ∈ P, ∀ q ∈ children p, source q = .ordinary p) ∧
      let tag := owner P.sum source rootTag
      ((allIds rs).filter (touches tag)).length ≤ 4 ∧
      2*rs.length-4 ≤ ((allIds rs).filter (fun i => !(touches tag i))).length ∧
      rs.length-4 ≤ ((noFiveIds rs).filter (fun i => !(touches tag i))).length := by
  obtain ⟨source,binary,repeated,ordinary⟩ := has_supplier nd cover
  refine ⟨source,binary,repeated,ordinary,?_⟩
  have bounded {L : List Nat} {p : Nat} (h : p ∈ L) : p ≤ L.sum := by
    induction L with
    | nil => cases h
    | cons q tail ih =>
      rcases List.mem_cons.mp h with rfl|ht
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)
  obtain ⟨allNd,fiveNd,bothLen,oneLen⟩ := id_counts distinct
  apply supplier_counts (binary 5 five) stripped (fun p hp => bounded (known p hp)) _
    (allIds rs) (noFiveIds rs) allNd fiveNd bothLen oneLen
  intro p hp q hq dvd
  have child := coreChild p hp q hq dvd
  exact ⟨ordinary p (known p hp) q child,decreases p (known p hp) q child⟩

end Repeated41SectorCount
#print axioms Repeated41SectorCount.count
#print axioms Repeated41SectorCount.supplier_counts
#print axioms Repeated41SectorCount.cover_counts

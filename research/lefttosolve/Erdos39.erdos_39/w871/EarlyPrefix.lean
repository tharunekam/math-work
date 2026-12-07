prelude
import SeedFinite
import OrdinaryFamily
import Init.Data.List.Impl
import Init.Data.List.Range

/-! The joint early dyadic prefix, with a concrete forbidden-difference inventory. -/
namespace Erdos39.EarlyPrefix

open Erdos39.Arc123Arithmetic (quota)

def points (j : Nat) : List Nat :=
  if j<23 then SeedFinite.points j else OrdinaryFamily.points j

theorem row_spec {j : Nat} (hj : j<42) : (points j).Nodup ∧ (points j).length=quota j ∧
    ∀ x ∈ points j, 2^j≤x ∧ x<2^(j+1) ∧ x≤2^j+4918589 := by
  by_cases hs : j<23
  · rw [points, if_pos hs]
    obtain ⟨nd,sz,loc⟩ := SeedFinite.row_spec hs
    refine ⟨nd,sz,?_⟩
    intro x hx
    have hh := loc x hx
    omega
  · rw [points, if_neg hs]
    obtain ⟨nd,sz,loc⟩ := OrdinaryFamily.row_spec (by omega) hj
    refine ⟨nd,sz,?_⟩
    intro x hx
    have hh := loc x hx
    have width : OrdinaryFamily.width j≤4918589 := by
      by_cases h : j≤28 <;> simp [OrdinaryFamily.width, h]
    omega

theorem diameter {j a b : Nat} (hj : j<42) (ha : a∈points j) (hb : b∈points j) :
    b-a≤4918589 := by
  have h1 := ((row_spec hj).2.2 a ha).1
  have h2 := ((row_spec hj).2.2 b hb).2.2
  omega

theorem gap_unique {j k a b c d : Nat} (hj : j<42) (hk : k<42)
    (ha : a∈points j) (hb : b∈points j) (hc : c∈points k) (hd : d∈points k)
    (hab : a<b) (hcd : c<d) (he : b-a=d-c) : j=k ∧ a=c ∧ b=d := by
  by_cases sj : j<23 <;> by_cases sk : k<23 <;>
    simp only [points,sj,sk,if_pos,if_false] at ha hb hc hd
  · exact SeedFinite.gap_unique sj sk ha hb hc hd hab hcd he
  · have h1 := SeedFinite.gap_le_29 sj ha hb
    have h2 := OrdinaryFamily.clears_seed (by omega) hk hc hd hcd
    omega
  · have h1 := OrdinaryFamily.clears_seed (by omega) hj ha hb hab
    have h2 := SeedFinite.gap_le_29 sk hc hd
    omega
  · exact OrdinaryFamily.gap_unique (by omega) hj (by omega) hk ha hb hc hd hab hcd he

private def distance (a b : Nat) := max a b-min a b

private theorem distance_of_lt {a b : Nat} (h : a<b) :
    distance a b=b-a ∧ distance b a=b-a := by
  simp [distance, Nat.max_eq_right (Nat.le_of_lt h), Nat.min_eq_left (Nat.le_of_lt h),
    Nat.max_eq_left (Nat.le_of_lt h), Nat.min_eq_right (Nat.le_of_lt h)]

/-- Emit the absolute gap of every unordered pair of list positions, exactly one
per pair of positions. The rows need not be presented in increasing order. -/
def rowGaps : List Nat → List Nat
  | [] => []
  | x::xs => xs.map (distance x) ++ rowGaps xs

private def pairCount : Nat → Nat
  | 0 => 0
  | n+1 => n+pairCount n

private theorem rowGaps_length (xs : List Nat) : (rowGaps xs).length=pairCount xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [rowGaps,List.length_append,List.length_map,List.length_cons,pairCount,ih]

private theorem rowGaps_cover {a b : Nat} (xs : List Nat) (ha : a∈xs) (hb : b∈xs) (hab : a<b) :
    b-a∈rowGaps xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with ax | ax <;> rcases List.mem_cons.mp hb with bx | bx
    · omega
    · subst x
      apply List.mem_append_left _
      exact List.mem_map.mpr ⟨b, bx, (distance_of_lt hab).1⟩
    · subst x
      apply List.mem_append_left _
      exact List.mem_map.mpr ⟨a, ax, (distance_of_lt hab).2⟩
    · exact List.mem_append_right _ (ih ax bx)

private theorem rowGaps_sound {d : Nat} (xs : List Nat) (nd : xs.Nodup) (mem : d∈rowGaps xs) :
    ∃ a∈xs, ∃ b∈xs, a<b ∧ b-a=d := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨hx,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_append.mp mem with head | rest
    · obtain ⟨y,hy,eq⟩ := List.mem_map.mp head
      have hne : x≠y := fun he => hx (he.symm ▸ hy)
      by_cases h : x<y
      · exact ⟨x,List.mem_cons_self,y,List.mem_cons_of_mem _ hy,h,(distance_of_lt h).1.symm.trans eq⟩
      · have h' : y<x := by omega
        exact ⟨y,List.mem_cons_of_mem _ hy,x,List.mem_cons_self,h',(distance_of_lt h').2.symm.trans eq⟩
    · obtain ⟨a,ha,b,hb,hab,eq⟩ := ih tail rest
      exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,hab,eq⟩

def forbidden : List Nat := (List.range' 0 42).flatMap (fun j => rowGaps (points j))

theorem gap_mem {j a b : Nat} (hj : j<42) (ha : a∈points j) (hb : b∈points j) (hab : a<b) :
    b-a∈forbidden :=
  List.mem_flatMap_of_mem (List.mem_range'.mpr ⟨j,hj,by omega⟩) (rowGaps_cover _ ha hb hab)

theorem forbidden_bounds {d : Nat} (hd : d∈forbidden) : 0<d ∧ d≤4918589 := by
  obtain ⟨j,hj,hg⟩ := List.mem_flatMap.mp hd
  obtain ⟨i,hi,he⟩ := List.mem_range'.mp hj
  have hj' : j<42 := by omega
  obtain ⟨a,ha,b,hb,hab,eq⟩ := rowGaps_sound _ (row_spec hj').1 hg
  have bound := diameter hj' ha hb
  omega

private def totalPairs : List Nat → Nat
  | [] => 0
  | j::js => pairCount (quota j)+totalPairs js

private theorem total_length (js : List Nat) (allSmall : ∀ j∈js, j<42) :
    (js.flatMap (fun j => rowGaps (points j))).length=totalPairs js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons, List.length_append, rowGaps_length,
      (row_spec (allSmall j List.mem_cons_self)).2.1, totalPairs, ih (fun i hi => allSmall i (List.mem_cons_of_mem _ hi))]

set_option maxRecDepth 8192 in
theorem forbidden_length : forbidden.length=716791 := by
  rw [forbidden, total_length]
  · decide
  · intro j hj
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hj
    omega

theorem forbidden_spec : forbidden.length≤716791 ∧ (∀ d∈forbidden, 0<d ∧ d≤4918589) ∧
    ∀ j<42, ∀ a∈points j, ∀ b∈points j, a<b → b-a∈forbidden :=
  ⟨Nat.le_of_eq forbidden_length, fun _ hd => forbidden_bounds hd,
   fun _ hj _ ha _ hb hab => gap_mem hj ha hb hab⟩

end Erdos39.EarlyPrefix

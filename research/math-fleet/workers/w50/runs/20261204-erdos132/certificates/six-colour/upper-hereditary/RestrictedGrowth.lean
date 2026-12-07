import Mathlib.Data.List.Nodup

namespace Erdos132.RestrictedGrowth

/-- Enumerate all first-occurrence hue names in a suffix with `seen` names
already assigned. Old names are strictly below `seen`; the next fresh name is
exactly `seen`. This construction does not enumerate permutations of hues. -/
def words : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, seen => (List.range (seen+1)).flatMap fun i =>
      (words n (if i=seen then seen+1 else seen)).map (i :: ·)

private theorem prepend {n seen i : Nat} {r : List Nat} (bound : i≤seen)
    (suffix : r ∈ words n (if i=seen then seen+1 else seen)) :
    i::r ∈ words (n+1) seen := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨r,suffix,rfl⟩

/-- The complete numeric word covers every actual finite sequence, even when
its colours come from an arbitrary type and the initial list has unused entries. -/
theorem normalize_aux {α : Type*} [DecidableEq α] (xs seen : List α) (unique : seen.Nodup) :
    ∃ r∈words xs.length seen.length, ∃ extra : List α, (seen++extra).Nodup ∧
      r.map (fun i=>(seen++extra)[i]?) = xs.map some := by
  induction xs generalizing seen with
  | nil => exact ⟨[],.head _,[],by simpa using unique,rfl⟩
  | cons x xs ih =>
    by_cases old : x ∈ seen
    · obtain ⟨r,member,extra,nd,actual⟩ := ih seen unique
      let h := seen.idxOf x
      have hit : h < seen.length := List.idxOf_lt_length_of_mem old
      have first : (seen++extra)[h]?=some x := by
        rw [List.getElem?_append_left hit,List.getElem?_eq_getElem hit]
        exact congrArg some (List.getElem_idxOf hit)
      refine ⟨h::r,prepend hit.le (by simpa [if_neg hit.ne] using member),extra,nd,?_⟩
      simp only [List.map_cons,first,actual]
    · have nd : (seen++[x]).Nodup := by
        simpa [List.concat_eq_append] using List.Nodup.concat old unique
      obtain ⟨r,member,extra,total,actual⟩ := ih (seen++[x]) nd
      have cast : (seen++[x])++extra = seen++(x::extra) := by simp
      rw [cast] at total actual
      have first : (seen++(x::extra))[seen.length]?=some x := by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp
      refine ⟨seen.length::r,prepend (Nat.le_refl _) (by simpa using member),
        x::extra,total,?_⟩
      simp only [List.map_cons,first,actual]

theorem normalize {α : Type*} [DecidableEq α] (xs : List α) :
    ∃ r∈words xs.length 0, ∃ names : List α, names.Nodup ∧
      r.map (fun i=>names[i]?)=xs.map some := by
  simpa using normalize_aux xs [] (by simp)

end Erdos132.RestrictedGrowth
#print axioms Erdos132.RestrictedGrowth.normalize

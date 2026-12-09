import SevenSelection
import SevenObserved

/-! The six-clique planner of W633 with a variable support size.
The extra ambient point of a support-twelve geometry is omitted from
the support-column list. It can be restored as the zero column. -/
namespace E19SupportCapacity
open E19Seven

def outsideAt (points : Nat) (core counts : List Nat) :=
  points - (baseSites core counts).length

def promotedAt (points : Nat) (core counts selected : List Nat) :=
  let moved := selected.foldl (fun xs m => (64+m)::xs.erase m) (baseSites core counts)
  (moved ++ List.replicate (outsideAt points core counts) 64).mergeSort (· ≤ ·)

def classColumnsAt (points : Nat) (core counts : List Nat) : List (List Nat) :=
  if (baseSites core counts).length ≤ points ∧ spentCost core counts + 2 ≤ 23 then
    (List.range 6).flatMap fun n =>
      let b := n + outsideAt points core counts
      if 3 ≤ b ∧ b ≤ 5 ∧ spentCost core counts + cost b ≤ 23 then
        (siteChoices (options core counts) 0 n).map (promotedAt points core counts)
      else []
  else []

def sevenColumnsAt (points : Nat) :=
  cores.flatMap fun core =>
    (privateChoices (degrees core)).flatMap (classColumnsAt points core)

/-- At thirteen supported points, the old complete program is definitionally
the specialized new program. -/
theorem recovers_full_support : sevenColumnsAt 13 = E19Seven.sevenColumns := rfl

theorem plan_visited (points : Nat) (core counts selected : List Nat)
    (hc : core ∈ cores) (fits : Fits (degrees core) counts)
    (sites : (baseSites core counts).length ≤ points)
    (costCap : spentCost core counts + 2 ≤ 23)
    (select : selected.Sublist (options core counts))
    (dis : selected.Pairwise (fun a b => a &&& b = 0))
    (lo : 3 ≤ selected.length + outsideAt points core counts)
    (hi : selected.length + outsideAt points core counts ≤ 5)
    (budget : spentCost core counts + cost (selected.length + outsideAt points core counts) ≤ 23) :
    promotedAt points core counts selected ∈ sevenColumnsAt points := by
  apply List.mem_flatMap.mpr
  refine ⟨core,hc,List.mem_flatMap.mpr ⟨counts,private_choices_complete fits,?_⟩⟩
  unfold classColumnsAt
  rw [if_pos ⟨sites,costCap⟩]
  apply List.mem_flatMap.mpr
  refine ⟨selected.length,List.mem_range.mpr (by omega),?_⟩
  rw [if_pos ⟨lo,hi,budget⟩]
  apply List.mem_map.mpr
  exact ⟨selected,site_choices_complete 0 select (by simp) dis,rfl⟩

theorem outside_count (core counts actual : List Nat)
    (recovered : (baseSites core counts).Perm
      ((splitColumns actual).marked ++ (splitColumns actual).unmarked)) :
    outsideAt actual.length core counts = (splitColumns actual).newPoints := by
  unfold outsideAt
  have h := recovered.length_eq
  simp only [List.length_append] at h
  have sizes := split_size actual
  omega

theorem promoted_matches (core counts chosen actual : List Nat)
    (mark : chosen.Perm (splitColumns actual).marked)
    (base : (baseSites core counts).Perm (chosen ++ (splitColumns actual).unmarked))
    (newPoints : outsideAt actual.length core counts = (splitColumns actual).newPoints) :
    (promotedAt actual.length core counts chosen).Perm actual := by
  unfold promotedAt
  apply (List.mergeSort_perm _ _).trans
  rw [newPoints]
  have moved := move_selected chosen _ _ base
  have marked := ((mark.map (64+·)).append_right (splitColumns actual).unmarked)
  have both := (moved.trans marked).append_right (List.replicate (splitColumns actual).newPoints 64)
  apply both.trans
  rw [List.append_assoc]
  exact (split_columns_sound actual).symm

theorem geometry_plan_coverage (core counts actual : List Nat)
    (hc : core ∈ cores) (fits : Fits (degrees core) counts)
    (costCap : spentCost core counts + 2 ≤ 23)
    (allowedDistinct : (options core counts).Nodup)
    (markedDistinct : (splitColumns actual).marked.Nodup)
    (inOptions : ∀ p ∈ (splitColumns actual).marked, p ∈ options core counts)
    (disjoint : ∀ a ∈ (splitColumns actual).marked, ∀ b ∈ (splitColumns actual).marked,
      a ≠ b → a &&& b = 0)
    (base : (baseSites core counts).Perm
      ((splitColumns actual).marked ++ (splitColumns actual).unmarked))
    (lo : 3 ≤ (splitColumns actual).marked.length + (splitColumns actual).newPoints)
    (hi : (splitColumns actual).marked.length + (splitColumns actual).newPoints ≤ 5)
    (budget : spentCost core counts +
      cost ((splitColumns actual).marked.length + (splitColumns actual).newPoints) ≤ 23) :
    ∃ cols ∈ sevenColumnsAt actual.length, cols.Perm actual := by
  let marked := (splitColumns actual).marked
  let choose := normalizeSelection (options core counts) marked
  have perm : choose.Perm marked := normalized_selection _ _ allowedDistinct markedDistinct inOptions
  have nodup : choose.Nodup := allowedDistinct.filter _
  have pairwise : choose.Pairwise (fun a b => a &&& b = 0) := by
    apply nodup.imp_of_mem
    intro a b ha hb ne
    exact disjoint a (perm.mem_iff.mp ha) b (perm.mem_iff.mp hb) ne
  have newPoints := outside_count core counts actual base
  have count := base.length_eq
  simp only [List.length_append] at count
  have total := split_size actual
  have sites : (baseSites core counts).length ≤ actual.length := by omega
  have lengthEq : choose.length + outsideAt actual.length core counts =
      marked.length + (splitColumns actual).newPoints := by rw [perm.length_eq,newPoints]
  refine ⟨promotedAt actual.length core counts choose,?_,?_⟩
  · apply plan_visited actual.length core counts choose hc fits sites costCap List.filter_sublist pairwise
    · rwa [lengthEq]
    · rwa [lengthEq]
    · rwa [lengthEq]
  · exact promoted_matches core counts choose actual perm
      (base.trans (perm.symm.append_right _)) newPoints

#print axioms recovers_full_support
#print axioms plan_visited
#print axioms outside_count
#print axioms promoted_matches
#print axioms geometry_plan_coverage
end E19SupportCapacity

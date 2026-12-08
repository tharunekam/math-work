import ListedEdgeBounds

namespace Erdos132.SixColourFacets.Packed

private abbrev palette : List Nat := [0,1,2,3,4,5]

private theorem colour_lt_six {c : Nat} (h : c ∈ palette) : c < 6 := by
  simp only [palette,List.mem_cons,List.not_mem_nil,or_false] at h
  omega

/-- Reordering the unordered edges preserves the count of rare distance labels. -/
theorem rareEdgeColours_perm {xs ys : List Nat} (n : Nat) (p : xs.Perm ys) :
    rareEdgeColours n xs = rareEdgeColours n ys := by
  unfold rareEdgeColours
  simp only [p.count_eq]

private theorem count_relabel (pi : Nat → Nat)
    (inj : ∀ a < 6, ∀ b < 6, pi a = pi b → a = b) (xs : List Nat)
    (bounded : ∀ a ∈ xs, a < 6) (c : Nat) (hc : c < 6) :
    (xs.map pi).count (pi c) = xs.count c := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := bounded a (by simp)
    have ht := ih (fun v hv => bounded v (by simp [hv]))
    by_cases he : a = c
    · subst c
      simp [ht]
    · have diff : pi a ≠ pi c := fun e => he (inj a ha c hc e)
      simp [he,diff,ht]

/-- A single permutation of the six palette labels preserves rarity. -/
theorem rareEdgeColours_relabel (n : Nat) (xs : List Nat) (pi : Nat → Nat)
    (bounded : ∀ x ∈ xs, x < 6)
    (inj : ∀ a < 6, ∀ b < 6, pi a = pi b → a = b)
    (surj : (palette.map pi).Perm palette) :
    rareEdgeColours n (xs.map pi) = rareEdgeColours n xs := by
  let p := fun c => decide (0 < (xs.map pi).count c ∧ (xs.map pi).count c ≤ n)
  let q := fun c => decide (0 < xs.count c ∧ xs.count c ≤ n)
  change (palette.filter p).length = (palette.filter q).length
  rw [← (surj.filter p).length_eq,List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro x hx
  simp only [Function.comp_apply,p,q,count_relabel pi inj xs bounded x (colour_lt_six hx)]

/-- Relabel vertices and permute all six distance names before matching the catalogue. -/
theorem rareEdgeColours_isomorphic {xs ys : List Nat} (n : Nat) (pi : Nat → Nat)
    (bounded : ∀ x ∈ xs, x < 6)
    (inj : ∀ a < 6, ∀ b < 6, pi a = pi b → a = b)
    (surj : ([0,1,2,3,4,5].map pi).Perm [0,1,2,3,4,5])
    (p : (xs.map pi).Perm ys) :
    rareEdgeColours n xs = rareEdgeColours n ys :=
  (rareEdgeColours_relabel n xs pi bounded inj surj).symm.trans (rareEdgeColours_perm n p)

end Erdos132.SixColourFacets.Packed

#print axioms Erdos132.SixColourFacets.Packed.rareEdgeColours_perm
#print axioms Erdos132.SixColourFacets.Packed.rareEdgeColours_relabel
#print axioms Erdos132.SixColourFacets.Packed.rareEdgeColours_isomorphic

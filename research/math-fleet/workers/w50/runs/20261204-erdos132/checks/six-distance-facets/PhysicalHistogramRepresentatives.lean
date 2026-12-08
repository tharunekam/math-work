import FacetHistogramCatalogue

namespace Erdos132.SixColourFacets.Packed

def edgeHistogram (colors : List Nat) : List Nat :=
  [0,1,2,3,4,5].map (fun c => colors.count c)

private theorem within_palette {c : Nat} (h : c ∈ [0,1,2,3,4,5]) : c < 6 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

private theorem rename_count (p : Nat → Nat)
    (inj : ∀ i < 6, ∀ j < 6, p i = p j → i=j) (xs : List Nat) (bounded : ∀ i ∈ xs, i < 6)
    (j : Nat) (hj : j < 6) : (xs.map p).count (p j) = xs.count j := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi := bounded i (by simp)
    have tail := ih (fun x hx => bounded x (by simp [hx]))
    by_cases eq : i=j
    · subst j; simp [tail]
    · have ne : p i ≠ p j := fun h => eq (inj i hi j hj h)
      simp [tail,eq,ne]

/-- The *full* frequency multiset is preserved by arbitrary edge order and
any global renaming of the six distance colors. -/
theorem histogram_isomorphic (xs ys : List Nat) (p : Nat → Nat)
    (bounded : ∀ i ∈ xs, i < 6) (inj : ∀ i < 6, ∀ j < 6, p i=p j → i=j)
    (onto : ([0,1,2,3,4,5].map p).Perm [0,1,2,3,4,5]) (reorder : (xs.map p).Perm ys) :
    (edgeHistogram xs).Perm (edgeHistogram ys) := by
  let palette : List Nat := [0,1,2,3,4,5]
  have freq : palette.map (fun c => xs.count c) = (palette.map p).map (fun c => ys.count c) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c hc
    exact ((reorder.count_eq (p c)).symm.trans (rename_count p inj xs bounded c (within_palette hc))).symm
  change (palette.map (fun c => xs.count c)).Perm (palette.map (fun c => ys.count c))
  rw [freq]
  exact onto.map _

private theorem table_mem_of_rep {n : Nat} (rows : List (List Nat)) (xs rep : List Nat) (p : Nat → Nat)
    (bound : ∀ i ∈ xs, i < 6) (repBound : ∀ i ∈ rep, i < 8)
    (length : rep.length=n*(n-1)/2)
    (inj : ∀ i < 6, ∀ j < 6, p i=p j → i=j)
    (onto : ([0,1,2,3,4,5].map p).Perm [0,1,2,3,4,5]) (reorder : (xs.map p).Perm rep)
    (represented : ∃ row ∈ rows, row.Perm (sixHistogram n (encode rep))) :
    ∃ row ∈ rows, row.Perm (edgeHistogram xs) := by
  obtain ⟨row,listed,perm⟩ := represented
  rw [sixHistogram_encoded n rep length repBound] at perm
  exact ⟨row,listed,perm.trans (histogram_isomorphic xs rep p bound inj onto reorder).symm⟩

theorem twelve_histogram_of_isomorphic_word (xs rep : List Nat) (p : Nat → Nat)
    (bounded : ∀ i ∈ xs, i < 6) (repBound : ∀ i ∈ rep, i < 8) (length : rep.length = 66)
    (inj : ∀ i < 6, ∀ j < 6, p i=p j → i=j)
    (onto : ([0,1,2,3,4,5].map p).Perm [0,1,2,3,4,5]) (reorder : (xs.map p).Perm rep)
    (listed : encode rep ∈ words12) : ∃ row ∈ spectra12, row.Perm (edgeHistogram xs) :=
  table_mem_of_rep (n:=12) spectra12 xs rep p bounded repBound (by simpa using length)
    inj onto reorder (listed_histogram12 _ listed)

theorem thirteen_histogram_of_isomorphic_word (xs rep : List Nat) (p : Nat → Nat)
    (bounded : ∀ i ∈ xs, i < 6) (repBound : ∀ i ∈ rep, i < 8) (length : rep.length = 78)
    (inj : ∀ i < 6, ∀ j < 6, p i=p j → i=j)
    (onto : ([0,1,2,3,4,5].map p).Perm [0,1,2,3,4,5]) (reorder : (xs.map p).Perm rep)
    (listed : encode rep ∈ words13) : ∃ row ∈ spectra13, row.Perm (edgeHistogram xs) :=
  table_mem_of_rep (n:=13) spectra13 xs rep p bounded repBound (by simpa using length)
    inj onto reorder (listed_histogram13 _ listed)

end Erdos132.SixColourFacets.Packed
#print axioms Erdos132.SixColourFacets.Packed.histogram_isomorphic
#print axioms Erdos132.SixColourFacets.Packed.twelve_histogram_of_isomorphic_word
#print axioms Erdos132.SixColourFacets.Packed.thirteen_histogram_of_isomorphic_word

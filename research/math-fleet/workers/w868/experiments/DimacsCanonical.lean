import W868Draft.DimacsFixed

namespace W868.DimacsPairs

open W868.CriticalBlocks W868.SatProfiles

variable {n : Nat} [NeZero n]

/-- Read the numbered graph assignment as a row matrix. Row comparisons
in the certificate use distinct endpoints, for which this reads adjacency. -/
noncomputable def actualMatrix (G : SimpleGraph (Fin n)) (i j : Nat) : Bool :=
  edgeValue G (edgeNumber n i j)

theorem matrix_edge (w : Supported n) (G : SimpleGraph (Fin n)) (x y : Fin n) (ne : x ≠ y) :
    actualMatrix G x y = true ↔ G.Adj x y := by
  classical
  have forward (u v : Fin n) (uv : u < v) : actualMatrix G u v = true ↔ G.Adj u v := by
    obtain ⟨_,ends⟩ := from_pair w uv v.isLt
    simp [actualMatrix,edgeValue,edgePair,ends]
  by_cases lt : x < y
  · exact forward x y lt
  · have yx : y < x := lt_of_le_of_ne (le_of_not_gt lt) ne.symm
    change edgeValue G (edgeNumber n x y) = true ↔ G.Adj x y
    rw [edgeNumber_comm n x y]
    exact (forward y x yx).trans ⟨fun h => h.symm,fun h => h.symm⟩

theorem canonical_bit (w : Supported n) (G : SimpleGraph (Fin n)) (p : Profile)
    (canonical : ∀ i j : Fin n, i<j → (profileWord p)[i.val]? = (profileWord p)[j.val]? →
      ∀ k : Fin n, k ≠ i → k ≠ j →
        (∀ a < k, a ≠ i → a ≠ j → (G.Adj i a ↔ G.Adj j a)) → G.Adj j k → G.Adj i k)
    (i j k : Fin n) (ij : i<j) (tag : (profileWord p)[i.val]? = (profileWord p)[j.val]?)
    (ki : k≠i) (kj : k≠j)
    (before : ∀ a < k.val, a ≠ i.val → a ≠ j.val → actualMatrix G i a = actualMatrix G j a) :
    actualMatrix G j k = true → actualMatrix G i k = true := by
  intro right
  apply (matrix_edge w G i k ki.symm).mpr
  apply canonical i j ij tag k ki kj _ ((matrix_edge w G j k kj.symm).mp right)
  intro a ak ai aj
  have eq := before a.val ak (fun h => ai (Fin.ext h)) (fun h => aj (Fin.ext h))
  have agree : actualMatrix G i a = true ↔ actualMatrix G j a = true := by rw [eq]
  exact (matrix_edge w G i a ai.symm).symm.trans (agree.trans (matrix_edge w G j a aj.symm))

end W868.DimacsPairs

#print axioms W868.DimacsPairs.matrix_edge
#print axioms W868.DimacsPairs.canonical_bit

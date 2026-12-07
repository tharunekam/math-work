import W868Draft.DirectDegreeLeaf

namespace W868.GraphLeaves

open W868.DimacsPairs W868.CriticalBlocks W868.SatProfiles Std.Sat

/-- A comparison of rows i,j with x<y at position k is impossible in a
canonical graph unless the first preceding difference has x>y. At each
preceding position either x or ¬y suffices as a disjunct. -/
theorem direct_lex_leaf {n : Nat} [NeZero n] (w : Supported n) (G : SimpleGraph (Fin n))
    (p : Profile) (numbering : ∀ (x y : Fin n) b, prescribed p x y = some b →
      (G.Adj x y ↔ b=true))
    (canonical : ∀ i j : Fin n, i<j → (profileWord p)[i.val]? = (profileWord p)[j.val]? →
      ∀ k : Fin n, k≠i → k≠j → (∀ t < k, t≠i → t≠j → (G.Adj i t ↔ G.Adj j t)) →
      G.Adj j k → G.Adj i k)
    (i j k : Fin n) (c : Clause)
    (cert : i < j ∧ (profileWord p)[i.val]? = (profileWord p)[j.val]? ∧ k≠i ∧ k≠j ∧
      (edgeNumber n i k,true) ∈ c ∧ (edgeNumber n j k,false) ∈ c ∧
      ∀ t < k, t≠i → t≠j → (∃ b : Bool, prescribed p i t = some b ∧ prescribed p j t = some b) ∨
        (edgeNumber n i t,true) ∈ c ∨ (edgeNumber n j t,false) ∈ c) :
    CNF.Clause.eval (edgeValue G) c = true := by
  classical
  obtain ⟨ij,tag,ki,kj,positive,negative,earlier⟩ := cert
  by_contra bad
  have noLit (x y : Fin n) (ne : x≠y) (h : (edgeNumber n x y,true) ∈ c) : ¬G.Adj x y := by
    intro adj
    have val := (matrix_edge w G x y ne).mpr adj
    apply bad
    exact List.any_eq_true.mpr ⟨(_,true),h,by simpa [actualMatrix] using val⟩
  have yesLit (x y : Fin n) (ne : x≠y) (h : (edgeNumber n x y,false) ∈ c) : G.Adj x y := by
    apply (matrix_edge w G x y ne).mp
    cases eq : actualMatrix G x y with
    | true => rfl
    | false =>
      exfalso
      apply bad
      change edgeValue G (edgeNumber n x y) = false at eq
      exact List.any_eq_true.mpr ⟨(_,false),h,by simp [eq]⟩
  have noK := noLit i k ki.symm positive
  have yesK := yesLit j k kj.symm negative
  let D := Finset.univ.filter fun t : Fin n => t ≤ k ∧ t≠i ∧ t≠j ∧ ¬(G.Adj i t ↔ G.Adj j t)
  have inD (t : Fin n) : t ∈ D ↔ t ≤ k ∧ t≠i ∧ t≠j ∧ ¬(G.Adj i t ↔ G.Adj j t) := by simp [D]
  have member := (inD k).mpr ⟨le_rfl,ki,kj,fun h => noK (h.mpr yesK)⟩
  let nonempty : D.Nonempty := ⟨k,member⟩
  let z := D.min' nonempty
  obtain ⟨zk,zi,zj,diff⟩ := (inD z).mp (Finset.min'_mem D nonempty)
  have before (t : Fin n) (tz : t<z) (ti : t≠i) (tj : t≠j) : G.Adj i t ↔ G.Adj j t := by
    by_contra nope
    have mem := (inD t).mpr ⟨tz.le.trans zk,ti,tj,nope⟩
    exact (not_le_of_gt tz) (Finset.min'_le D t mem)
  have right_no : ¬G.Adj j z := fun h => diff ⟨fun _ => h,fun _ => canonical i j ij tag z zi zj before h⟩
  have left_yes : G.Adj i z := by
    by_contra no
    exact diff ⟨fun h => (no h).elim,fun h => (right_no h).elim⟩
  have lt : z<k := lt_of_le_of_ne zk (fun eq => noK (eq ▸ left_yes))
  rcases earlier z lt zi zj with ⟨b,fi,fj⟩ | first | second
  · exact right_no ((numbering _ _ b fj).mpr ((numbering _ _ b fi).mp left_yes))
  · exact noLit i z zi.symm first left_yes
  · exact right_no (yesLit j z zj.symm second)

end W868.GraphLeaves

#print axioms W868.GraphLeaves.direct_lex_leaf

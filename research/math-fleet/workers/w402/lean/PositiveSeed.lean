import LocalDegree

namespace W402

open SimpleGraph

/-- A finite checked search starting from any prescribed positive marked subgraph. -/
theorem positive_search_conclude {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d order bound total root : ℕ} {edges : EdgeList} (distance : G.dist a b = d)
    (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (seed : ∃ xs, Placement G a b xs order edges) (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness)
    (labels : List ℕ) (within : root < total)
    (start : checkedCopy order edges (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨xs,placed⟩ := seed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  apply guarded_row_sound G floor ordinary cap db _ total _ verified none root within ys ready
  intro i j k E zs state pass
  cases thing : advice i j with
  | full m c u v w z =>
    rw [thing] at pass
    exact full_neighbor_impossible G state near pass
  | ordinary w =>
    rw [thing] at pass
    cases w with
    | none => simp [localOK,metricOK] at pass
    | route route => exact route_guard_sound state distance.ge route pass
    | crowd m u v w => exact crowded_mark_impossible G state atA atB pass

/-- A degree deficit can be settled by the positive extensions inside the named
vertices and by the single extension using a new vertex. -/
theorem extend_positive_seed {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {n i bound : ℕ} {E : EdgeList}
    (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (cap : Fintype.card V ≤ bound) (seed : ∃ xs, Placement G a b xs n E)
    (inside : i < n) (seen : List ℕ) (few : seen.length < required i)
    (old : ∀ j < n, j ≠ i → j ∉ seen → (∃ zs, Placement G a b zs n ((i,j)::E)) → Dyadic G)
    (fresh : n < bound → (∃ zs, Placement G a b zs (n+1) ((i,n)::E)) → Dyadic G) : Dyadic G := by
  by_contra none
  obtain ⟨xs,placed⟩ := seed
  apply resolve_row G floor ordinary cap placed inside seen few
  · intro j hj distinct absent expanded
    exact none (old j hj distinct absent ⟨xs,expanded⟩)
  · intro room ys expanded
    exact none (fresh room ⟨ys,expanded⟩)

end W402

import W390SingleFour

/-! A tetrahedron-free three-graph with exactly one single-edge four-set and
optimal repair cost two. The finite certificates use the registered hypergraph
operations on `Fin 6`. -/

namespace W390SixVertexObstruction

abbrev Vertex := Fin 6
abbrev Graph := Finset (Finset Vertex)

def triple (a b c : Vertex) : Finset Vertex := {a, b, c}
def quartet (a b c d : Vertex) : Finset Vertex := {a, b, c, d}

def witness : Graph :=
  {triple 0 1 2, triple 0 1 3, triple 0 2 4, triple 1 2 4,
   triple 0 3 4, triple 1 3 4, triple 2 3 4, triple 0 1 5,
   triple 1 2 5, triple 1 3 5, triple 2 3 5, triple 0 4 5}

def exceptional : Finset Vertex := quartet 0 2 3 5

def repair : Graph := (witness.erase (triple 2 3 4)).erase (triple 2 3 5)

def toggle (G : Graph) (e : Finset Vertex) : Graph :=
  if e ∈ G then G.erase e else insert e G

def clean (G : Graph) : Prop :=
  ¬ G.ContainsCompleteHypergraph 3 4 ∧
    ∀ S : Finset Vertex, S.card = 4 → (G.hypergraphInduce S).card ≠ 1

private def triples : Graph := Finset.univ.powersetCard 3
private def completeFours (G : Graph) : Graph :=
  (Finset.univ.powersetCard 4).filter (fun S => S.powersetCard 3 ⊆ G)

private theorem free_of_empty {G : Graph} (h : completeFours G = ∅) :
    ¬ G.ContainsCompleteHypergraph 3 4 := by
  rintro ⟨S, hS, hfull⟩
  have hm : S ∈ completeFours G :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, hfull⟩
  rw [h] at hm
  exact Finset.notMem_empty _ hm

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem witness_card : witness.card = 12 := by decide +kernel

theorem witness_uniform : witness ⊆ Finset.univ.powersetCard 3 := by decide +kernel

theorem witness_free : ¬ witness.ContainsCompleteHypergraph 3 4 :=
  free_of_empty (by decide +kernel)

theorem witness_singleFour : W390.singleFour witness = {exceptional} := by decide +kernel

theorem witness_not_clean : ¬ clean witness := by
  have hm : exceptional ∈ W390.singleFour witness := by
    rw [witness_singleFour]
    exact Finset.mem_singleton_self _
  obtain ⟨hs, hone⟩ := W390.mem_singleFour.mp hm
  exact fun h => h.2 exceptional hs hone

theorem repair_uniform : repair ⊆ Finset.univ.powersetCard 3 := by decide +kernel

theorem repair_clean : clean repair := by
  refine ⟨free_of_empty (by decide +kernel), ?_⟩
  have empty : W390.singleFour repair = ∅ := by decide +kernel
  intro S hs hone
  have hm : S ∈ W390.singleFour repair := W390.mem_singleFour.mpr ⟨hs, hone⟩
  rw [empty] at hm
  exact Finset.notMem_empty _ hm

theorem repair_cost : (witness \ repair).card + (repair \ witness).card = 2 := by
  decide +kernel

/-- Flipping one of the four inner triples creates an obstruction on a new
quartet. Every other flip leaves the original obstruction in place. -/
def obstruction (e : Finset Vertex) : Finset Vertex :=
  if e = triple 0 2 3 then quartet 0 2 3 4 else
  if e = triple 0 2 5 then quartet 0 1 2 5 else
  if e = triple 0 3 5 then quartet 0 1 3 5 else
  if e = triple 2 3 5 then quartet 2 3 4 5 else exceptional

private def certifiedEdits : Graph :=
  triples.filter (fun e =>
    (obstruction e).card = 4 ∧
      (((toggle witness e).hypergraphInduce (obstruction e)).card = 1 ∨
        (obstruction e).powersetCard 3 ⊆ toggle witness e))

private theorem all_edits_certified : triples ⊆ certifiedEdits := by decide +kernel

theorem no_single_edit (e : Finset Vertex) (he : e.card = 3) : ¬ clean (toggle witness e) := by
  have hm : e ∈ certifiedEdits :=
    all_edits_certified (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he⟩)
  obtain ⟨_, hs, hbad⟩ := Finset.mem_filter.mp hm
  rintro ⟨hfree, hsingle⟩
  rcases hbad with hone | hfull
  · exact hsingle (obstruction e) hs hone
  · exact hfree ⟨obstruction e, hs, hfull⟩

/-- Each new obstruction uses exactly the flipped inner triple from the
exceptional quartet. This is the support identity needed for unequal blowups. -/
theorem obstruction_inter_exceptional (e : Finset Vertex) (he : e ∈ exceptional.powersetCard 3) :
    obstruction e ∩ exceptional = e := by
  have cert : exceptional.powersetCard 3 ⊆
      (exceptional.powersetCard 3).filter (fun t => obstruction t ∩ exceptional = t) := by
    decide +kernel
  exact (Finset.mem_filter.mp (cert he)).2

end W390SixVertexObstruction

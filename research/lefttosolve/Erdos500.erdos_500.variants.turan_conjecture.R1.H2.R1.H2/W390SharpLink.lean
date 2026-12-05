import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! A clean three-uniform hypergraph with an eight-row link shattering three columns. -/

namespace W390SharpLink

abbrev Vertex := Fin 8
abbrev Graph := Finset (Finset Vertex)

def triple (a b c : Vertex) : Finset Vertex := {a, b, c}

def witness : Graph :=
  {triple 0 1 2, triple 0 1 4, triple 0 1 6, triple 0 2 5, triple 0 2 7, triple 0 3 4,
   triple 0 3 5, triple 0 3 6, triple 0 3 7, triple 0 4 7, triple 0 5 6, triple 0 5 7,
   triple 0 6 7, triple 1 2 3, triple 1 2 5, triple 1 2 7, triple 1 3 4, triple 1 3 5,
   triple 1 3 6, triple 1 3 7, triple 1 4 5, triple 1 5 6, triple 1 5 7, triple 1 6 7,
   triple 2 3 4, triple 2 3 6, triple 2 4 5, triple 2 4 7, triple 2 5 6, triple 2 6 7,
   triple 3 4 6, triple 4 5 6, triple 4 6 7}

def columns : Finset Vertex := {6, 5, 3}

def edgeCount (G : Graph) (S : Finset Vertex) : ℕ :=
  (G.filter (fun t => t ⊆ S)).card

def linkTrace (G : Graph) (p r : Vertex) (C : Finset Vertex) : Finset Vertex :=
  C.filter (fun x => triple p r x ∈ G)

def quartetCount (k : ℕ) : ℕ :=
  (((Finset.univ : Finset Vertex).powersetCard 4).filter (fun S => edgeCount witness S = k)).card

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem uniform : witness ⊆ (Finset.univ : Finset Vertex).powersetCard 3 := by decide +kernel

theorem witness_card : witness.card = 33 := by decide +kernel

theorem quartet_histogram :
    [quartetCount 0, quartetCount 1, quartetCount 2, quartetCount 3, quartetCount 4] =
      [5, 0, 30, 35, 0] := by decide +kernel

theorem clean_four (S : Finset Vertex) (hS : S.card = 4) :
    edgeCount witness S = 0 ∨ edgeCount witness S = 2 ∨ edgeCount witness S = 3 := by
  have table : ∀ T ∈ (Finset.univ : Finset Vertex).powersetCard 4,
      edgeCount witness T = 0 ∨ edgeCount witness T = 2 ∨ edgeCount witness T = 3 := by decide +kernel
  exact table S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩)

theorem row_code : ∀ r : Vertex,
    (if 6 ∈ linkTrace witness 0 r columns then 1 else 0) +
    (if 5 ∈ linkTrace witness 0 r columns then 2 else 0) +
    (if 3 ∈ linkTrace witness 0 r columns then 4 else 0) = r.val := by decide +kernel

theorem trace_family :
    (Finset.univ : Finset Vertex).image (fun r => linkTrace witness 0 r columns) =
      columns.powerset := by decide +kernel

theorem sharp_lower_example :
    ∃ (G : Graph) (p : Vertex) (C : Finset Vertex),
      G ⊆ (Finset.univ : Finset Vertex).powersetCard 3 ∧ G.card = 33 ∧
      C.card = 3 ∧ p ∉ C ∧
      (∀ S : Finset Vertex, S.card = 4 → edgeCount G S = 0 ∨ edgeCount G S = 2 ∨ edgeCount G S = 3) ∧
      ∀ T ⊆ C, ∃ r : Vertex, linkTrace G p r C = T := by
  refine ⟨witness, 0, columns, uniform, witness_card, by decide +kernel, by decide +kernel,
    clean_four, ?_⟩
  intro T hT
  have member : T ∈ (Finset.univ : Finset Vertex).image (fun r => linkTrace witness 0 r columns) := by
    rw [trace_family]
    exact Finset.mem_powerset.mpr hT
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp member
  exact ⟨r, hr⟩

end W390SharpLink

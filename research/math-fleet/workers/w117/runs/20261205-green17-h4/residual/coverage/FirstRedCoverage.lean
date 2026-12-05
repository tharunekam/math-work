import ResidualCases

namespace Green17Bridge

/-- The ordered guards for the first red cell in a list of candidates. -/
def firstRedCubes : List Nat → List (List (Literal Nat))
  | [] => []
  | a :: cells => [(a, true)] :: (firstRedCubes cells).map (fun cube => (a, false) :: cube)

theorem firstRedCubes_cover (f : Nat → Bool) (cells : List Nat)
    (hs : ∃ a ∈ cells, f a = true) : ∃ cube ∈ firstRedCubes cells, MatchesCube f cube := by
  induction cells with
  | nil => simpa using hs
  | cons a cells ih =>
    cases ha : f a with
    | true =>
      refine ⟨[(a, true)], by simp [firstRedCubes], ?_⟩
      intro l hl
      have he : l = (a, true) := by simpa using hl
      subst l
      exact ha
    | false =>
      obtain ⟨x, hx, hfx⟩ := hs
      have hx' : x ∈ cells := by
        rcases List.mem_cons.mp hx with he | ht
        · subst x
          simp [ha] at hfx
        · exact ht
      obtain ⟨cube, hm, hc⟩ := ih ⟨x, hx', hfx⟩
      refine ⟨(a, false) :: cube, ?_, ?_⟩
      · apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨cube, hm, rfl⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | ht
        · exact ha
        · exact hc l ht

/-- Any matching enumerated guard is the first-red decision made by this assignment. -/
def firstRedSelection (f : Nat → Bool) : List Nat → Option (List (Literal Nat))
  | [] => none
  | a :: cells => if f a then some [(a, true)]
    else (firstRedSelection f cells).map (fun cube => (a, false) :: cube)

theorem firstRedSelection_of_matches (f : Nat → Bool) (cells : List Nat)
    (cube : List (Literal Nat)) (hm : cube ∈ firstRedCubes cells) (hc : MatchesCube f cube) :
    firstRedSelection f cells = some cube := by
  induction cells generalizing cube with
  | nil => simp [firstRedCubes] at hm
  | cons a cells ih =>
    rcases List.mem_cons.mp hm with he | ht
    · subst cube
      have ha : f a = true := hc (a, true) (by simp)
      simp [firstRedSelection, ha]
    · obtain ⟨tail, hmem, he⟩ := List.mem_map.mp ht
      subst cube
      have ha : f a = false := hc (a, false) (by simp)
      have htail : MatchesCube f tail := fun l hl => hc l (List.mem_cons_of_mem _ hl)
      simp [firstRedSelection, ha, ih tail hmem htail]

theorem firstRedCubes_unique (f : Nat → Bool) (cells : List Nat) (c d : List (Literal Nat))
    (hcm : c ∈ firstRedCubes cells) (hc : MatchesCube f c)
    (hdm : d ∈ firstRedCubes cells) (hd : MatchesCube f d) : c = d :=
  Option.some.inj ((firstRedSelection_of_matches f cells c hcm hc).symm.trans
    (firstRedSelection_of_matches f cells d hdm hd))

def endpointCells : List Nat := (List.range 15).map (fun j => 261 + j)

def endpointCubes : List (List (Literal Nat)) := firstRedCubes endpointCells

theorem endpointCubes_count : endpointCubes.length = 15 := by decide

theorem endpointCubes_cover (f : Nat → Bool) (hs : counterexampleCNF.eval f = true) :
    ∃ cube ∈ endpointCubes, MatchesCube f cube := by
  apply firstRedCubes_cover
  have hm : witnessClause ∈ counterexampleCNF.clauses := by simp [counterexampleCNF]
  have h := (Array.all_eq_true_iff_forall_mem.mp hs) witnessClause hm
  obtain ⟨lit, hl, hv⟩ := List.any_eq_true.mp h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
  exact ⟨261 + j, List.mem_map.mpr ⟨j, hj, rfl⟩, beq_iff_eq.mp hv⟩

theorem unsat_of_endpoint_cases
    (closed : ∀ cube ∈ endpointCubes, (restrictCube counterexampleCNF cube).Unsat) :
    counterexampleCNF.Unsat :=
  unsat_of_residual_cover _ _ endpointCubes_cover closed

end Green17Bridge

#print axioms Green17Bridge.firstRedCubes_unique
#print axioms Green17Bridge.endpointCubes_cover
#print axioms Green17Bridge.unsat_of_endpoint_cases

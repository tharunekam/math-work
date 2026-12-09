import FittingDeficit

namespace RamseyGluing

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The list selects ordered bad pairs from S. Each step consumes both
endpoints before the next choice. T is exactly the set left at the end. -/
inductive ErrorMatching (bad : V → V → Prop) :
    Finset V → List (V × V) → Finset V → Prop
  | nil (S : Finset V) : ErrorMatching bad S [] S
  | cons {S T : Finset V} {x y : V} {ps : List (V × V)}
      (hx : x ∈ S) (hy : y ∈ S) (different : x ≠ y) (wrong : bad x y)
      (rest : ErrorMatching bad ((S.erase x).erase y) ps T) :
      ErrorMatching bad S ((x,y)::ps) T

/-- Every finite directed error relation has a matching whose unmatched vertices
are error-free off the diagonal. An unordered error may be chosen in either
direction in which it occurs. -/
theorem exists_error_matching (bad : V → V → Prop) (S : Finset V) :
    ∃ (ps : List (V × V)) (T : Finset V), ErrorMatching bad S ps T ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ bad x y) ∧
      S.card = T.card + 2 * ps.length := by
  classical
  by_cases edge : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ bad x y
  · obtain ⟨x,hx,y,hy,different,wrong⟩ := edge
    have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨different.symm, hy⟩
    have h₁ := Finset.card_erase_of_mem hx
    have h₂ := Finset.card_erase_of_mem hy'
    have p₁ := Finset.card_pos.mpr ⟨x,hx⟩
    have p₂ := Finset.card_pos.mpr ⟨y,hy'⟩
    have smaller : ((S.erase x).erase y).card < S.card := by omega
    obtain ⟨ps,T,rest,clean,size⟩ := exists_error_matching bad ((S.erase x).erase y)
    refine ⟨(x,y)::ps,T,.cons hx hy different wrong rest,clean,?_⟩
    simp only [List.length_cons]
    omega
  · exact ⟨[],S,.nil S,fun x hx y hy ne wrong => edge ⟨x,hx,y,hy,ne,wrong⟩,by simp⟩
termination_by S.card
decreasing_by exact smaller

variable {F : Type*} [Field F] [Fintype V]

/-- In a critical graph every matrix of bounded rank has many pairwise
vertex-disjoint off-diagonal errors. Both inequalities count the same
matching, even for a nonsymmetric matrix with arbitrary diagonal. -/
theorem fitting_disjoint_errors (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t r : ℕ) (red : G.CliqueFree s) (blue : Gᶜ.CliqueFree t)
    (critical : Fintype.card V + 1 = classicalRamsey s t)
    (M : Matrix V V F) (rankBound : M.rank ≤ r) :
    ∃ (ps : List (V × V)) (T : Finset V),
      ErrorMatching (fun x y => M x y ≠ if G.Adj x y then 1 else 0) Finset.univ ps T ∧
      classicalRamsey (s-(r+1)) (t-r) - 1 ≤ 2 * ps.length ∧
      ((r : F) ≠ 0 → classicalRamsey (s-r) (t-r) - 1 ≤ 2 * ps.length) := by
  classical
  obtain ⟨ps,T,matching,clean,size⟩ := exists_error_matching
    (fun x y => M x y ≠ if G.Adj x y then 1 else 0) Finset.univ
  have fit : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → M x y = if G.Adj x y then 1 else 0 :=
    fun x hx y hy ne => not_not.mp (clean x hx y hy ne)
  obtain ⟨weak,strong⟩ := fitting_error_cover G s t r red blue critical M rankBound T fit
  simp only [Finset.card_univ] at size
  have cover : Fintype.card V - T.card = 2 * ps.length := by omega
  refine ⟨ps,T,matching,?_,?_⟩
  · simpa only [cover] using weak
  · intro h
    simpa only [cover] using strong h

#print axioms exists_error_matching
#print axioms fitting_disjoint_errors

end RamseyGluing

import lemmas.SunBaseNineMinimum
import lemmas.SunBaseNineCrt
import lemmas.SunBaseNineCoverCoprime

/-! Arbitrarily large represented integers of residue seven whose minimum
second restricted root is exactly 3125. All 44 source rows, their chosen
prime powers, the coordinate budget, and the finite blockers are fixed. -/
namespace SunBaseNine.Family

open CoverBudget SunChannel3125 PrimitiveSelector

private noncomputable def constraint (z : Index) : Nat × Nat :=
  (entryModulus z, MovingCover.target z.1 z.2)

noncomputable def constraints (E : Nat) : List (Nat × Nat) :=
  (M,C) :: (121,62500+9^4+11) :: (indices E).map constraint

theorem constraint_moduli (E : Nat) :
    ((constraints E).map Prod.fst) = moduli E := by
  simp only [constraints,moduli,List.map_cons,List.map_map]
  rfl

private theorem same_power (r : ActiveRow) (i : Nat) :
    entryModulus (r,i) = MovingCover.modulus r i := by
  cases i <;> rfl

private theorem local_coordinates (r : ActiveRow) (i : Nat) :
    ∃ x y : Int, (entryModulus (r,i) : Int) ∣
      (MovingCover.target r i : Int)-((T : Int)+x^2+y^2) := by
  let a := MovingCover.parameters r
  have h4 := a.inert i
  have odd : a.vertex i % 2 = 1 := by omega
  rw [same_power]
  exact prime_power_target_roots (a.prime i) odd (MovingCover.target_unit r i) (2*a.level i+1)

private theorem all_positive (E : Nat) {c : Nat × Nat} (hc : c ∈ constraints E) : 0<c.1 := by
  simp only [constraints,List.mem_cons,List.mem_map] at hc
  rcases hc with rfl | rfl | ⟨⟨r,i⟩,_,rfl⟩
  · decide
  · decide
  · change 0<entryModulus (r,i)
    rw [same_power]
    exact Nat.pow_pos (Nat.lt_trans (by decide) ((MovingCover.parameters r).prime i).1)

private theorem all_local (E : Nat) {c : Nat × Nat} (hc : c ∈ constraints E) :
    ∃ x y : Int, (c.1 : Int) ∣ (c.2 : Int)-((T : Int)+x^2+y^2) := by
  simp only [constraints,List.mem_cons,List.mem_map] at hc
  rcases hc with rfl | rfl | ⟨⟨r,i⟩,_,rfl⟩
  · exact ⟨(X0 : Int),(Y0 : Int),by decide⟩
  · exact ⟨0,12,by decide⟩
  · exact local_coordinates r i

/-- All the actual congruences and their cutoffs are realized at once. -/
theorem eventual_controls :
    ∃ E₀ : Nat, ∀ E ≥ E₀,
      (∀ r : ActiveRow, Budget.Stops (rowChain r) E (Budget.cutoff (rowChain r) E)) ∧
      ∃ x y : Nat, 4^E ≤ T+x^2+y^2 ∧ T+x^2+y^2 < 9^E ∧
        ∀ c ∈ constraints E, (T+x^2+y^2)%c.1=c.2%c.1 := by
  obtain ⟨start,ready⟩ := actual_cutoffs_budget 1
  refine ⟨max start 12, ?_⟩
  intro E large
  have h := ready E (Nat.le_trans (Nat.le_max_left ..) large)
  have twelve := Nat.le_trans (Nat.le_max_right ..) large
  have size : (((constraints E).map Prod.fst).prod)<2^E := by
    rw [constraint_moduli,moduli_product]
    simpa only [Nat.pow_one] using h.2
  have atOffset : T ≤ 4^E :=
    Nat.le_trans (by decide : T≤4^12) (Nat.pow_le_pow_right (by decide) twelve)
  obtain ⟨x,y,_,_,_,lo,hi,all⟩ := realize_targets (T:=T) (E:=E) (constraints E)
    (fun c hc => all_positive E hc)
    (by rw [constraint_moduli]; exact moduli_pairwise E)
    (fun c hc => all_local E hc) size (by omega) atOffset
  exact ⟨h.1,x,y,lo,hi,all⟩

theorem least_from_constraints (E x y : Nat) (hi : T+x^2+y^2 < 9^E)
    (stops : ∀ r : ActiveRow, Budget.Stops (rowChain r) E (Budget.cutoff (rowChain r) E))
    (all : ∀ c ∈ constraints E, (T+x^2+y^2)%c.1=c.2%c.1) :
    (T+x^2+y^2)%8=7 ∧ IsLeastSecond (T+x^2+y^2) 3125 := by
  have base := all (M,C) (by simp [constraints])
  have fixed := all (121,62500+9^4+11) (by simp [constraints])
  apply Minimum.of_coordinates E x y hi base fixed stops
  intro r i bound
  have mem : (r,i) ∈ indices E := by
    apply List.mem_flatMap.mpr
    exact ⟨r,List.mem_attach ..,List.mem_map.mpr ⟨i,List.mem_range.mpr bound,rfl⟩⟩
  have chosen := all (constraint (r,i))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(r,i),mem,rfl⟩)))
  change _ % entryModulus (r,i) = _ % entryModulus (r,i) at chosen
  simpa only [constraint,same_power] using chosen

/-- For every sufficiently large E there is a witness in the explicit
exponential interval, with first root 1 and least second root 3125. -/
theorem every_large_cutoff :
    ∃ E₀ : Nat, ∀ E ≥ E₀, ∃ x y : Nat,
      4^E ≤ T+x^2+y^2 ∧ T+x^2+y^2 < 9^E ∧
      (T+x^2+y^2)%8=7 ∧ IsLeastSecond (T+x^2+y^2) 3125 := by
  obtain ⟨E₀,h⟩ := eventual_controls
  refine ⟨E₀, ?_⟩
  intro E large
  obtain ⟨stops,x,y,lo,hi,all⟩ := h E large
  exact ⟨x,y,lo,hi,least_from_constraints E x y hi stops all⟩

/-- The minimum 3125 occurs at arbitrarily large represented inputs. -/
theorem unbounded_minimum_3125 (K : Nat) :
    ∃ n : Nat, K<n ∧ n%8=7 ∧ IsLeastSecond n 3125 := by
  obtain ⟨start,h⟩ := every_large_cutoff
  let E := max start (K+1)
  obtain ⟨x,y,lo,_,seven,minimum⟩ := h E (Nat.le_max_left ..)
  have grows (j : Nat) : j < 4^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; omega
  have ke : K+1 ≤ E := Nat.le_max_right ..
  exact ⟨T+x^2+y^2,by have := grows E; omega,seven,minimum⟩

#print axioms every_large_cutoff
#print axioms unbounded_minimum_3125
end SunBaseNine.Family

import W40Prefix
namespace W386Ideals
open W40Coloring
noncomputable def cup (h : Coloring) (a b : Point) : Nat := by
  classical
  exact if Prefix4 h a b true then 4 else if Prefix3 h a b true then 3 else 2
noncomputable def cap (h : Coloring) (a b : Point) : Nat := by
  classical
  exact if Prefix5 h a b false then 5 else if Prefix4 h a b false then 4 else if Prefix3 h a b false then 3 else 2

theorem cup_step {h : Coloring} (hn : ¬ Outcome h) {a b c : Point}
    (hab : a < b) (hbc : b < c) (hc : h a b c = true) : cup h a b < cup h b c := by
  classical
  have h4 : ¬ Prefix4 h a b true := fun p => true5_forbidden hn hab hbc p hc
  have s3 := prefix3_intro hab hbc hc
  by_cases h3 : Prefix3 h a b true
  · have s4 := prefix4_extend hab hbc h3 hc
    simp [cup, h4, h3, s4]
  · by_cases s4 : Prefix4 h b c true <;> simp [cup, h4, h3, s4, s3]

theorem cap_step {h : Coloring} (hn : ¬ Outcome h) {a b c : Point}
    (hab : a < b) (hbc : b < c) (hc : h a b c = false) : cap h a b < cap h b c := by
  classical
  have h5 : ¬ Prefix5 h a b false := fun p => false6_forbidden hn hab hbc p hc
  have s3 := prefix3_intro hab hbc hc
  by_cases h4 : Prefix4 h a b false
  · have s5 := prefix5_extend hab hbc h4 hc
    simp [cap, h5, h4, s5]
  · by_cases h3 : Prefix3 h a b false
    · have s4 := prefix4_extend hab hbc h3 hc
      by_cases s5 : Prefix5 h b c false <;> simp [cap, h5, h4, h3, s5, s4]
    · by_cases s5 : Prefix5 h b c false <;> by_cases s4 : Prefix4 h b c false <;>
        simp [cap, h5, h4, h3, s5, s4, s3]

def ideal (h : Coloring) (i : Point) (r s : Nat) : Prop :=
  ∃ x, x < i ∧ r ≤ cup h x i ∧ s ≤ cap h x i

theorem incoming {h : Coloring} {i j : Point} (hij : i < j) :
    ideal h j (cup h i j) (cap h i j) := ⟨i, hij, Nat.le_refl _, Nat.le_refl _⟩

theorem outgoing {h : Coloring} (hn : ¬ Outcome h) {i j : Point} (hij : i < j)
    {r s : Nat} (hi : ideal h i r s) : r < cup h i j ∨ s < cap h i j := by
  obtain ⟨x,hxi,hr,hs⟩ := hi
  cases hc : h x i j with
  | true => exact Or.inl (Nat.lt_of_le_of_lt hr (cup_step hn hxi hij hc))
  | false => exact Or.inr (Nat.lt_of_le_of_lt hs (cap_step hn hxi hij hc))

theorem separated {h : Coloring} (hn : ¬ Outcome h) {i j : Point} (hij : i < j) :
    ∃ r s, ideal h j r s ∧ ¬ ideal h i r s := by
  refine ⟨cup h i j, cap h i j, incoming hij, ?_⟩
  intro hi
  rcases outgoing hn hij hi with q | q <;> exact (Nat.lt_irrefl _) q
theorem cup_bounds (h : Coloring) (i j : Point) : 2 ≤ cup h i j ∧ cup h i j ≤ 4 := by
  classical
  unfold cup
  split <;> first | decide | (split <;> decide)

theorem cap_bounds (h : Coloring) (i j : Point) : 2 ≤ cap h i j ∧ cap h i j ≤ 5 := by
  classical
  unfold cap
  split <;> first | decide | (split <;> first | decide | (split <;> decide))

theorem downclosed {h : Coloring} {i : Point} {r s r' s' : Nat}
    (hi : ideal h i r s) (hr : r' ≤ r) (hs : s' ≤ s) : ideal h i r' s' := by
  obtain ⟨a,ha,ar,as⟩ := hi
  exact ⟨a,ha,Nat.le_trans hr ar,Nat.le_trans hs as⟩

theorem separated_grid {h : Coloring} (hn : ¬ Outcome h) {i j : Point} (hij : i < j) :
    ∃ r : Fin 3, ∃ s : Fin 4, ideal h j (r.val+2) (s.val+2) ∧ ¬ ideal h i (r.val+2) (s.val+2) := by
  obtain ⟨cl,cu⟩ := cup_bounds h i j
  obtain ⟨dl,du⟩ := cap_bounds h i j
  let r : Fin 3 := ⟨cup h i j - 2, by omega⟩
  let s : Fin 4 := ⟨cap h i j - 2, by omega⟩
  have hr : r.val+2 = cup h i j := by dsimp [r]; omega
  have hs : s.val+2 = cap h i j := by dsimp [s]; omega
  refine ⟨r,s,?_⟩
  rw [hr,hs]
  exact ⟨incoming hij, fun hi => (outgoing hn hij hi).elim (Nat.lt_irrefl _) (Nat.lt_irrefl _)⟩

def columnDiagrams := (List.range 5).flatMap fun a =>
  (List.range (a+1)).flatMap fun b => (List.range (b+1)).map fun c => (a,b,c)

theorem number_of_diagrams : columnDiagrams.length = 35 := by decide +kernel

end W386Ideals
#print axioms W386Ideals.separated

#print axioms W386Ideals.separated_grid

import FleetHelpers.Tripartite

namespace FleetHelpers.CyclicThree

variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]

/-- Exclude monochromatic triples and triples with two occurrences of a color
and one occurrence of its successor. -/
def Valid (s : C → C) (a b c : C) : Prop :=
  ¬ ((a = b ∧ c = a) ∨ (a = b ∧ c = s a) ∨
    (a = c ∧ b = s a) ∨ (b = c ∧ a = s b))

omit [Fintype C] [DecidableEq C] in
private theorem permutations (s : C → C) (a b c : C) (h : Valid s a b c) :
    Valid s a c b ∧ Valid s b a c ∧ Valid s b c a ∧ Valid s c a b ∧ Valid s c b a := by
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c <;>
    simp_all [Valid, eq_comm]

noncomputable def edges (s : C → C) (χ : V → C) : Finset (Finset V) := by
  classical
  exact (Finset.univ.powersetCard 3).filter fun e =>
    ∀ a ∈ e, ∀ b ∈ e, ∀ c ∈ e, a ≠ b → a ≠ c → b ≠ c → Valid s (χ a) (χ b) (χ c)

omit [Fintype C] [DecidableEq C] in
theorem triple_mem (s : C → C) (χ : V → C) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a,b,c} : Finset V) ∈ edges s χ ↔ Valid s (χ a) (χ b) (χ c) := by
  classical
  constructor
  · intro he
    exact (Finset.mem_filter.mp he).2 a (by simp) b (by simp) c (by simp) hab hac hbc
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩⟩,?_⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := permutations s _ _ _ h
    intro i hi j hj k hk hij hik hjk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj hk
    grind

omit [Fintype C] [DecidableEq C] in
theorem uniform (s : C → C) (χ : V → C) : (edges s χ).IsUniform 3 := by
  classical
  intro e he
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- A color used twice in a clique is used exactly twice and its successor is
absent. The number of vertices in any such clique is at most the number of colors. -/
theorem clique_free (s : Equiv.Perm C) (fixed : ∀ i, s i ≠ i) (χ : V → C) :
    ¬ (edges s χ).ContainsCompleteHypergraph 3 (Fintype.card C+1) := by
  classical
  rintro ⟨S,hS,full⟩
  let F := fun i : C => S.filter (fun v => χ v = i)
  have sum_card : ∑ i : C, (F i).card = S.card := by
    simp only [F,Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have point (i : C) : (F i).card ≤ (if F i = ∅ then 0 else 1) +
      (if F (s i) = ∅ then 1 else 0) := by
    by_cases emp : F i = ∅
    · simp [emp]
    by_cases two : 1 < (F i).card
    · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp two
      obtain ⟨haS,hai⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbS,hbi⟩ := Finset.mem_filter.mp hb
      have avoid (c : V) (hc : c ∈ S) (hac : a ≠ c) (hbc : b ≠ c) :
          χ c ≠ i ∧ χ c ≠ s i := by
        have sub : ({a,b,c} : Finset V) ⊆ S :=
          Finset.insert_subset haS (Finset.insert_subset hbS (Finset.singleton_subset_iff.mpr hc))
        have hcard : ({a,b,c} : Finset V).card = 3 :=
          Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
        have good := (triple_mem s χ hab hac hbc).mp (full (Finset.mem_powersetCard.mpr ⟨sub,hcard⟩))
        rw [hai,hbi] at good
        exact ⟨fun h => good (Or.inl ⟨rfl,h⟩),fun h => good (Or.inr (Or.inl ⟨rfl,h⟩))⟩
      have within : F i ⊆ {a,b} := by
        intro c hc
        obtain ⟨hcS,hci⟩ := Finset.mem_filter.mp hc
        by_contra h
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
        exact (avoid c hcS (Ne.symm h.1) (Ne.symm h.2)).1 hci
      have next : F (s i) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c hc
        obtain ⟨hcS,hci⟩ := Finset.mem_filter.mp hc
        have ha' : a ≠ c := fun h => fixed i (hci.symm.trans (h ▸ hai))
        have hb' : b ≠ c := fun h => fixed i (hci.symm.trans (h ▸ hbi))
        exact (avoid c hcS ha' hb').2 hci
      simpa [emp,next,hab] using Finset.card_le_card within
    · simp only [emp,if_false]
      split <;> omega
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset C)) => point i)
  rw [sum_card,Finset.sum_add_distrib] at hsum
  have eqsum : (∑ i : C, (if F (s i) = ∅ then 1 else 0 : ℕ)) =
      ∑ i : C, (if F i = ∅ then 1 else 0 : ℕ) :=
    Equiv.sum_comp s (fun i => if F i = ∅ then 1 else 0)
  rw [eqsum,← Finset.sum_add_distrib] at hsum
  have one (i : C) : (if F i = ∅ then 0 else 1 : ℕ) + (if F i = ∅ then 1 else 0) = 1 := by
    split <;> simp_all
  simp only [one,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hsum
  omega

theorem card_le (s : Equiv.Perm C) (fixed : ∀ i, s i ≠ i) (n : ℕ) (χ : Fin n → C) :
    (edges s χ).card ≤ Hypergraph.cliqueExtremalNumber n 3 (Fintype.card C+1) := by
  classical
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter]
  refine ⟨Finset.mem_powerset.mpr ?_,clique_free s fixed χ⟩
  intro e he
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,uniform s χ e he⟩

end FleetHelpers.CyclicThree

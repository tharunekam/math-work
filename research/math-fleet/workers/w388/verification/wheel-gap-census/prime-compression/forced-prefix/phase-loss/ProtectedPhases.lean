import Mathlib.Combinatorics.Hall.Finite
import Lean.Elab.Tactic.Omega

/-! Holding chosen sites clear of every newly assigned residue class. -/
namespace W388Protected

def safeLabels (holes labels : Finset ℕ) (n : ℕ) : Finset ℕ :=
  labels.filter fun q => ∀ d ∈ holes, n % q ≠ d % q

/-- Enough individually safe rows per demand give an assignment preserving every
protected site. Values of the phase at unused rows are inherited from base. -/
theorem repair_preserving (demand holes labels : Finset ℕ) (base : ℕ → ℕ)
    (initial : ∀ q ∈ labels, ∀ d ∈ holes, base q % q ≠ d % q)
    (budget : ∀ n ∈ demand, demand.card ≤ (safeLabels holes labels n).card) :
    ∃ phase : ℕ → ℕ,
      (∀ q ∉ labels, phase q = base q) ∧
      (∀ q ∈ labels, ∀ d ∈ holes, phase q % q ≠ d % q) ∧
      (∀ n ∈ demand, ∃ q ∈ labels, n % q = phase q % q) := by
  classical
  let allowed : demand → Finset ℕ := fun i => safeLabels holes labels i.val
  have hall : ∀ s : Finset demand, s.card ≤ (s.biUnion allowed).card := by
    intro s
    by_cases h : s.Nonempty
    · obtain ⟨i, hi⟩ := h
      have lower : s.card ≤ demand.card := by simpa using Finset.card_le_univ s
      refine lower.trans ((budget i.val i.property).trans (Finset.card_le_card ?_))
      intro q hq
      exact Finset.mem_biUnion.mpr ⟨i, hi, hq⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  obtain ⟨f, injective, membership⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall
  let phase : ℕ → ℕ := fun q =>
    if hx : ∃ i : demand, f i = q then (Classical.choose hx).val else base q
  have value (i : demand) : phase (f i) = i.val := by
    have hx : ∃ j : demand, f j = f i := ⟨i, rfl⟩
    simpa only [phase, dif_pos hx] using
      congrArg Subtype.val (injective (Classical.choose_spec hx))
  have safe (i : demand) : f i ∈ labels ∧ ∀ d ∈ holes, i.val % f i ≠ d % f i :=
    Finset.mem_filter.mp (membership i)
  refine ⟨phase, ?_, ?_, ?_⟩
  · intro q hq
    have hx : ¬∃ i : demand, f i = q := by
      rintro ⟨i, rfl⟩
      exact hq (safe i).1
    simp [phase, hx]
  · intro q hq d hd
    by_cases hx : ∃ i : demand, f i = q
    · obtain ⟨i, rfl⟩ := hx
      rw [value]
      exact (safe i).2 d hd
    · simpa [phase, hx] using initial q hq d hd
  · intro n hn
    let i : demand := ⟨n, hn⟩
    exact ⟨f i, (safe i).1, congrArg (fun z => z % f i) (value i).symm⟩

private def stock : Finset ℕ := {3,7,13,15,19,21,25,27,31}

private def residue (q a : ℕ) := stock.filter fun n => n % q = a

private def escaped (a b c : ℕ) := stock.filter fun n => n%5 ≠ a ∧ n%7 ≠ b ∧ n%11 ≠ c

private def spares (q a : ℕ) : Prop := a ≠ 1%q ∧ a ≠ 9%q

private instance (q a : ℕ) : Decidable (spares q a) := by unfold spares; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem small_bound : ∀ (a : Fin 5) (b : Fin 7) (c : Fin 11),
    spares 5 a → spares 7 b → spares 11 c → 4 ≤ (escaped a b c).card := by decide

private theorem cap13 : ∀ a : Fin 13, (residue 13 a).card ≤ 1 := by decide
private theorem cap17 : ∀ a : Fin 17, (residue 17 a).card ≤ 1 := by decide
private theorem cap19 : ∀ a : Fin 19, (residue 19 a).card ≤ 1 := by decide

private theorem stock_facts : ∀ n ∈ stock,
    1 ≤ n ∧ n ≤ 31 ∧ n ≠ 1 ∧ n ≠ 9 ∧ n%2 = 1 ∧ n%3 ≠ 2 := by decide

/-- With the even class fixed and the sites 1 and 9 protected, some other site
in [1,31] survives every prime residue choice through 19. -/
theorem two_holes_at_nineteen
    (b : ℕ → ℕ) (evenRow : b 2 % 2 = 0)
    (preserve : ∀ q ∈ ({2,3,5,7,11,13,17,19} : Finset ℕ),
      b q % q ≠ 1 % q ∧ b q % q ≠ 9 % q) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 31 ∧ n ≠ 1 ∧ n ≠ 9 ∧
      ∀ q ∈ ({2,3,5,7,11,13,17,19} : Finset ℕ), n % q ≠ b q % q := by
  classical
  let a5 : Fin 5 := ⟨b 5%5, Nat.mod_lt _ (by decide)⟩
  let a7 : Fin 7 := ⟨b 7%7, Nat.mod_lt _ (by decide)⟩
  let a11 : Fin 11 := ⟨b 11%11, Nat.mod_lt _ (by decide)⟩
  let s := escaped a5 a7 a11
  let A := residue 13 (b 13%13)
  let B := residue 17 (b 17%17)
  let C := residue 19 (b 19%19)
  have h4 : 4 ≤ s.card := small_bound a5 a7 a11 (preserve 5 (by decide))
    (preserve 7 (by decide)) (preserve 11 (by decide))
  have hA : A.card ≤ 1 := cap13 ⟨b 13%13, Nat.mod_lt _ (by decide)⟩
  have hB : B.card ≤ 1 := cap17 ⟨b 17%17, Nat.mod_lt _ (by decide)⟩
  have hC : C.card ≤ 1 := cap19 ⟨b 19%19, Nat.mod_lt _ (by decide)⟩
  have hu : ((A ∪ B) ∪ C).card ≤ 3 := by
    have h := Finset.card_union_le A B
    have h' := Finset.card_union_le (A ∪ B) C
    omega
  have ns : ¬s ⊆ (A ∪ B) ∪ C := by
    intro h
    have := Finset.card_le_card h
    omega
  obtain ⟨n, hn, hout⟩ := Finset.not_subset.mp ns
  obtain ⟨hnstock, h5, h7, h11⟩ := Finset.mem_filter.mp hn
  have facts := stock_facts n hnstock
  have h3 : b 3 % 3 = 2 := by
    have hs := preserve 3 (by decide)
    omega
  refine ⟨n, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1, ?_⟩
  intro q hq hem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : (1 : ℕ) ≠ 0) (facts.2.2.2.2.1.symm.trans (hem.trans evenRow))
  · exact facts.2.2.2.2.2 (hem.trans h3)
  · exact h5 hem
  · exact h7 hem
  · exact h11 hem
  · exact hout (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hnstock, hem⟩ : n ∈ A)))
  · exact hout (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hnstock, hem⟩ : n ∈ B)))
  · exact hout (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnstock, hem⟩ : n ∈ C))

#print axioms repair_preserving
#print axioms two_holes_at_nineteen
end W388Protected

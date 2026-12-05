import PartTwo

/-! Mubayi’s positive-density theorem reduces mixed pairs to comparison at one fixed positive density. -/

namespace Erdos161Classes

open Filter Asymptotics

noncomputable def threshold (t : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  Hypergraph.balancedColoringThreshold n t α

/-- For uniformity at least three, comparing zero to one fixed positive
density settles every mixed pair. The proof uses the accepted part (ii)
formalization of Mubayi's positive-density result. -/
theorem classify {t : ℕ} (ht : 3 ≤ t) {α β : ℝ}
    (ha : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (hb : β ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    (threshold t α =Θ[atTop] threshold t β) ↔
      ((α = 0 ↔ β = 0) ∨ (threshold t 0 =Θ[atTop] threshold t (1/4))) := by
  have pos {x : ℝ} (hx : 0 < x) (hy : x < 1/2) :
      threshold t x =Θ[atTop] threshold t (1/4) :=
    OMA.solution t ht x (1/4) hx hy (by norm_num) (by norm_num)
  by_cases a : α = 0 <;> by_cases b : β = 0
  · subst α; subst β
    exact ⟨fun _ => Or.inl Iff.rfl, fun _ => ⟨isBigO_refl _ _, isBigO_refl _ _⟩⟩
  · subst α
    have h := pos (lt_of_le_of_ne hb.1 (Ne.symm b)) hb.2
    exact ⟨fun e => Or.inr (e.trans h), fun e => e.elim
      (fun eq => (b (eq.mp rfl)).elim) (fun z => z.trans h.symm)⟩
  · subst β
    have h := pos (lt_of_le_of_ne ha.1 (Ne.symm a)) ha.2
    exact ⟨fun e => Or.inr (e.symm.trans h), fun e => e.elim
      (fun eq => (a (eq.mpr rfl)).elim) (fun z => h.trans z.symm)⟩
  · have hα := pos (lt_of_le_of_ne ha.1 (Ne.symm a)) ha.2
    have hβ := pos (lt_of_le_of_ne hb.1 (Ne.symm b)) hb.2
    exact ⟨fun _ => Or.inl ⟨fun z => (a z).elim, fun z => (b z).elim⟩,
      fun _ => hα.trans hβ.symm⟩

end Erdos161Classes

#print axioms Erdos161Classes.classify

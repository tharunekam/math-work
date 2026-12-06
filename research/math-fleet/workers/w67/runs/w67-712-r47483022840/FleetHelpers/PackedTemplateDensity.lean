import FleetHelpers.MissingTriplePacking
import FleetHelpers.TemplateSampling
import FleetHelpers.BlowupDensity

/-! Convert admissible arcs on an ordinary extremizer into a stronger finite bound. -/

namespace FleetHelpers.PackedTemplateDensity

open Finset FleetHelpers.SaturatedTemplate FleetHelpers.MissingTriplePacking FleetHelpers.TemplateSampling

variable {V : Type*} [DecidableEq V]

def rule (H : Finset (Finset V)) (A : Finset (V × V)) (i j k : V) : Prop :=
  (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ({i,j,k} : Finset V) ∈ H) ∨
  (i = j ∧ (i,k) ∈ A) ∨ (i = k ∧ (i,j) ∈ A) ∨ (j = k ∧ (j,i) ∈ A)

theorem symmetric (H : Finset (Finset V)) (A : Finset (V × V)) : Symmetry (rule H A) := by
  constructor
  · intro i j k h
    have eq : ({i,j,k} : Finset V) = {j,i,k} := insert_comm i j _
    unfold rule at *
    grind
  · intro i j k h
    have eq : ({i,j,k} : Finset V) = {i,k,j} := by rw [pair_comm j k]
    unfold rule at *
    grind

private theorem pair_rule (H : Finset (Finset V)) (A : Finset (V × V)) {i j : V} :
    rule H A i i j ↔ (i,j) ∈ A := by
  unfold rule
  grind

private theorem distinct_rule (H : Finset (Finset V)) (A : Finset (V × V)) {i j k : V}
    (h : FleetHelpers.ColourExtension.ordinary (rule H A) i j k) :
    ({i,j,k} : Finset V) ∈ H := by
  unfold FleetHelpers.ColourExtension.ordinary rule at h
  grind

theorem free (H : Finset (Finset V)) (hf : ¬H.ContainsCompleteHypergraph 3 4)
    (A : Finset (V × V)) (adm : Admissible H A) : Free (rule H A) := by
  apply (FleetHelpers.ColourExtension.valid_iff_free (symmetric H A)).mp
  constructor
  · intro i j a b
    have e := (pair_rule H A).mp a
    have f := (pair_rule H A).mp b
    exact adm.noOpp i j e f
  · intro i j k h a b
    exact adm.noFork i j k ((pair_rule H A).mp a) ((pair_rule H A).mp b) h.2.2.2 (distinct_rule H A h)
  · intro i j k l a b c d
    exact hf (FleetHelpers.Codegree.complete_of_four_triples
      a.2.1 a.2.2.1 b.2.2.1 a.2.2.2 b.2.2.2 c.2.2.2
      (distinct_rule H A a) (distinct_rule H A b) (distinct_rule H A c) (distinct_rule H A d))

theorem word_count [Fintype V] (H : Finset (Finset V)) (hu : H.IsUniform 3)
    (A : Finset (V × V)) (adm : Admissible H A) :
    6*H.card + 3*A.card ≤ (accepted (rule H A)).card := by
  classical
  have sub (i j k : V) (he : ({i,j,k} : Finset V) ∈ H) : rule H A i j k := by
    have size := hu _ he
    have sep : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      by_cases ab : i=j <;> by_cases ac : i=k <;> by_cases bc : j=k <;>
        simp_all [card_insert_of_notMem]
    exact Or.inl ⟨sep.1,sep.2.1,sep.2.2,he⟩
  have loop (p : V × V) (hp : p ∈ A) : p.1 ≠ p.2 := by
    rcases p with ⟨i,j⟩
    rintro rfl
    exact adm.noOpp i i hp hp
  have rep (p : V × V) (hp : p ∈ A) :
      rule H A p.1 p.1 p.2 ∧ rule H A p.1 p.2 p.1 ∧ rule H A p.2 p.1 p.1 := by
    have once : rule H A p.1 p.1 p.2 := (pair_rule H A).mpr hp
    have sy := symmetric H A
    exact ⟨once,sy.last once,sy.first (sy.last once)⟩
  exact FleetHelpers.RepeatedWords.augmented H hu (rule H A) sub A loop rep

/-- This holds at every target vertex order, with no asymptotic rounding. -/
theorem finite {m : ℕ} (hm : 4 ≤ m) (n : ℕ) :
    (6*Hypergraph.cliqueExtremalNumber m 3 4 + 3*(m+(m-1)/3)) * n.choose 3 ≤
      m^3 * Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  obtain ⟨H,hu,hf,sz⟩ := FleetHelpers.exists_cliqueExtremalNumber_family m (by decide : 3 ≤ 4)
  obtain ⟨A,_,adm,bound⟩ := packing H hf univ (by simpa using hm)
  simp only [card_univ,Fintype.card_fin] at bound
  letI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have count := word_count H hu A adm
  rw [sz] at count
  have improve : 6*Hypergraph.cliqueExtremalNumber m 3 4 + 3*(m+(m-1)/3) ≤
      (accepted (rule H A)).card := by omega
  exact (Nat.mul_le_mul_right _ improve).trans
    (by simpa only [Fintype.card_fin] using averaged (symmetric H A) (free H hf A adm) n)

/-- Each missing-triple block contributes an additional 3/m³ beyond the single-successor bound. -/
theorem density_lower {m : ℕ} (hm : 4 ≤ m) {d : ℝ} (hd : FleetHelpers.Erdos712.HasDensity 4 3 d) :
    (6*(Hypergraph.cliqueExtremalNumber m 3 4 : ℝ) + 3*((m+(m-1)/3 : ℕ) : ℝ))/(m : ℝ)^3 ≤ d := by
  apply FleetHelpers.Erdos712.le_density_of_finite_counts hd
  apply Filter.Eventually.of_forall
  intro n
  have h : (6*(Hypergraph.cliqueExtremalNumber m 3 4 : ℝ) + 3*((m+(m-1)/3 : ℕ) : ℝ)) *
      (n.choose 3 : ℝ) ≤ (m : ℝ)^3 * (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) := by
    exact_mod_cast finite hm n
  have pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (pow_pos pos 3)).mpr (by simpa only [mul_comm (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ)] using h)

end FleetHelpers.PackedTemplateDensity

import FleetHelpers.TemplateSampling
import FleetHelpers.ColourExtensionWords
import FleetHelpers.RepeatedWords
import FleetHelpers.Codegree
import FleetHelpers.BlowupDensity

/-! A functional orientation with no fixed point or 2-cycle augments any ordinary
tetrahedron-free template by three words for each vertex. -/

namespace FleetHelpers.TemplateAugmentation

open Finset FleetHelpers.SaturatedTemplate FleetHelpers.TemplateSampling

variable {V : Type*} [DecidableEq V]

def rule (H : Finset (Finset V)) (s : V → V) (i j k : V) : Prop :=
  (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ({i,j,k} : Finset V) ∈ H) ∨
  (i = j ∧ s i = k) ∨ (i = k ∧ s i = j) ∨ (j = k ∧ s j = i)

private theorem symmetric (H : Finset (Finset V)) (s : V → V) : Symmetry (rule H s) := by
  constructor
  · intro i j k h
    have eq : ({i,j,k} : Finset V) = {j,i,k} := insert_comm i j _
    unfold rule at *
    grind
  · intro i j k h
    have eq : ({i,j,k} : Finset V) = {i,k,j} := by rw [pair_comm j k]
    unfold rule at *
    grind

private theorem pair_rule (H : Finset (Finset V)) (s : V → V) {i j : V} :
    rule H s i i j ↔ s i = j := by
  unfold rule
  grind

private theorem distinct_rule (H : Finset (Finset V)) (s : V → V) {i j k : V}
    (h : FleetHelpers.ColourExtension.ordinary (rule H s) i j k) :
    ({i,j,k} : Finset V) ∈ H := by
  unfold FleetHelpers.ColourExtension.ordinary rule at h
  grind

theorem free (H : Finset (Finset V)) (hf : ¬H.ContainsCompleteHypergraph 3 4)
    (s : V → V) (anti : ∀ i, s (s i) ≠ i) : Free (rule H s) := by
  apply (FleetHelpers.ColourExtension.valid_iff_free (symmetric H s)).mp
  constructor
  · intro i j a b
    have e := (pair_rule H s).mp a
    have f := (pair_rule H s).mp b
    exact anti i (by rw [e,f])
  · intro i j k h a b
    exact h.2.2.2 (((pair_rule H s).mp a).symm.trans ((pair_rule H s).mp b))
  · intro i j k l a b c d
    exact hf (FleetHelpers.Codegree.complete_of_four_triples
      a.2.1 a.2.2.1 b.2.2.1 a.2.2.2 b.2.2.2 c.2.2.2
      (distinct_rule H s a) (distinct_rule H s b) (distinct_rule H s c) (distinct_rule H s d))

theorem word_count [Fintype V] (H : Finset (Finset V)) (hu : H.IsUniform 3)
    (s : V → V) (anti : ∀ i, s (s i) ≠ i) :
    6*H.card + 3*Fintype.card V ≤ (accepted (rule H s)).card := by
  classical
  let arc : V ↪ (V × V) := ⟨fun i => (i,s i), fun _ _ e => congrArg Prod.fst e⟩
  let A := univ.map arc
  have sub (i j k : V) (he : ({i,j,k} : Finset V) ∈ H) : rule H s i j k := by
    have size := hu _ he
    have sep : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      by_cases ab : i=j <;> by_cases ac : i=k <;> by_cases bc : j=k <;>
        simp_all [card_insert_of_notMem]
    exact Or.inl ⟨sep.1,sep.2.1,sep.2.2,he⟩
  have loop (p : V × V) (hp : p ∈ A) : p.1 ≠ p.2 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    change i ≠ s i
    intro h
    exact anti i ((congrArg s h.symm).trans h.symm)
  have rep (p : V × V) (hp : p ∈ A) :
      rule H s p.1 p.1 p.2 ∧ rule H s p.1 p.2 p.1 ∧ rule H s p.2 p.1 p.1 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    have once : rule H s i i (s i) := (pair_rule H s).mpr rfl
    have sy := symmetric H s
    exact ⟨once,sy.last once,sy.first (sy.last once)⟩
  simpa only [A,card_map,card_univ] using FleetHelpers.RepeatedWords.augmented H hu (rule H s) sub A loop rep

/-- A three-cycle is sufficient for every order, with all remaining vertices mapping to vertex zero. -/
private def successor {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨1,by omega⟩ else if i.val = 1 then ⟨2,by omega⟩ else ⟨0,by omega⟩

private theorem no_return {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    successor hn (successor hn i) ≠ i := by
  intro eq
  have v := congrArg Fin.val eq
  by_cases h₀ : i.val = 0 <;> by_cases h₁ : i.val = 1 <;>
    simp [successor,h₀,h₁] at v <;> omega

/-- Transfer the augmented finite construction to every vertex order. -/
theorem finite {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    (6*Hypergraph.cliqueExtremalNumber m 3 4 + 3*m) * n.choose 3 ≤
      m^3 * Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  obtain ⟨H,hu,hf,sz⟩ := FleetHelpers.exists_cliqueExtremalNumber_family m (by decide : 3 ≤ 4)
  letI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have count := word_count H hu (successor hm) (no_return hm)
  rw [Fintype.card_fin,sz] at count
  exact (Nat.mul_le_mul_right _ count).trans
    (by simpa only [Fintype.card_fin] using averaged (symmetric H (successor hm)) (free H hf _ (no_return hm)) n)

/-- This improves the ordinary balanced-blowup lower bound at order m by exactly 3/m². -/
theorem density_lower {m : ℕ} (hm : 3 ≤ m) {d : ℝ} (hd : FleetHelpers.Erdos712.HasDensity 4 3 d) :
    (6*(Hypergraph.cliqueExtremalNumber m 3 4 : ℝ) + 3*m)/(m : ℝ)^3 ≤ d := by
  apply FleetHelpers.Erdos712.le_density_of_finite_counts hd
  apply Filter.Eventually.of_forall
  intro n
  have h : (6*(Hypergraph.cliqueExtremalNumber m 3 4 : ℝ) + 3*m) * (n.choose 3 : ℝ) ≤
      (m : ℝ)^3 * (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) := by exact_mod_cast finite hm n
  have pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (pow_pos pos 3)).mpr (by simpa only [mul_comm (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ)] using h)

end FleetHelpers.TemplateAugmentation

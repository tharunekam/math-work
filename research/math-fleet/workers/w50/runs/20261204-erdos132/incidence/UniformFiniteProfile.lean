import Mathlib

namespace Erdos132.UniformFiniteProfile

noncomputable section

/-- The finite Boolean code records equality of every pair of labels,
including the zero label when diagonal pairs are included. -/
abbrev Code (E : Type) := E → E → Bool

def eqPattern {E K : Type} (f : E → K) : Code E := by
  classical
  exact fun i j => if f i = f j then true else false

theorem eqPattern_eq_iff {E K L : Type} (f : E → K) (g : E → L) :
    eqPattern f = eqPattern g ↔ ∀ i j, f i = f j ↔ g i = g j := by
  classical
  constructor
  · intro h i j
    have hh := congrFun (congrFun h i) j
    by_cases hf : f i = f j <;> by_cases hg : g i = g j <;>
      simp [eqPattern, hf, hg] at hh ⊢
  · intro h
    funext i j
    by_cases hf : f i = f j
    · have hg := (h i j).mp hf
      simp [eqPattern, hf, hg]
    · have hg : g i ≠ g j := fun he => hf ((h i j).mpr he)
      simp [eqPattern, hf, hg]

/-- Use a single representative for each realizable code, and an arbitrary
default for the other codes. No enumeration of real points is required. -/
def representative {E K X : Type} (d : X → E → K) (default : X)
    (c : Code E) : X := by
  classical
  exact if h : ∃ x, eqPattern (d x) = c then h.choose else default

theorem representative_code {E K X : Type} (d : X → E → K) (default x : X) :
    eqPattern (d (representative d default (eqPattern (d x)))) = eqPattern (d x) := by
  classical
  have h : ∃ y, eqPattern (d y) = eqPattern (d x) := ⟨x, rfl⟩
  unfold representative
  rw [dif_pos h]
  exact h.choose_spec

/-- A configuration-dependent eventual threshold becomes uniform at fixed
finite label index set, provided the property depends only on equality code.
There is no assertion that the resulting threshold is effective. -/
theorem uniform_eventual {E K X : Type} [Fintype E]
    (d : X → E → K) (default : X) (good : ℕ → Code E → Prop)
    (h : ∀ x, ∃ T : ℕ, ∀ p, T ≤ p → good p (eqPattern (d x))) :
    ∃ T : ℕ, ∀ p, T ≤ p → ∀ x, good p (eqPattern (d x)) := by
  classical
  let r := representative d default
  let cutoff : Code E → ℕ := fun c => (h (r c)).choose
  let T : ℕ := Finset.univ.sup cutoff
  refine ⟨T, ?_⟩
  intro p hp x
  let c := eqPattern (d x)
  have hc : cutoff c ≤ T := by
    exact Finset.le_sup (f := cutoff) (Finset.mem_univ c)
  have hg : good p (eqPattern (d (r c))) :=
    (h (r c)).choose_spec p (le_trans hc hp)
  have hr : eqPattern (d (r c)) = eqPattern (d x) :=
    representative_code d default x
  rw [hr] at hg
  exact hg

def sq {V K : Type} [CommRing K] (P : V → Fin 2 → K) (i j : V) : K :=
  (P i 0 - P j 0)^2 + (P i 1 - P j 1)^2

def labels {V K : Type} [CommRing K] (P : V → Fin 2 → K) : V × V → K :=
  fun e => sq P e.1 e.2

/-- Quantifier strengthening of simultaneous prime-field specialization:
for a fixed number of sites, one arbitrarily large prime suffices for
ALL real planar equality profiles. The premise is exactly the simultaneous
prime-profile endpoint, kept explicit until its prerequisite checks pass.
This does not assert that every prime-field profile has a real realization. -/
theorem common_prime_for_planar_profiles (V : Type) [Fintype V] (B : ℕ)
    (h : ∀ (I : Type) [Fintype I] (P : I → V → Fin 2 → ℝ) (b : ℕ),
      ∃ p : ℕ, b < p ∧ p.Prime ∧ ∃ Q : I → V → Fin 2 → ZMod p,
        ∀ a b : I, ∀ i j k l : V,
          sq (Q a) i j = sq (Q b) k l ↔ sq (P a) i j = sq (P b) k l) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ P : V → Fin 2 → ℝ,
      ∃ Q : V → Fin 2 → ZMod p,
        ∀ i j k l : V, sq Q i j = sq Q k l ↔ sq P i j = sq P k l := by
  classical
  let zero : V → Fin 2 → ℝ := fun _ _ => 0
  let R : Code (V × V) → V → Fin 2 → ℝ := representative labels zero
  obtain ⟨p,hp,hprime,Q,hQ⟩ := h (Code (V × V)) R B
  refine ⟨p,hp,hprime,?_⟩
  intro P
  let c := eqPattern (labels P)
  refine ⟨Q c, ?_⟩
  intro i j k l
  have hr : eqPattern (labels (R c)) = eqPattern (labels P) :=
    representative_code labels zero P
  have hrep := (eqPattern_eq_iff (labels (R c)) (labels P)).mp hr (i,j) (k,l)
  exact (hQ c c i j k l).trans hrep

end
end Erdos132.UniformFiniteProfile

#print axioms Erdos132.UniformFiniteProfile.eqPattern_eq_iff
#print axioms Erdos132.UniformFiniteProfile.representative_code
#print axioms Erdos132.UniformFiniteProfile.uniform_eventual
#print axioms Erdos132.UniformFiniteProfile.common_prime_for_planar_profiles

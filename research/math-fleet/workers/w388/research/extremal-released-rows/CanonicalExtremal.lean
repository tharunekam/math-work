import FormalConjectures.ErdosProblems.«687»
import ExtractTight
import ResidueDomination

namespace ExtremalRepacking

def primeRow (x p : ℕ) : Prop := p ≤ x ∧ p.Prime

theorem covers_iff_registered (x H : ℕ) :
    Covers (primeRow x) H ↔ Green46.IsCoveredByResidues x H := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a, fun n hn => ?_⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨p,⟨le,prime⟩,hit⟩ := ha n lo hi
    exact ⟨p,le,prime,hit⟩
  · rintro ⟨a,ha⟩
    refine ⟨a, fun n lo hi => ?_⟩
    obtain ⟨p,le,prime,hit⟩ := ha n (Finset.mem_Icc.mpr ⟨lo,hi⟩)
    exact ⟨p,⟨le,prime⟩,hit⟩

/-- The actual registered supremum supplies the precise finite obstruction. -/
theorem canonical_no_extension (x : ℕ) : ¬ Covers (primeRow x) (Erdos687.Y x + 1) := by
  intro hit
  have bound : BddAbove {n : ℕ | Green46.IsCoveredByResidues x n} :=
    ⟨primorial x, fun _ mem => (Erdos687.lt_primorial_of_isCoveredByResidues mem).le⟩
  have h : Erdos687.Y x + 1 ≤ Erdos687.Y x :=
    le_csSup bound ((covers_iff_registered x _).mp hit)
  omega

theorem actual_residual_domination (x : ℕ) (old a : ℕ → ℕ) (rows : List ℕ)
    (usable : ∀ p ∈ rows, p ≤ x ∧ p.Prime) :
    ∃ n, 1 ≤ n ∧ n ≤ Erdos687.Y x + 1 ∧
      ¬ FixedHit (primeRow x) old rows n ∧ Avoids rows a n :=
  residual_total (canonical_no_extension x) old a rows usable

theorem actual_tight_phase_injective {x m : ℕ}
    (T : TightFamily (primeRow x) (Erdos687.Y x) m) (f g : Fin m → Fin m)
    {i : Fin m} (different : f i ≠ g i) :
    T.assign (T.site ∘ f) (T.row i) ≠ T.assign (T.site ∘ g) (T.row i) :=
  T.distinct_phases (canonical_no_extension x) f g different

end ExtremalRepacking
#print axioms ExtremalRepacking.covers_iff_registered
#print axioms ExtremalRepacking.canonical_no_extension
#print axioms ExtremalRepacking.actual_residual_domination
#print axioms ExtremalRepacking.actual_tight_phase_injective

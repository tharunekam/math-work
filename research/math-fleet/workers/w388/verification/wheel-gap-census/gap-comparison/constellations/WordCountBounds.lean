import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace PrimorialWords

/-- The offsets inside an actual, nonwrapping run of consecutive units. -/
def IsWord (P : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a + b < P ∧ a.Coprime P ∧ b ∈ S ∧
    S = (Finset.Icc 1 b).filter (fun d => (a + d).Coprime P)

/-- Positive offset sets of cardinality k realized with span at most H. -/
noncomputable def words (P H k : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.Icc 1 H).powersetCard k).filter (IsWord P)

def eligible (Q H r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 H).filter (fun d => (r + d).Coprime Q)

def phases (Q : ℕ) : Finset ℕ :=
  (Finset.range Q).filter (fun r => r.Coprime Q)

/-- A single anchor makes each separately realizable k-subset a different word. -/
theorem anchored_lower {P H k : ℕ} (A : Finset ℕ) (inside : A ⊆ Finset.Icc 1 H)
    (plant : ∀ S ∈ A.powersetCard k, IsWord P S) :
    A.card.choose k ≤ (words P H k).card := by
  classical
  have sub : A.powersetCard k ⊆ words P H k := by
    intro S hs
    obtain ⟨hA, hk⟩ := Finset.mem_powersetCard.mp hs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hA.trans inside, hk⟩, plant S hs⟩
  simpa only [Finset.card_powersetCard] using Finset.card_le_card sub

private theorem phase_coprime {a d Q : ℕ} (h : (a + d).Coprime Q) :
    (a % Q + d).Coprime Q := by
  apply (Nat.coprime_add_mul_left_left (a % Q + d) Q (a / Q)).mp
  have same : a % Q + d + Q * (a / Q) = a + d := by
    calc
      _ = (a % Q + Q * (a / Q)) + d := by ac_rfl
      _ = _ := by rw [Nat.mod_add_div]
  rw [same]
  exact h

/-- Every actual word is compatible with the starting unit's phase at a divisor Q.
    Each phase contributes at most the binomial capacity of its permitted offsets. -/
theorem phase_upper {P Q H k : ℕ} (positive : 0 < Q) (divisor : Q ∣ P) :
    (words P H k).card ≤
      ∑ r ∈ phases Q, (eligible Q H r).card.choose k := by
  classical
  let candidates : ℕ → Finset (Finset ℕ) := fun r => (eligible Q H r).powersetCard k
  have sub : words P H k ⊆ (phases Q).biUnion candidates := by
    intro S hs
    obtain ⟨hpower, hw⟩ := Finset.mem_filter.mp hs
    obtain ⟨hbound, hk⟩ := Finset.mem_powersetCard.mp hpower
    obtain ⟨a, b, _, _, ha, _, hsites⟩ := hw
    have haQ : a.Coprime Q := ha.coprime_dvd_right divisor
    have hr : a % Q ∈ phases Q := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ positive), by
        have h := phase_coprime (a := a) (d := 0) (Q := Q) (by simpa using haQ)
        simpa using h⟩
    refine Finset.mem_biUnion.mpr ⟨a % Q, hr, Finset.mem_powersetCard.mpr ⟨?_, hk⟩⟩
    intro d hd
    have here : d ∈ (Finset.Icc 1 b).filter (fun e => (a + e).Coprime P) := hsites ▸ hd
    have unit : (a + d).Coprime P := (Finset.mem_filter.mp here).2
    exact Finset.mem_filter.mpr ⟨hbound hd, phase_coprime (unit.coprime_dvd_right divisor)⟩
  calc
    _ ≤ ((phases Q).biUnion candidates).card := Finset.card_le_card sub
    _ ≤ ∑ r ∈ phases Q, (candidates r).card := Finset.card_biUnion_le
    _ = _ := by simp only [candidates, Finset.card_powersetCard]

#print axioms anchored_lower
#print axioms phase_upper

end PrimorialWords

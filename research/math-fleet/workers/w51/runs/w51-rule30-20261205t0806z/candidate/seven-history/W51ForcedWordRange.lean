import W51ForcedWordBank00
import W51ForcedWordBank01
import W51ForcedWordBank02
import W51ForcedWordBank03
import W51ForcedWordBank04
import W51ForcedWordBank05
import W51ForcedWordBank06
import W51ForcedWordBank07
import W51ForcedWordBank08
import W51ForcedWordBank09
import W51ForcedWordBank10
import W51ForcedWordBank11
import W51ForcedWordBank12
import W51ForcedWordBank13
import W51ForcedWordBank14
import W51ForcedWordBank15
import W51ForcedWordBank16

namespace W51.ForcedWordRange
open W51.ForcedWordLedger W51.ForcedWordTree W51.ForcedPacked

def entries : List Entry :=
  W51.ForcedWordBank00.entries ++
  W51.ForcedWordBank01.entries ++
  W51.ForcedWordBank02.entries ++
  W51.ForcedWordBank03.entries ++
  W51.ForcedWordBank04.entries ++
  W51.ForcedWordBank05.entries ++
  W51.ForcedWordBank06.entries ++
  W51.ForcedWordBank07.entries ++
  W51.ForcedWordBank08.entries ++
  W51.ForcedWordBank09.entries ++
  W51.ForcedWordBank10.entries ++
  W51.ForcedWordBank11.entries ++
  W51.ForcedWordBank12.entries ++
  W51.ForcedWordBank13.entries ++
  W51.ForcedWordBank14.entries ++
  W51.ForcedWordBank15.entries ++
  W51.ForcedWordBank16.entries

private theorem checked : allChecked entries=true := by
  simp only [entries,append_checks,W51.ForcedWordBank00.checked,
    W51.ForcedWordBank01.checked,
    W51.ForcedWordBank02.checked,
    W51.ForcedWordBank03.checked,
    W51.ForcedWordBank04.checked,
    W51.ForcedWordBank05.checked,
    W51.ForcedWordBank06.checked,
    W51.ForcedWordBank07.checked,
    W51.ForcedWordBank08.checked,
    W51.ForcedWordBank09.checked,
    W51.ForcedWordBank10.checked,
    W51.ForcedWordBank11.checked,
    W51.ForcedWordBank12.checked,
    W51.ForcedWordBank13.checked,
    W51.ForcedWordBank14.checked,
    W51.ForcedWordBank15.checked,
    W51.ForcedWordBank16.checked,Bool.true_and]

private theorem covered : ∀ n : Fin 8, ∀ p : Fin 26, 0<p.val → (p.val≤16 ∨ n.val=0) →
    contains entries n.val p.val=true := by decide +kernel

/-- All 137 recorded maxima are attained by the displayed nonzero word,
and every other nonwhite word of the same period witnesses by that age. -/
theorem exact_maximum (r : Entry) (inside : r∈entries) :
    (∀ w : Nat → Bool, (∀ t, w (t+r.period)=w t) → (∃ t, w t=true) →
      ∃ t, t≤r.age ∧ w t=true ∧ cells w r.seed t 0=w (t+1)) ∧
    0<r.word ∧ r.word<2^r.period ∧ WitnessAt r.period r.word r.seed r.age ∧
      ∀ t, t<r.age → ¬WitnessAt r.period r.word r.seed t :=
  exact_case _ _ _ _ (valid_member entries checked r inside).1

/-- Uniform upper bounds for this fixed-seed slice of Hee-San's R2. -/
theorem every_word (seed p : Nat) (small : seed<8) (positive : 0<p)
    (periodBound : p≤25) (support : p≤16 ∨ seed=0) (w : Nat → Bool)
    (periodic : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true) :
    ∃ t, t≤(if seed=0 then 65 else 116) ∧ w t=true ∧ cells w seed t 0=w (t+1) := by
  have found := covered ⟨seed,small⟩ ⟨p,by omega⟩ positive support
  obtain ⟨r,inside,seedEq,perEq⟩ := contains_member entries seed p found
  have valid := valid_member entries checked r inside
  have all := (exact_maximum r inside).1
  rw [seedEq,perEq] at all
  obtain ⟨t,early,on,hit⟩ := all w periodic black
  refine ⟨t,?_,on,hit⟩
  by_cases empty : seed=0
  · rw [if_pos empty]
    exact Nat.le_trans early (valid.2.2 (seedEq.trans empty))
  · rw [if_neg empty]
    exact Nat.le_trans early valid.2.1

/-- Transfer to the exact forced-half evolution used in R2, with the
initial-condition restriction stated in physical spatial coordinates. -/
theorem physical (seed p : Nat) (small : seed<8) (positive : 0<p)
    (periodBound : p≤25) (support : p≤16 ∨ seed=0) (w : Nat → Bool)
    (periodic : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true)
    (X : Nat → Nat → Bool) (update : W51.ForcedHalf.Evolves w X)
    (initial : ∀ j, X 0 j=seed.testBit j) :
    ∃ t, t≤(if seed=0 then 65 else 116) ∧ w t=true ∧ X t 0=w (t+1) := by
  obtain ⟨t,early,on,hit⟩ := every_word seed p small positive periodBound support w periodic black
  have same := W51.ForcedWordReduction.from_initial w X seed update initial t 0
  exact ⟨t,early,on,same.trans hit⟩

#print axioms exact_maximum
#print axioms every_word
#print axioms physical
end W51.ForcedWordRange

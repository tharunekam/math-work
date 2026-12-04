import GhostStatistic

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostMixed

open WastlundGhostStatistic WastlundGhostDeletion

variable {R C : Type*} [Fintype R] [Fintype C]

def fullValue (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ) (z : ℂ) :=
  ∑ d ∈ Finset.range (Fintype.card C + 1), recorded F w x z d

def mixed (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (d : ℕ) : ℂ := recorded small w x 0 d * fullValue large w x z

theorem fullWinner (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ) (z : ℂ)
    (s : Finset (Edge R C)) (hs : uniqueBest F w x s) :
    fullValue F w x z = Complex.exp (z*(amount w x s:ℂ)) := by
  classical
  unfold fullValue
  rw [Finset.sum_eq_single (ghostColumns s).card, onWinner z hs rfl]
  · intro d _ hne
    apply absent
    rintro ⟨t,ht,hd⟩
    exact hne (hd.symm.trans (congrArg (fun q => (ghostColumns q).card) (uniqueEq ht hs)))
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)))).elim

theorem noFullWinner (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (hn : ¬∃ s, uniqueBest F w x s) : fullValue F w x z=0 := by
  classical
  exact Finset.sum_eq_zero fun d _ => absent z d (fun ⟨s,hs,_⟩ => hn ⟨s,hs⟩)

theorem mixedWinner (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (s t : Finset (Edge R C)) (hs : uniqueBest small w x s) (ht : uniqueBest large w x t) :
    mixed small large w x z (ghostColumns s).card = Complex.exp (z*(amount w x t:ℂ)) := by
  unfold mixed
  rw [onWinner 0 hs rfl, fullWinner large w x z t ht]
  simp

theorem measurableMixed (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (z : ℂ) (d : ℕ) :
    Measurable (fun x => mixed small large w x z d) := by
  classical
  apply (measurableRecorded small w 0 d).mul
  exact Finset.measurable_sum _ fun j _ => measurableRecorded large w z j

theorem mixedRead (small large : Set (Finset (Edge R C))) (S : Set C)
    (w : R → C → ℝ) (x y : C → ℝ) (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c)
    (B : ℝ) (hS : {c | x c ≤ B} = S) (hxy : ∀ c ∈ S, x c=y c)
    (hs : ∃ t ∈ small, amount w x t ≤ B) (hl : ∃ t ∈ large, amount w x t ≤ B) (z : ℂ) (d : ℕ) :
    mixed small large w x z d =
      mixed (small ∩ {t | enabled S t}) (large ∩ {t | enabled S t}) w y z d := by
  classical
  unfold mixed fullValue
  rw [readOnCheap small S w x y hw hx B hS hxy hs 0 d]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => readOnCheap large S w x y hw hx B hS hxy hl z j)

theorem mixedNoCheap [DecidableEq C] (small large : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (x : C → ℝ) (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (B : ℝ)
    (hs : ∃ t ∈ small, amount w x t ≤ B) (z : ℂ) (d : ℕ)
    (hd : (Finset.univ.filter (fun c => x c ≤ B)).card < d) : mixed small large w x z d=0 := by
  rw [mixed,noCheap hw hx B hs 0 d hd,zero_mul]

end WastlundGhostMixed

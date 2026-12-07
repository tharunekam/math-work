import GhostWeightedRace
import GhostDecodedRows

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostObservedBoard
open WastlundExponentialMinimum WastlundAdaptiveRace WastlundGhostBoardRace WastlundGhostWeightedRace

variable {R C : Type*} [Fintype R] [Fintype C]

abbrev Obs (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] :=
  Background U G × (Outside G → ℝ)

def ord (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (o : Obs U G) (r : Subtype U) (c : C) : ℝ :=
  if h : G c then (o.1.1 ⟨c,h⟩).2 r.val else o.1.2 ⟨c,h⟩ r

def gho (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (o : Obs U G) (c : Subtype G) : ℝ := (o.1.1 c).1

def out (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r₀ : Outside U) (o : Obs U G) (c : C) : ℝ :=
  if h : G c then firstTime ((o.1.1 ⟨c,h⟩).2 r₀.val,
    fun r : Outside U => (o.1.1 ⟨c,h⟩).2 r.val)
  else o.2 ⟨c,h⟩

theorem measOrd (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r : Subtype U) (c : C) : Measurable (fun o : Obs U G => ord U G o r c) := by
  unfold ord
  by_cases h : G c
  · simp only [dif_pos h]; fun_prop
  · simp only [dif_neg h]; fun_prop

theorem measGho (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (c : Subtype G) : Measurable (fun o : Obs U G => gho U G o c) := by unfold gho; fun_prop

theorem measOut (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r₀ : Outside U) (c : C) : Measurable (fun o : Obs U G => out U G r₀ o c) := by
  unfold out
  by_cases h : G c
  · simp only [dif_pos h]
    apply measurableTime.comp
    fun_prop
  · simp only [dif_neg h]; fun_prop

theorem observeOrd (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (v : Board R C) (r : Subtype U) (c : C) :
    ord U G (info U G v) r c=(v c).2 r.val := by by_cases h : G c <;> simp [ord,h,info,reveal]

theorem observeGho (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (v : Board R C) (c : Subtype G) : gho U G (info U G v) c=(v c.val).1 := rfl

theorem observeOut (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r₀ : Outside U) (v : Board R C) (c : C) :
    out U G r₀ (info U G v) c = if G c then
      firstTime ((v c).2 r₀.val,fun r : Outside U => (v c).2 r.val)
      else firstTime ((v c).1,fun r : Outside U => (v c).2 r.val) := by
  by_cases h : G c <;> simp [out,h,info,reveal,observations]

/-- Bounding all outside minima at once keeps disabled clone edges more
expensive than every observable replacement and every one-edge extension. -/
def cap (p : ℝ) (f : C → ℝ) := |p| + ∑ c, |f c| + 1

theorem capProperties (p : ℝ) (f : C → ℝ) (c : C) :
    0 ≤ cap p f ∧ f c < cap p f ∧ p+f c ≤ cap p f := by
  have h := Finset.single_le_sum (f:=fun j : C => |f j|) (fun j _ => abs_nonneg _) (Finset.mem_univ c)
  have hf := le_abs_self (f c)
  have hp := le_abs_self p
  have h₀ := abs_nonneg p
  have ht := Finset.sum_nonneg (s:=(Finset.univ : Finset C)) (fun j _ => abs_nonneg (f j))
  unfold cap
  constructor
  · linarith
  constructor <;> linarith

end WastlundGhostObservedBoard

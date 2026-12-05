import WeightedFoldedWalk
import FoldedDrift

/-! Mixed prescriptions for a cyclic word. A site fixes either an input bit
or an emitted affine-branch bit. Finite traces compatible with the same
prescription are unique when no signed sum of weights is zero. -/

noncomputable section

namespace MathFleet.W58.FoldedTranscripts

open MathFleet.W58.WeightedFoldedWalk

structure Event where
  weight : ℝ
  input : Bool
  output : Bool

def branchBit (b : Bool) (z : ℝ) : Bool := if 0 ≤ z then b else !b

def frozenRule : Bool → Rule
  | false => .upper
  | true => .lower

def affineRule : Bool → Rule
  | false => .translate
  | true => .reflect

def inputAt (r : Rule) (z : ℝ) : Bool :=
  match r with
  | .upper => false
  | .lower => true
  | .translate => branchBit false z
  | .reflect => branchBit true z

def requires : Rule → Bool → Bool → Prop
  | .upper, b, _ => b = false
  | .lower, b, _ => b = true
  | .translate, _, f => f = false
  | .reflect, _, f => f = true

def Matches (a : Move) (e : Event) : Prop :=
  a.weight = e.weight ∧ requires a.rule e.input e.output

def Compatible (e f : Event) : Prop :=
  e.weight = f.weight ∧ (e.input = f.input ∨ e.output = f.output)

def advance (e : Event) (z : ℝ) : ℝ := (Move.mk (frozenRule e.input) e.weight).act z

theorem input_and_advance (r : Rule) (w z : ℝ) (b : Bool)
    (h : requires r b (branchBit b z)) :
    inputAt r z = b ∧ (Move.mk r w).act z = (Move.mk (frozenRule b) w).act z := by
  cases r <;> cases b <;> by_cases hz : 0 ≤ z <;>
    simp_all [requires, branchBit, inputAt, Move.act, frozenRule]

def observe (a : Move) (z : ℝ) : Event :=
  ⟨a.weight, inputAt a.rule z, branchBit (inputAt a.rule z) z⟩

theorem resolve {a : Move} {e : Event} (z : ℝ) (hm : Matches a e)
    (hf : e.output = branchBit e.input z) :
    observe a z = e ∧ a.act z = advance e z := by
  rcases a with ⟨r, w⟩
  rcases e with ⟨v, b, f⟩
  obtain ⟨hw, hr⟩ := hm
  change w = v at hw
  change f = branchBit b z at hf
  subst v
  subst f
  obtain ⟨hb, ha⟩ := input_and_advance r w z b hr
  constructor
  · change Event.mk w (inputAt r z) (branchBit (inputAt r z) z) =
      Event.mk w b (branchBit b z)
    rw [hb]
  · exact ha

def readEvents : List Move → ℝ → List Event
  | [], _ => []
  | a :: as, z => observe a z :: readEvents as (a.act z)

def FiniteTrace : List Event → ℝ → ℝ → Prop
  | [], x, y => x = y
  | e :: es, x, y =>
      e.output = branchBit e.input x ∧ FiniteTrace es (advance e x) y

theorem replay {as : List Move} {es : List Event} (h : List.Forall₂ Matches as es)
    (x y : ℝ) (ht : FiniteTrace es x y) :
    WeightedFoldedWalk.walk as x = y ∧ readEvents as x = es := by
  induction h generalizing x y with
  | nil => exact ⟨ht, rfl⟩
  | @cons a e as es hm _ ih =>
    obtain ⟨he, rest⟩ := ht
    obtain ⟨obs, move⟩ := resolve x hm he
    obtain ⟨finish, events⟩ := ih (advance e x) y rest
    change WeightedFoldedWalk.walk as (a.act x) = y ∧
      observe a x :: readEvents as (a.act x) = e :: es
    rw [move, obs, events]
    exact ⟨finish, rfl⟩

theorem common_move {e f : Event} (h : Compatible e f) :
    ∃ a, Matches a e ∧ Matches a f := by
  obtain ⟨hw, hi | ho⟩ := h
  · refine ⟨⟨frozenRule e.input, e.weight⟩, ⟨rfl, ?_⟩, ⟨hw, ?_⟩⟩
    · cases e.input <;> rfl
    · rw [← hi]
      cases e.input <;> rfl
  · refine ⟨⟨affineRule e.output, e.weight⟩, ⟨rfl, ?_⟩, ⟨hw, ?_⟩⟩
    · cases e.output <;> rfl
    · rw [← ho]
      cases e.output <;> rfl

theorem common_plan {es fs : List Event} (h : List.Forall₂ Compatible es fs) :
    ∃ as : List Move, List.Forall₂ Matches as es ∧ List.Forall₂ Matches as fs := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons hp _ ih =>
    obtain ⟨a, ha, hb⟩ := common_move hp
    obtain ⟨as, hs, ht⟩ := ih
    exact ⟨a :: as, .cons ha hs, .cons hb ht⟩

theorem matches_weights {as : List Move} {es : List Event} (h : List.Forall₂ Matches as es) :
    as.map Move.weight = es.map Event.weight := by
  induction h with
  | nil => rfl
  | cons hm _ ih => exact congrArg₂ List.cons hm.1 ih

/-- Pair-separation for any two periodic finite traces. The hypotheses on the
event lists say that input or output agrees at each site in cyclic order. -/
theorem finite_separation {es fs : List Event} (hc : List.Forall₂ Compatible es fs)
    (hn : ¬ SignedSum (es.map Event.weight) 0) {x y : ℝ}
    (he : FiniteTrace es x x) (hf : FiniteTrace fs y y) : es = fs := by
  obtain ⟨as, ha, hb⟩ := common_plan hc
  obtain ⟨fx, rx⟩ := replay ha x x he
  obtain ⟨fy, ry⟩ := replay hb y y hf
  have hplan : ¬ SignedSum (as.map Move.weight) 0 := by
    rw [matches_weights ha]
    exact hn
  have hxy := fixed_unique as hplan fx fy
  subst y
  exact rx.symm.trans ry

/-- Emitted events for a frozen-bit word, in the same traversal order as its drift walk. -/
def emit : List FoldedDrift.Letter → ℝ → List Event
  | [], _ => []
  | a :: as, z =>
      ⟨a.weight, a.negative, branchBit a.negative z⟩ :: emit as (FoldedDrift.step a z)

private theorem frozen_eq (a : FoldedDrift.Letter) (z : ℝ) :
    (Move.mk (frozenRule a.negative) a.weight).act z = FoldedDrift.step a z := by
  rcases a with ⟨w, b⟩
  cases b
  · exact upper_act w z
  · exact lower_act w z

theorem emit_trace (as : List FoldedDrift.Letter) (z : ℝ) :
    FiniteTrace (emit as z) z (FoldedDrift.walk as z) := by
  induction as generalizing z with
  | nil => rfl
  | cons a as ih =>
    refine ⟨rfl, ?_⟩
    change FiniteTrace (emit as (FoldedDrift.step a z))
      ((Move.mk (frozenRule a.negative) a.weight).act z) (FoldedDrift.walk as (FoldedDrift.step a z))
    rw [frozen_eq]
    exact ih (FoldedDrift.step a z)

theorem finite_events_of_nonpositive_drift (as : List FoldedDrift.Letter) (hd : FoldedDrift.drift as ≤ 0) :
    ∃ z, FiniteTrace (emit as z) z z := by
  obtain ⟨z, hz⟩ := (FoldedDrift.fixed_iff_drift_nonpos as).2 hd
  have ht := emit_trace as z
  rw [hz] at ht
  exact ⟨z, ht⟩

#print axioms finite_separation
#print axioms finite_events_of_nonpositive_drift

end MathFleet.W58.FoldedTranscripts

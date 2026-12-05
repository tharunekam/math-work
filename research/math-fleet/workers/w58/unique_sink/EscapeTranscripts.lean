import FoldedTranscripts

/-! A positive-drift word has a cyclic transcript on a ray. Such a
transcript is incompatible with any finite periodic transcript. -/

noncomputable section

namespace MathFleet.W58.EscapeTranscripts

open MathFleet.W58.FoldedTranscripts
open MathFleet.W58.WeightedFoldedWalk

def ray (negative : Bool) (z : ℝ) : Prop := if negative then z < 0 else 0 < z

def toggle (b previous : Bool) : Bool := if previous then !b else b

def events : List FoldedDrift.Letter → Bool → List Event
  | [], _ => []
  | a :: as, previous =>
      ⟨a.weight, a.negative, toggle a.negative previous⟩ :: events as a.negative

def lastPhase : List FoldedDrift.Letter → Bool → Bool
  | [], previous => previous
  | a :: as, _ => lastPhase as a.negative

theorem toggle_at {p : Bool} {z : ℝ} (h : ray p z) (b : Bool) :
    toggle b p = branchBit b z := by
  cases p with
  | false =>
    change 0 < z at h
    exact (if_pos (le_of_lt h)).symm
  | true =>
    change z < 0 at h
    exact (if_neg (not_le.mpr h)).symm

private theorem step_ray (a : FoldedDrift.Letter) (z : ℝ) (h : |a.weight| < |z|) :
    ray a.negative (FoldedDrift.step a z) := by
  rcases a with ⟨w, b⟩
  change |w| < |z| at h
  cases b
  · change 0 < w + |z|
    linarith [neg_abs_le w]
  · change w - |z| < 0
    linarith [le_abs_self w]

private theorem advance_eq (a : FoldedDrift.Letter) (f : Bool) (z : ℝ) :
    advance ⟨a.weight, a.negative, f⟩ z = FoldedDrift.step a z := by
  rcases a with ⟨w, b⟩
  cases b
  · exact upper_act w z
  · exact lower_act w z

/-- One geometric traversal with sufficiently large initial modulus realizes
the indicated affine tags. The terminal phase is the final input bit. -/
theorem run_far (as : List FoldedDrift.Letter) (p : Bool) (z : ℝ)
    (hb : FoldedDrift.budget as < |z|) (hp : ray p z) :
    FiniteTrace (events as p) z (FoldedDrift.walk as z) ∧
      ray (lastPhase as p) (FoldedDrift.walk as z) := by
  induction as generalizing p z with
  | nil => exact ⟨rfl, hp⟩
  | cons a as ih =>
    change |a.weight| + FoldedDrift.budget as < |z| at hb
    have hlarge : |a.weight| < |z| := by linarith [FoldedDrift.budget_nonneg as]
    have hrad := FoldedDrift.step_radius a z hlarge.le
    have htail : FoldedDrift.budget as < |FoldedDrift.step a z| := by
      rw [hrad]
      linarith [FoldedDrift.increment_lower a]
    obtain ⟨ht, hg⟩ := ih a.negative (FoldedDrift.step a z) htail (step_ray a z hlarge)
    refine ⟨⟨toggle_at hp a.negative, ?_⟩, hg⟩
    change FiniteTrace (events as a.negative)
      (advance ⟨a.weight, a.negative, toggle a.negative p⟩ z)
      (FoldedDrift.walk as (FoldedDrift.step a z))
    rw [advance_eq]
    exact ht

private theorem gap_grows {p : Bool} {x z t : ℝ} (hz : ray p z) (ht : ray p t)
    (hx : |x| < |z|) (hzt : |z| < |t|) : gap x z < gap x t := by
  cases p with
  | false =>
    change 0 < z at hz
    change 0 < t at ht
    rw [abs_of_pos hz] at hx hzt
    rw [abs_of_pos ht] at hzt
    have h₁ : x ≤ z := by linarith [le_abs_self x]
    have h₂ : x ≤ t := by linarith
    simp only [gap, if_pos h₁, if_pos h₂]
    linarith
  | true =>
    change z < 0 at hz
    change t < 0 at ht
    rw [abs_of_neg hz] at hx hzt
    rw [abs_of_neg ht] at hzt
    have h₁ : ¬ x ≤ z := by linarith [neg_abs_le x]
    have h₂ : ¬ x ≤ t := by linarith
    simp only [gap, if_neg h₁, if_neg h₂]
    linarith

theorem excludes_finite (as : List FoldedDrift.Letter) (p : Bool)
    (hp : lastPhase as p = p) (hpos : 0 < FoldedDrift.drift as)
    {fs : List Event} {x : ℝ} (hf : FiniteTrace fs x x) :
    ¬ List.Forall₂ Compatible fs (events as p) := by
  intro hc
  obtain ⟨moves, hm, hn⟩ := common_plan hc
  have fixed := (replay hm x x hf).1
  let R := FoldedDrift.budget as + |x| + 1
  have hR : 0 < R := by
    dsimp [R]
    linarith [FoldedDrift.budget_nonneg as, abs_nonneg x]
  let z := if p then -R else R
  have hz : ray p z := by
    cases p <;> simpa [ray, z] using hR
  have hmod : |z| = R := by
    cases p <;> simp [z, abs_of_pos hR]
  have hstart : FoldedDrift.budget as < |z| := by
    rw [hmod]
    dsimp [R]
    linarith [abs_nonneg x]
  obtain ⟨trace, finish⟩ := run_far as p z hstart hz
  rw [hp] at finish
  have distance := walk_nonexpansive moves x z
  rw [fixed, (replay hn z (FoldedDrift.walk as z) trace).1] at distance
  have base : |x| < |z| := by
    rw [hmod]
    dsimp [R]
    linarith [FoldedDrift.budget_nonneg as]
  have radial := FoldedDrift.walk_radius as z hstart.le
  have growth : |z| < |FoldedDrift.walk as z| := by linarith only [radial, hpos]
  exact (not_lt_of_ge distance) (gap_grows hz finish base growth)


private theorem bit_eq {a b p q : Bool} (hp : p = q)
    (h : a = b ∨ toggle a p = toggle b q) : a = b := by
  subst q
  cases p <;> cases a <;> cases b <;> simp_all [toggle]

private theorem letter_eq {a b : FoldedDrift.Letter}
    (hw : a.weight = b.weight) (hb : a.negative = b.negative) : a = b := by
  cases a with
  | mk w s =>
    cases b with
    | mk v t =>
      change w = v at hw
      change s = t at hb
      subst v
      subst t
      rfl

private theorem opposite_increments (a b : FoldedDrift.Letter)
    (hw : a.weight = b.weight) (hb : a.negative ≠ b.negative) :
    FoldedDrift.increment a + FoldedDrift.increment b = 0 := by
  cases a with
  | mk w s =>
    cases b with
    | mk v t =>
      change w = v at hw
      change s ≠ t at hb
      subst v
      cases s <;> cases t <;> simp_all [FoldedDrift.increment]

/-- An equal starting phase forces the whole input to agree. If the phases
at the end differ, every input bit differed and the drifts cancel. -/
theorem propagation (as bs : List FoldedDrift.Letter) (p q : Bool)
    (hc : List.Forall₂ Compatible (events as p) (events bs q)) :
    (p = q → as = bs) ∧
    (lastPhase as p ≠ lastPhase bs q →
      p ≠ q ∧ FoldedDrift.drift as + FoldedDrift.drift bs = 0) := by
  induction as generalizing bs p q with
  | nil =>
    cases bs with
    | nil => exact ⟨fun _ => rfl, fun h => ⟨h, by simp [FoldedDrift.drift]⟩⟩
    | cons b bs => cases hc
  | cons a as ih =>
    cases bs with
    | nil => cases hc
    | cons b bs =>
      cases hc with
      | cons hab hrest =>
        have hw : a.weight = b.weight := hab.1
        have hbits : a.negative = b.negative ∨
            toggle a.negative p = toggle b.negative q := hab.2
        obtain ⟨eqTail, oppTail⟩ := ih bs a.negative b.negative hrest
        constructor
        · intro hpq
          have hb := bit_eq hpq hbits
          exact congrArg₂ List.cons (letter_eq hw hb) (eqTail hb)
        · intro hend
          obtain ⟨hb, hd⟩ := oppTail hend
          refine ⟨fun h => hb (bit_eq h hbits), ?_⟩
          change FoldedDrift.increment a + FoldedDrift.drift as +
            (FoldedDrift.increment b + FoldedDrift.drift bs) = 0
          linarith only [hd, opposite_increments a b hw hb]

theorem escaping_separation (as bs : List FoldedDrift.Letter) (p q : Bool)
    (hp : lastPhase as p = p) (hq : lastPhase bs q = q)
    (ha : 0 < FoldedDrift.drift as) (hb : 0 < FoldedDrift.drift bs)
    (hc : List.Forall₂ Compatible (events as p) (events bs q)) : as = bs := by
  obtain ⟨eqCase, differentCase⟩ := propagation as bs p q hc
  by_cases h : p = q
  · exact eqCase h
  · have hend : lastPhase as p ≠ lastPhase bs q := by rwa [hp, hq]
    have cancelled := (differentCase hend).2
    linarith only [ha, hb, cancelled]

#print axioms escaping_separation
#print axioms run_far
#print axioms excludes_finite

end MathFleet.W58.EscapeTranscripts

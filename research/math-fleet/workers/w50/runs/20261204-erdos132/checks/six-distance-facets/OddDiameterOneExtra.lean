import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace Erdos132.OddDiameterOneExtra

/-- In units where a diameter is one, the chord connecting the two nearby
endpoints of a path of three diameters. The angles are between each outer
diameter and the middle diameter, measured at the appropriate end. -/
def chord (a b : ℝ) : ℝ :=
  3 + 2 * Real.cos (a+b) - 2 * Real.cos a - 2 * Real.cos b

theorem chord_swap (a b : ℝ) : chord a b = chord b a := by
  unfold chord
  rw [add_comm a b]
  ring

theorem chord_from_endpoints (a b : ℝ) :
    (Real.cos a - (1-Real.cos b))^2 + (Real.sin a-Real.sin b)^2 = chord a b := by
  unfold chord
  rw [Real.cos_add]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

theorem chord_antitone_left {a c b : ℝ} (a0 : 0 ≤ a) (ac : a<c)
    (high : c ≤ Real.pi/3) (b0 : 0<b) (bhi : b ≤ Real.pi/3) :
    chord c b < chord a b := by
  have pi := Real.pi_pos
  have sb : 0<Real.sin (b/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have rise : Real.sin (a+b/2)<Real.sin (c+b/2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have eq (x : ℝ) : Real.cos (x+b) - Real.cos x =
      -2 * Real.sin (x+b/2) * Real.sin (b/2) := by
    rw [Real.cos_sub_cos]
    rw [show (x+b+x)/2=x+b/2 by ring, show (x+b-x)/2=b/2 by ring]
  unfold chord
  nlinarith [eq a,eq c,mul_lt_mul_of_pos_right rise sb]

theorem three_distinct {a b : ℝ} (a0 : 0<a) (ab : a<b) (bhi : b≤Real.pi/3) :
    chord b b < chord a b ∧ chord a b < chord a a := by
  constructor
  · exact chord_antitone_left a0.le ab bhi (a0.trans ab) bhi
  · rw [chord_swap a b]
    exact chord_antitone_left a0.le ab bhi a0 (ab.le.trans bhi)

/-- Forward-rank promotions propagate along all starts of the shorter chord. -/
theorem propagate (F : Nat → ℤ → Prop)
    (nested : ∀ j i,F j i → F (j+1) i)
    (backward : ∀ j i,F j i → F (j+1) (i-1))
    {j : Nat} {i : ℤ} (initial : F j i) (r d : Nat) (bound : d≤r) :
    F (j+r) (i-(d:ℤ)) := by
  induction r generalizing d with
  | zero =>
    have e : d=0 := by omega
    simpa [e] using initial
  | succ r ih =>
    by_cases h : d≤r
    · exact nested (j+r) _ (ih d h)
    · have e : d=r+1 := by omega
      subst d
      convert backward (j+r) _ (ih r (le_refl _)) using 1 <;> push_cast <;> ring

/-- On an odd cycle, if no step-k edge has two shorts, there is an edge
with two longs. This prevents an odd cycle from alternating. -/
theorem some_long_pair (k : Nat) (L : ℤ → Prop)
    (period : ∀ i,L (i+2*(k:ℤ)+1) ↔ L i)
    (noSS : ∀ i,L i ∨ L (i+k)) : ∃ i,L i ∧ L (i+k) := by
  classical
  by_contra absent
  have flip (i : ℤ) : L i ↔ ¬L (i+k) := by
    have a := noSS i
    have b : ¬(L i ∧ L (i+k)) := fun h=>absent ⟨i,h⟩
    tauto
  have twice (i : ℤ) : L (i+k+k) ↔ L i := by
    have a := flip i
    have b := flip (i+k)
    tauto
  have step (i : ℤ) : L (i+1) ↔ L i := by
    have t := twice (i+1)
    rw [show i+1+k+k=i+2*(k:ℤ)+1 by ring] at t
    exact t.symm.trans (period i)
  have identical (n : Nat) : L (n:ℤ) ↔ L 0 := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [Nat.cast_succ] using (step n).trans ih
  have a := identical k
  have b := flip 0
  rw [zero_add] at b
  tauto

/-- If the low step-(k-1) chord is the SL type, each long side is the
only long side in one full period. -/
theorem only_one_long {k : ℤ} (L : ℤ → Prop)
    (period : ∀ i,L (i+2*k+1) ↔ L i)
    (noLL : ∀ i,¬(L i ∧ L (i+k)))
    (clear : ∀ i j,0<j → j<k → L i ∨ L (i+k) → ¬L (i+j))
    {i : ℤ} (long : L i) (j : ℤ) (positive : 0<j) (width : j≤2*k) :
    ¬L (i+j) := by
  by_cases first : j<k
  · exact clear i j positive first (Or.inl long)
  by_cases middle : j=k
  · subst j
    exact fun h=>noLL i ⟨long,h⟩
  have back : L (i-k+k) := by simpa using long
  have wrap : L (i+j) → L (i+j-(2*k+1)) := by
    intro h
    apply (period (i+j-(2*k+1))).mp
    convert h using 1 <;> ring
  by_cases next : j=k+1
  · intro h
    apply noLL (i-k)
    refine ⟨?_,back⟩
    have w := wrap h
    convert w using 1 <;> omega
  · have gap : 0<j-(k+1) := by omega
    have atMost : j-(k+1)<k := by omega
    intro h
    apply clear (i-k) (j-(k+1)) gap atMost (Or.inr back)
    convert wrap h using 1 <;> ring

/-- If there are no SS pairs, the short interior forced by an LL pair
contradicts the interior forced by a second LL pair. -/
theorem no_long_majority {k : ℤ} (large : 2≤k) (L : ℤ → Prop)
    (period : ∀ i,L (i+2*k+1) ↔ L i)
    (noSS : ∀ i,L i ∨ L (i+k))
    (clear : ∀ i j,0<j → j<k → L i → L (i+k) → ¬L (i+j))
    (both : ∃ i,L i ∧ L (i+k)) : False := by
  obtain ⟨i,left,right⟩ := both
  have short1 := clear i 1 (by omega) (by omega) left right
  have shortLast := clear i (k-1) (by omega) (by omega) left right
  have far := (noSS (i+1)).resolve_left short1
  have prev : L (i-1) := by
    apply (noSS (i-1)).resolve_right
    convert shortLast using 1 <;> ring
  have last : L (i+k+k) := by
    have wrapped := (period (i-1)).mpr prev
    convert wrapped using 1 <;> ring
  apply clear (i+k) 1 (by omega) (by omega) right last
  convert far using 1 <;> ring

end Erdos132.OddDiameterOneExtra

#print axioms Erdos132.OddDiameterOneExtra.chord_from_endpoints
#print axioms Erdos132.OddDiameterOneExtra.three_distinct
#print axioms Erdos132.OddDiameterOneExtra.propagate
#print axioms Erdos132.OddDiameterOneExtra.some_long_pair
#print axioms Erdos132.OddDiameterOneExtra.only_one_long
#print axioms Erdos132.OddDiameterOneExtra.no_long_majority

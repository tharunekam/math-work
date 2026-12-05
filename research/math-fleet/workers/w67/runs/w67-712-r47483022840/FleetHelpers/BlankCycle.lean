import FleetHelpers.BlankPseudoforest

namespace FleetHelpers.BlankCycle
open FleetHelpers.BlankPseudoforest
variable {V : Type*} {r : V → V → Prop}

/-- A directed distance-two pair forces the preceding distance-two and distance-three pairs. -/
theorem retreat (asym : ∀ x y, r x y → ¬ r y x) (cover : Covered r)
    {w a b c : V} (wa : Blank r w a) (ab : Blank r a b) (bc : Blank r b c)
    (wb : w ≠ b) (wc : w ≠ c) (forward : r a c) : r w b ∧ r w c := by
  have reverse := asym a c forward
  have ac : a ≠ c := by rintro rfl; exact reverse forward
  have h := cover w a b c wa.1 wb wc ab.1 ac bc.1
  grind [Fork4, Blank]

/-- No 0,1,1 pattern can occur on a directed blank path of length two. -/
theorem no_rise (asym : ∀ x y, r x y → ¬ r y x) (cover : Covered r)
    {a b c x : V} (ab : Blank r a b) (bc : Blank r b c) (ac : r a c)
    (ax : a ≠ x) (bx : b ≠ x) (cx : c ≠ x) (yb : r b x) (yc : r c x) :
    r a x := by
  by_contra na
  have ca := asym a c ac
  have nb := asym b x yb
  have nc := asym c x yc
  have ne : a ≠ c := by rintro rfl; exact ca ac
  have q := cover a b c x ab.1 ne ax bc.1 bx cx
  grind [Fork4, Blank]

theorem backward_one (s : ℕ → Prop) (step : ∀ i, s (i+1) → s i)
    (i k : ℕ) : s (i+k) → s i := by
  induction k with
  | zero => simpa
  | succ k ih =>
    intro h
    exact ih (step (i+k) (by simpa [Nat.add_assoc] using h))

theorem backward_two (s : ℕ → Prop) (k : ℕ)
    (step : ∀ i, i < k → s (i+1) → s (i+2) → s i)
    (last : s k) (afterLast : s (k+1)) : s 0 := by
  induction k with
  | zero => exact last
  | succ k ih =>
    apply ih (fun i hi => step i (by omega))
    · exact step k (by omega) last afterLast
    · exact last

/-- A labelled cyclic parametrization with its first distance-two arc pointing forward
contradicts fork coverage. An undirected blank cycle of length at least five can be
given such a parametrization by reversing its order when necessary. -/
theorem no_forward_cycle (asym : ∀ x y, r x y → ¬ r y x) (cover : Covered r)
    (n : ℕ) (long : 5 ≤ n) (v : ℕ → V)
    (period : ∀ i, v (i+n) = v i)
    (adjacent : ∀ i, Blank r (v i) (v (i+1)))
    (distinct : ∀ i j, i < n → j < n → i ≠ j → v i ≠ v j)
    (nearby : ∀ i, v i ≠ v (i+2) ∧ v i ≠ v (i+3))
    (seed : r (v 0) (v 2)) : False := by
  let S := fun i => r (v i) (v (i+2))
  have back (i : ℕ) (h : S (i+1)) : S i ∧ r (v i) (v (i+3)) := by
    have z := retreat asym cover (adjacent i) (adjacent (i+1)) (adjacent (i+2))
      (nearby i).1 (nearby i).2 h
    exact z
  have sn : S n := by
    change r (v n) (v (n+2))
    have vn : v n = v 0 := by simpa using period 0
    have v2 : v (n+2) = v 2 := by simpa [Nat.add_comm] using period 2
    rw [vn,v2]
    exact seed
  have allS (i : ℕ) (hi : i ≤ n) : S i :=
    backward_one S (fun j h => (back j h).1) i (n-i) (by rw [show i + (n-i) = n by omega]; exact sn)
  let P := fun j => r (v (j+1)) (v 0)
  have step (j : ℕ) (hj : j < n-4) : P (j+1) → P (j+2) → P j := by
    intro h₁ h₂
    exact no_rise asym cover (adjacent (j+1)) (adjacent (j+2)) (allS (j+1) (by omega))
      (distinct (j+1) 0 (by omega) (by omega) (by omega))
      (distinct (j+2) 0 (by omega) (by omega) (by omega))
      (distinct (j+3) 0 (by omega) (by omega) (by omega)) h₁ h₂
  have vn : v n = v 0 := by simpa using period 0
  have lp : P (n-4) := by
    have z := (back (n-3) (allS ((n-3)+1) (by omega))).2
    change r (v ((n-4)+1)) (v 0)
    rwa [show (n-3)+3 = n by omega, vn, ← show (n-4)+1 = n-3 by omega] at z
  have la : P ((n-4)+1) := by
    have z := allS (n-2) (by omega)
    change r (v (n-2)) (v ((n-2)+2)) at z
    change r (v (((n-4)+1)+1)) (v 0)
    rwa [show (n-2)+2 = n by omega, vn, ← show ((n-4)+1)+1 = n-2 by omega] at z
  have impossible := backward_two P (n-4) step lp la
  exact (adjacent 0).2.2 impossible

end FleetHelpers.BlankCycle
#print axioms FleetHelpers.BlankCycle.retreat
#print axioms FleetHelpers.BlankCycle.no_rise
#print axioms FleetHelpers.BlankCycle.no_forward_cycle

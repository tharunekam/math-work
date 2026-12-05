import Rule30EvenClockLucas
import Rule30DyadicAncestors

/-! Adjacent characteristic windows compare a center bit with a cell on its
moving-right diagonal. At a common dyadic return the terminal cell is white. -/

namespace W51.EvenClockPair

open W51.WestClockPivots

private theorem xor_exchange (a b c d : Bool) :
    xor a d = xor c b → xor a b = xor c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor_complements (a b : Bool) : xor (!a) (!b) = xor a b := by
  cases a <;> cases b <;> rfl

/-- Removing the first symbol of a parity window and appending a last
symbol changes the parity by the XOR of its two endpoints. -/
theorem xorRange_shift (f : ℕ → Bool) (s m : ℕ) :
    xor (xorRange f s m) (xorRange f (s+1) m) = xor (f s) (f (s+m)) := by
  have split := xorRange_add f s 1 m
  rw [Nat.add_comm 1 m] at split
  change xor (xorRange f s m) (f (s+m)) =
    xor (xor false (f s)) (xorRange f (s+1) m) at split
  have clean : xor false (f s) = f s := by cases f s <;> rfl
  rw [clean] at split
  exact xor_exchange _ _ _ _ split

/-- Two shifted moving-left observation windows on the same genuine
moving-right diagonal through the center at age t. -/
def pairedRay (t m : ℕ) : Bool :=
  xor (whiteParity (W51.WestClockPivots.singleton ((t : ℤ)-2) 0) t m)
    (whiteParity (W51.WestClockPivots.singleton (t : ℤ) 0) (t+1) m)

/-- Exact transport for any physical duration, including zero. -/
theorem pairedRay_endpoints (t m : ℕ) : pairedRay t m =
    xor (Rule30.centerColumn t) (rightTrace (t : ℤ) (t+m)) := by
  have a := singleton_ray ((t : ℤ)-2) 0 t m
  have b := singleton_ray (t : ℤ) 0 (t+1) m
  rw [show ((0 : ℕ) : ℤ)-((t : ℤ)-2)+2*(t : ℤ)-2 = (t : ℤ) by omega,
    Nat.zero_add] at a
  rw [show ((0 : ℕ) : ℤ)-(t : ℤ)+2*((t+1 : ℕ) : ℤ)-2 = (t : ℤ) by omega,
    Nat.zero_add] at b
  rw [pairedRay, a, b, xorRange_shift, xor_complements]
  simp only [rightTrace, sub_self, Rule30.centerColumn]

/-- A dyadic return beyond the sampled depth removes the terminal cell. -/
theorem pairedRay_dyadic (t k : ℕ) (positive : 0 < t) (depth : t ≤ k) :
    pairedRay t (2^k-t) = Rule30.centerColumn t := by
  have grows : k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      have hp : 0 < 2^k := by positivity
      rw [Nat.pow_succ]
      omega
  have white := W51.DyadicAncestors.returned_positive k t positive depth
  change rightTrace (t : ℤ) (2^k) = false at white
  rw [pairedRay_endpoints, show t+(2^k-t)=2^k by omega, white]
  cases Rule30.centerColumn t <;> rfl

/-- One dyadic horizon compares two ages without comparing their terminal bits. -/
theorem common_horizon_mismatch (t p k : ℕ) (positive : 0 < t) (depth : t+p ≤ k) :
    (pairedRay t (2^k-t) ≠ pairedRay (t+p) (2^k-(t+p))) ↔
      Rule30.centerColumn t ≠ Rule30.centerColumn (t+p) := by
  rw [pairedRay_dyadic t k positive (by omega), pairedRay_dyadic (t+p) k (by omega) depth]

end W51.EvenClockPair

/-! A monochromatic right-moving run is determined exactly by the white
interval immediately to its east in the initial row. -/

namespace W51.EastGap

open W51.EvenClockPair

private theorem tick (t : ℕ) (d : ℤ) : rightTrace d (t+1) =
    xor (rightTrace d t) (rightTrace (d-1) t || rightTrace (d-2) t) := by
  simp only [rightTrace, Rule30.state_succ, Rule30.step]
  rw [show ((t+1 : ℕ) : ℤ)-d-1 = (t : ℤ)-d by omega,
    show ((t+1 : ℕ) : ℤ)-d+1 = (t : ℤ)-(d-2) by omega,
    show ((t+1 : ℕ) : ℤ)-d = (t : ℤ)-(d-1) by omega]

private theorem stable (x a b : Bool) : xor x (a || b) = x ↔ a=false ∧ b=false := by
  cases x <;> cases a <;> cases b <;> decide

/-- The bit at depth d remains constant through n updates exactly when the
2n bits immediately to its east are white at the starting time. -/
theorem flat_iff_white (t n : ℕ) (d : ℤ) :
    (∀ i ≤ n, rightTrace d (t+i) = rightTrace d t) ↔
    (∀ j : ℤ, d-2*(n : ℤ) ≤ j → j < d → rightTrace j t = false) := by
  induction n generalizing d with
  | zero =>
    constructor
    · intro _ j lo hi
      omega
    · intro _ i hi
      have e : i = 0 := by omega
      subst i
      rfl
  | succ n ih =>
    constructor
    · intro flat
      have neighbor (i : ℕ) (hi : i ≤ n) :
          rightTrace (d-1) (t+i) = false ∧ rightTrace (d-2) (t+i) = false := by
        have h := (flat (i+1) (by omega)).trans (flat i (by omega)).symm
        rw [show t+(i+1)=(t+i)+1 by omega, tick] at h
        exact (stable _ _ _).mp h
      have start := neighbor 0 (Nat.zero_le n)
      have deeper := (ih (d-2)).mp (fun i hi => (neighbor i hi).2.trans start.2.symm)
      intro j lo hi
      by_cases one : j=d-1
      · subst j
        exact start.1
      by_cases two : j=d-2
      · subst j
        exact start.2
      exact deeper j (by omega) (by omega)
    · intro white
      have a := (ih (d-1)).mpr (fun j lo hi => white j (by omega) (by omega))
      have b := (ih (d-2)).mpr (fun j lo hi => white j (by omega) (by omega))
      have az := white (d-1) (by omega) (by omega)
      have bz := white (d-2) (by omega) (by omega)
      intro i bound
      induction i with
      | zero => rfl
      | succ i prev =>
        rw [show t+(i+1)=(t+i)+1 by omega, tick, a i (by omega), b i (by omega), az, bz]
        exact ((stable _ false false).mpr ⟨rfl,rfl⟩).trans (prev (by omega))

/-- The first change occurs exactly after half the distance to the next
black bit, rounded up. The intervening white sites and one black bit in
the initial row suffice, regardless of more distant cells. -/
theorem first_change (t g : ℕ) (d : ℤ) (hg : 0 < g)
    (black : rightTrace (d-(g : ℤ)) t = true)
    (white : ∀ j : ℤ, d-(g : ℤ) < j → j < d → rightTrace j t = false) :
    (∀ i < (g+1)/2, rightTrace d (t+i) = rightTrace d t) ∧
      rightTrace d (t+(g+1)/2) ≠ rightTrace d t := by
  let L := (g+1)/2
  have hL : 0 < L := by dsimp [L]; omega
  have before (i : ℕ) (hi : i < L) : rightTrace d (t+i) = rightTrace d t := by
    have interval : ∀ j : ℤ, d-2*((L-1 : ℕ) : ℤ) ≤ j → j < d → rightTrace j t = false := by
      intro j lo up
      apply white j _ up
      dsimp [L] at lo
      omega
    exact (flat_iff_white t (L-1) d).mpr interval i (by omega)
  refine ⟨before, ?_⟩
  intro last
  have full : ∀ i ≤ L, rightTrace d (t+i) = rightTrace d t := by
    intro i hi
    by_cases e : i=L
    · subst i
      exact last
    exact before i (by omega)
  have impossible := (flat_iff_white t L d).mp full (d-(g : ℤ))
    (by dsimp [L]; omega) (by omega)
  rw [black] at impossible
  contradiction

/-- An initial eastward search from the physical center locates its first
disagreement with its moving-right characteristic at future ages. -/
theorem center_first_change (t g : ℕ) (hg : 0 < g) (black : Rule30.state t (g : ℤ) = true)
    (empty : ∀ x : ℤ, 0 < x → x < (g : ℤ) → Rule30.state t x = false) :
    (∀ i < (g+1)/2, Rule30.state (t+i) (i : ℤ) = Rule30.centerColumn t) ∧
      Rule30.state (t+(g+1)/2) (((g+1)/2 : ℕ) : ℤ) ≠ Rule30.centerColumn t := by
  have hit : rightTrace ((t : ℤ)-(g : ℤ)) t = true := by
    change Rule30.state t ((t : ℤ)-((t : ℤ)-(g : ℤ))) = true
    rwa [show (t : ℤ)-((t : ℤ)-(g : ℤ)) = (g : ℤ) by omega]
  have blanks (j : ℤ) (lo : (t : ℤ)-(g : ℤ) < j) (up : j < (t : ℤ)) :
      rightTrace j t = false := empty ((t : ℤ)-j) (by omega) (by omega)
  have h := first_change t g (t : ℤ) hg hit blanks
  have canonical (i : ℕ) : rightTrace (t : ℤ) (t+i) = Rule30.state (t+i) (i : ℤ) := by
    unfold rightTrace
    rw [show ((t+i : ℕ) : ℤ)-(t : ℤ) = (i : ℤ) by omega]
  have center : rightTrace (t : ℤ) t = Rule30.centerColumn t := by
    simp only [rightTrace, sub_self, Rule30.centerColumn]
  simpa only [canonical, center] using h

end W51.EastGap

/-! Sharp monochromatic-run bound on a right-moving Rule 30 diagonal.
The initial vacuum realizes the maximum waiting time at every positive depth. -/

namespace W51.RightRun

open W51.DyadicAncestors
open W51.EvenClockPair

private theorem edge (t : ℕ) : actual t 0 = true := by
  simpa only [actual, Nat.cast_zero, sub_zero] using W51.TwoFronts.right_edge t

/-- In every L-update window with 2L≥d, a depth-d diagonal changes.
Otherwise the exact white interval would contain the always-black edge. -/
theorem changes (t L d : ℕ) (positive : 0 < d) (long : d ≤ 2*L) :
    ∃ i ≤ L, actual (t+i) d ≠ actual t d := by
  by_contra! flat
  have white := (W51.EastGap.flat_iff_white t L (d : ℤ)).mp flat 0
    (by omega) (by omega)
  have black : rightTrace 0 t = true := edge t
  rw [black] at white
  contradiction

/-- Before the cone first reaches a positive depth it is white, and it is
black precisely at the first permitted age. The bound on runs is attained. -/
theorem initial_sharp (d : ℕ) (positive : 0 < d) :
    (∀ t < (d+1)/2, actual t d = false) ∧ actual ((d+1)/2) d = true := by
  let L := (d+1)/2
  have hl : 0 < L := by dsimp [L]; omega
  have outside (t : ℕ) (ht : t < L) : actual t d = false := by
    apply W51.Rule30Strip.left_exterior
    dsimp [L] at ht
    omega
  refine ⟨outside, ?_⟩
  obtain ⟨i, hi, ne⟩ := changes 0 L d positive (by dsimp [L]; omega)
  rw [Nat.zero_add, outside 0 hl] at ne
  have last : i=L := by
    by_contra different
    exact ne (outside i (by omega))
  rw [last] at ne
  change actual L d = true
  cases e : actual L d <;> simp_all

/-- A strictly future white cell on the center's moving-right diagonal can be
found within a linear horizon, making the two-ray parity report the true center. -/
theorem short_white_endpoint (t : ℕ) (positive : 0 < t) :
    ∃ m, 0 < m ∧ m ≤ (t+1)/2+1 ∧ rightTrace (t : ℤ) (t+m) = false ∧
      pairedRay t m = Rule30.centerColumn t := by
  let L := (t+1)/2
  have found : ∃ i ≤ L, actual ((t+1)+i) t = false := by
    cases e : actual (t+1) t with
    | false => exact ⟨0, Nat.zero_le _, e⟩
    | true =>
      obtain ⟨i, hi, changeColor⟩ := changes (t+1) L t positive (by dsimp [L]; omega)
      rw [e] at changeColor
      refine ⟨i, hi, ?_⟩
      cases b : actual ((t+1)+i) t <;> simp_all
  obtain ⟨i, hi, white⟩ := found
  have terminal : rightTrace (t : ℤ) (t+(i+1)) = false := by
    rw [show t+(i+1)=(t+1)+i by omega]
    exact white
  refine ⟨i+1, by omega, by change i+1 ≤ L+1; omega, terminal, ?_⟩
  rw [pairedRay_endpoints, terminal]
  cases Rule30.centerColumn t <;> rfl

end W51.RightRun

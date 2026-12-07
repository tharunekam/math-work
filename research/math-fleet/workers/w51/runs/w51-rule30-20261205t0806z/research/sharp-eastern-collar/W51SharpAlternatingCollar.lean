import W51Rule30Line
import W51RightCollar22

namespace W51.SharpAlternatingCollar

open W51.Rule30Line

def East22 (r : Int → Bool) : Prop :=
  ∀ j : Fin 22, r ((j.val:Int)+1) = decide (j.val=5)

def Admissible (r : Int → Bool) : Prop :=
  ∃ m : Fin 10, ∀ j : Fin 22, r ((j.val:Int)+1) = RightCollar.lowBit m.val j.val

private theorem east22_admissible {r : Int → Bool} (h : East22 r) : Admissible r := by
  have base : ∀ j : Fin 22, RightCollar.lowBit 0 j.val = decide (j.val=5) := by decide +kernel
  exact ⟨0, fun j => (h j).trans (base j).symm⟩

private def force (r : Int → Bool) : Nat → Nat → Bool
  | 0, 0 => false
  | 0, j+1 => r ((j : Int)+1)
  | t+1, 0 => decide ((t+1)%2=1)
  | t+1, j+1 =>
    rule (force r t j) (force r t (j+1)) (force r t (j+2))

private theorem force_wall (r : Int → Bool) : RightCollar.Wall (force r) := by
  intro t
  cases t <;> rfl

private theorem force_driven (r : Int → Bool) : RightCollar.Driven (force r) := by
  intro t j
  rfl

private theorem force_white (r : Int → Bool) (collar : Admissible r) (t : Nat) (white : t%2=0) :
    force r t 1 = ether t 1 := by
  obtain ⟨m,hm⟩ := collar
  have value := RightCollar.white_right_mode (force r) (force_driven r) (force_wall r) m
    (fun j => hm j) t white
  exact value.trans (ether_next t white).symm

/-- Combine the actual right initial half with the distributed western ether. -/
private def reference (r : Int → Bool) (t : Nat) (x : Int) : Bool :=
  if x ≤ 0 then ether t x else force r t x.toNat

private theorem nonnegative (r : Int → Bool) (t : Nat) (x : Int) (h : 0≤x) :
    reference r t x = force r t x.toNat := by
  by_cases zero : x=0
  · subst x
    exact (ether_center t).trans ((force_wall r) t).symm
  · simp only [reference, if_neg (show ¬x≤0 by omega)]

private theorem reference_rule (r : Int → Bool) (collar : Admissible r) : IsRule30 (reference r) := by
  intro t x
  by_cases west : x < 0
  · have only_left (j : Int) (hj : j ≤ 0) (t : Nat) :
        reference r t j = ether t j := if_pos hj
    rw [only_left x (by omega), only_left (x-1) (by omega), only_left x (by omega),
      only_left (x+1) (by omega)]
    exact ether_rule t x
  · by_cases zero : x=0
    · subst x
      change ether (t+1) 0 =
        rule (ether t (-1)) (ether t 0) (force r t 1)
      have base := ether_rule t 0
      by_cases white : t%2=0
      · rw [force_white r collar t white]
        exact base
      · have black : ether t 0 = true := (ether_center t).trans (decide_eq_true (by omega))
        simpa only [black, rule, Bool.true_or] using base
    · rw [nonnegative r (t+1) x (by omega), nonnegative r t (x-1) (by omega),
        nonnegative r t x (by omega), nonnegative r t (x+1) (by omega)]
      let j := x.toNat-1
      have left : (x-1).toNat=j := by dsimp [j]; omega
      have mid : x.toNat=j+1 := by dsimp [j]; omega
      have right : (x+1).toNat=j+2 := by dsimp [j]; omega
      rw [left, mid, right]
      rfl

private theorem initial_right (r : Int → Bool) (x : Int) (hx : 0 < x) :
    whole r 0 x = reference r 0 x := by
  rw [nonnegative r 0 x (by omega)]
  let j := x.toNat-1
  have n : x.toNat=j+1 := by dsimp [j]; omega
  have xj : (j:Int)+1=x := by dsimp [j]; omega
  rw [n]
  change r x = r ((j:Int)+1)
  rw [xj]

/-- Every finite prefix is characterized, including the empty one. The full
initial configuration on both sides of the 22-bit collar is unrestricted. -/
theorem admissible_iff (r : Int → Bool) (collar : Admissible r) (N : Nat) :
    (∀ t < N, whole r t 0 = decide (t%2=1)) ↔
    ∀ j < N, r (-(j:Int)) = decide (j%7=1) := by
  have base (t : Nat) : reference r t 0 = decide (t%2=1) := ether_center t
  have eq := prefix_equivalence (u := whole r) (v := reference r) (fun _ _ => rfl)
    (reference_rule r collar) 0 (initial_right r) N
  have initial_west (j : Nat) : reference r 0 (-(j:Int)) = decide (j%7=1) := by
    rw [reference, if_pos (by omega), ether_west]
  simpa only [base, Int.zero_sub, initial_west, whole] using eq

theorem alternating_iff (r : Int → Bool) (collar : East22 r) (N : Nat) :
    (∀ t < N, whole r t 0 = decide (t%2=1)) ↔
    ∀ j < N, r (-(j:Int)) = decide (j%7=1) :=
  admissible_iff r (east22_admissible collar) N

theorem finite_deadline (r : Int → Bool) (collar : East22 r) (B : Nat)
    (white : ∀ j, B ≤ j → r (-(j:Int)) = false) :
    ∃ t ≤ B+6, whole r t 0 ≠ decide (t%2=1) := by
  apply Classical.byContradiction
  intro no
  have good (t : Nat) (ht : t < B+7) : whole r t 0 = decide (t%2=1) := by
    apply Classical.byContradiction
    intro diff
    exact no ⟨t, by omega, diff⟩
  let j := B + ((8-B%7)%7)
  have starts : B ≤ j := by dsimp [j]; omega
  have inside : j < B+7 := by dsimp [j]; omega
  have black : j%7=1 := by dsimp [j]; omega
  have clash := (alternating_iff r collar (B+7)).mp good j inside
  rw [white j starts, decide_eq_true black] at clash
  contradiction


/-- An alternating interval is impossible past the same finite deadline at
any column and any starting time, under the two stated local hypotheses. -/
theorem spacetime_deadline (u : Nat → Int → Bool) (law : IsRule30 u) (A : Nat) (i : Int)
    (B : Nat) (right : ∀ j : Fin 22, u A (i+((j.val:Int)+1)) = decide (j.val=5))
    (left : ∀ j, B ≤ j → u A (i-(j:Int)) = false) :
    ∃ t ≤ B+6, u (A+t) i ≠ decide (t%2=1) := by
  let r := fun z => u A (i+z)
  have input : East22 r := right
  have source (j : Nat) (bound : B ≤ j) : r (-(j:Int))=false := by
    simpa only [r, Int.sub_eq_add_neg] using left j bound
  obtain ⟨t, ht, difference⟩ := finite_deadline r input B source
  exact ⟨t, ht, fun e => difference ((translated u law A i t 0).trans (by simpa using e))⟩

/-- The finite configuration with q western particles and one eastern particle at +6. -/
def comb (q : Nat) (x : Int) : Bool :=
  if x < 0 then decide ((-x).toNat ≤ 7*q ∧ (-x).toNat%7=1) else decide (x=6)

private theorem comb_collar (q : Nat) : East22 (comb q) := by
  intro j
  rw [comb, if_neg (by omega)]
  by_cases h : j.val=5
  · simp only [decide_eq_true h, decide_eq_true (show ((j.val:Int)+1)=6 by omega)]
  · simp only [decide_eq_false h, decide_eq_false (show ((j.val:Int)+1)≠6 by omega)]

private theorem comb_initial (q j : Nat) : comb q (-(j:Int)) =
    decide (j≤7*q ∧ j%7=1) := by
  cases j with
  | zero => simp [comb]
  | succ j =>
    rw [comb, if_pos (by omega)]
    simp

theorem comb_support (q : Nat) (x : Int) :
    comb q x = true ↔ x=6 ∨ ∃ k : Nat, k<q ∧ x=-(7*(k:Int)+1) := by
  by_cases h : x<0
  · rw [comb, if_pos h, decide_eq_true_eq]
    constructor
    · rintro ⟨small, rem⟩
      exact Or.inr ⟨(-x).toNat/7, by omega, by omega⟩
    · rintro (e | ⟨k, small, e⟩) <;> omega
  · rw [comb, if_neg h, decide_eq_true_eq]
    constructor
    · exact Or.inl
    · rintro (e | ⟨k, _, e⟩)
      · exact e
      · omega

theorem comb_lifetime (q : Nat) :
    (∀ t < 7*q+1, whole (comb q) t 0 = decide (t%2=1)) ∧
      whole (comb q) (7*q+1) 0 ≠ decide ((7*q+1)%2=1) := by
  have prefix : ∀ t < 7*q+1, whole (comb q) t 0 = decide (t%2=1) := by
    apply (alternating_iff (comb q) (comb_collar q) _).mpr
    intro j within
    simp only [comb_initial, show j≤7*q by omega, true_and]
  refine ⟨prefix, ?_⟩
  intro same
  have longer (t : Nat) (ht : t < 7*q+2) : whole (comb q) t 0 = decide (t%2=1) := by
    by_cases last : t=7*q+1
    · simpa only [last] using same
    · exact prefix t (by omega)
  have impossible := (alternating_iff (comb q) (comb_collar q) (7*q+2)).mp longer (7*q+1) (by omega)
  rw [comb_initial, decide_eq_false (by omega), decide_eq_true (by omega)] at impossible
  contradiction

/-- Deadlines with additive constant six are attained at all tail starts B=7n+2. -/
theorem deadline_attained (n : Nat) :
    ∃ r : Int → Bool, East22 r ∧
      (∀ j, 7*n+2 ≤ j → r (-(j:Int))=false) ∧
      (∀ t < 7*n+8, whole r t 0 = decide (t%2=1)) ∧
      whole r (7*n+8) 0 ≠ decide ((7*n+8)%2=1) := by
  refine ⟨comb (n+1), comb_collar (n+1), ?_, ?_⟩
  · intro j h
    rw [comb_initial]
    exact decide_eq_false (by omega)
  · simpa only [show 7*(n+1)+1=7*n+8 by omega] using comb_lifetime (n+1)

#print axioms admissible_iff
#print axioms alternating_iff
#print axioms finite_deadline
#print axioms spacetime_deadline
#print axioms comb_support
#print axioms comb_lifetime
#print axioms deadline_attained
end W51.SharpAlternatingCollar

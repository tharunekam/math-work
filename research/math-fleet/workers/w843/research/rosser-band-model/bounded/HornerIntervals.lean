import HornerCertificate

/-! Exact evaluation of a rounded Horner cell from a suffix of its original
descending list of indices. Any earlier accumulator in a certified positive
interval gives the same answer when both endpoints round to that answer. -/

namespace Fleet687.Rosser.Horner

private theorem ceil_mono {a b : Nat} (h : a ≤ b) (d : Nat) :
    ceiling a d ≤ ceiling b d := by
  unfold ceiling
  cases d with
  | zero => simp
  | succ d =>
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr
    exact (Nat.div_mul_le_self (a+(d+1)-1) (d+1)).trans (by omega)

private theorem ceil_upper {a d limit : Nat} (hd : 0 < d) (h : a ≤ limit*d) :
    ceiling a d ≤ limit := by
  apply Nat.le_of_lt_succ
  unfold ceiling
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.succ_mul]
  omega

private theorem ceil_positive {a d : Nat} (hd : 0 < d) (ha : 0 < a) :
    1 ≤ ceiling a d := by
  unfold ceiling
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [Nat.one_mul]
  omega

def roundedStep (prior : Nat → Nat) (d k v : Nat) : Nat :=
  prior k + ceiling (139*v) (d*(k+1))

private theorem step_mono (prior : Nat → Nat) (d k : Nat) {v w : Nat} (h : v ≤ w) :
    roundedStep prior d k v ≤ roundedStep prior d k w :=
  Nat.add_le_add_left (ceil_mono (Nat.mul_le_mul_left 139 h) (d*(k+1))) _

theorem step_interval (prior : Nat → Nat) (d P L : Nat) (hd : 0 < d)
    (prior_bound : ∀ k, prior k ≤ P) (hPL : P ≤ L)
    (invariant : 139*L ≤ (L-P)*d) (k v : Nat) (hv : 1 ≤ v ∧ v ≤ L) :
    1 ≤ roundedStep prior d k v ∧ roundedStep prior d k v ≤ L := by
  have positiveDen : 0 < d*(k+1) := Nat.mul_pos hd (Nat.succ_pos k)
  have positiveTerm := ceil_positive positiveDen (Nat.mul_pos (by decide : 0 < 139) hv.1)
  have denominator : d ≤ d*(k+1) := by
    calc
      d = d*1 := (Nat.mul_one d).symm
      _ ≤ d*(k+1) := Nat.mul_le_mul_left d (Nat.succ_le_succ (Nat.zero_le k))
  have term := ceil_upper positiveDen ((Nat.mul_le_mul_left 139 hv.2).trans
    (invariant.trans (Nat.mul_le_mul_left (L-P) denominator)))
  have hprior := prior_bound k
  unfold roundedStep
  omega

def steps (prior : Nat → Nat) (d : Nat) (order : List Nat) (v : Nat) : Nat :=
  order.foldl (fun value k => roundedStep prior d k value) v

private theorem steps_mono (prior : Nat → Nat) (d : Nat) (order : List Nat) {a b : Nat}
    (h : a ≤ b) : steps prior d order a ≤ steps prior d order b := by
  induction order generalizing a b with
  | nil => exact h
  | cons k ks ih =>
    apply ih
    exact step_mono prior d k h

private theorem steps_bound (prior : Nat → Nat) (d L : Nat)
    (stable : ∀ k v, 1 ≤ v ∧ v ≤ L →
      1 ≤ roundedStep prior d k v ∧ roundedStep prior d k v ≤ L)
    (order : List Nat) {v : Nat} (inside : 1 ≤ v ∧ v ≤ L) :
    1 ≤ steps prior d order v ∧ steps prior d order v ≤ L := by
  induction order generalizing v with
  | nil => exact inside
  | cons k ks ih =>
    apply ih
    exact stable k v inside

private theorem same_steps (prior witness : Nat → Nat) (d : Nat) (order : List Nat)
    (same : ∀ k ∈ order, prior k = witness k) (v : Nat) :
    steps prior d order v = steps witness d order v := by
  induction order generalizing v with
  | nil => rfl
  | cons k ks ih =>
    have hk := same k (List.mem_cons_self ..)
    have ht : ∀ z ∈ ks, prior z = witness z :=
      fun z hz => same z (List.mem_cons_of_mem _ hz)
    change steps prior d ks (prior k + _) = steps witness d ks (witness k + _)
    rw [hk]
    apply ih
    exact ht

private theorem fold_reindex (f : Nat → Nat) (step : Nat → Nat → Nat) (order : List Nat)
    (v : Nat) :
    (order.map f).foldl (fun value k => step k value) v =
      order.foldl (fun value i => step (f i) value) v := by
  induction order generalizing v with
  | nil => rfl
  | cons i is ih => exact ih _

def firstOrder (D j index : Nat) : List Nat :=
  let rank := firstRank D (j+1) (index%2) (index/2)
  (List.range rank).map (fun offset => rank-1-offset)

def parentValue (D j index : Nat) (previous : Array Nat) (k : Nat) : Nat :=
  previous[2*min D (index/2+k*(j+1))+(index%2+k)%2]!

def finish (d value : Nat) : Nat := ceiling (value*d) (d-139)

theorem cell_as_steps (D unit j : Nat) (previous : Array Nat) (index : Nat) :
    cell D unit j previous index =
      finish (125*j) (steps (parentValue D j index previous) (125*j) (firstOrder D j index) unit) := by
  let rank := firstRank D (j+1) (index%2) (index/2)
  exact congrArg (finish (125*j)) (fold_reindex (fun k => rank-1-k)
    (roundedStep (parentValue D j index previous) (125*j)) (List.range rank) unit).symm

private theorem finish_mono (d : Nat) {a b : Nat} (h : a ≤ b) : finish d a ≤ finish d b :=
  ceil_mono (Nat.mul_le_mul_right d h) (d-139)

/-- Only the retained predecessor cells need exact values. A uniform bound suffices for
all remaining positions in the incoming row. The two finite computations may coincide
because each Horner stage rounds upward to a natural number. -/
theorem cell_of_interval (D unit j index P L answer : Nat) (previous : Array Nat)
    (witness : Nat → Nat) (ignored kept : List Nat)
    (order : firstOrder D j index = ignored ++ kept)
    (hd : 0 < 125*j) (prior : ∀ k, parentValue D j index previous k ≤ P)
    (hPL : P ≤ L) (invariant : 139*L ≤ (L-P)*(125*j))
    (initial : 1 ≤ unit ∧ unit ≤ L)
    (known : ∀ k ∈ kept, parentValue D j index previous k = witness k)
    (low : finish (125*j) (steps witness (125*j) kept 1) = answer)
    (high : finish (125*j) (steps witness (125*j) kept L) = answer) :
    cell D unit j previous index = answer := by
  let read := parentValue D j index previous
  let d := 125*j
  have middle := steps_bound read d L (step_interval read d P L hd prior hPL invariant) ignored initial
  have ll := finish_mono d (steps_mono read d kept middle.1)
  have hh := finish_mono d (steps_mono read d kept middle.2)
  have evalCell : cell D unit j previous index =
      finish d (steps read d kept (steps read d ignored unit)) := by
    rw [cell_as_steps, order]
    exact congrArg (finish d) (List.foldl_append
      (f := fun v k => roundedStep read d k v) (b := unit) (l := ignored) (l' := kept))
  rw [same_steps read witness d kept known 1, low] at ll
  rw [same_steps read witness d kept known L, high] at hh
  exact evalCell.trans (Nat.le_antisymm hh ll)

/-- Try a fixed number of terms. The full original cell is retained whenever
the integer endpoint values differ. -/
def shortCell (D unit j index L width : Nat) (previous : Array Nat) : Nat :=
  let order := firstOrder D j index
  if order.length ≤ 2*width then cell D unit j previous index else
    let kept := order.drop (order.length-width)
    let prior := parentValue D j index previous
    let d := 125*j
    let low := finish d (steps prior d kept 1)
    let high := finish d (steps prior d kept L)
    if low = high then low else cell D unit j previous index

theorem shortCell_eq (D unit j index P L width : Nat) (previous : Array Nat)
    (hd : 0 < 125*j) (prior : ∀ k, parentValue D j index previous k ≤ P)
    (hPL : P ≤ L) (invariant : 139*L ≤ (L-P)*(125*j))
    (initial : 1 ≤ unit ∧ unit ≤ L) :
    shortCell D unit j index L width previous = cell D unit j previous index := by
  let order := firstOrder D j index
  let kept := order.drop (order.length-width)
  let ignored := order.take (order.length-width)
  let read := parentValue D j index previous
  let low := finish (125*j) (steps read (125*j) kept 1)
  let high := finish (125*j) (steps read (125*j) kept L)
  change (if order.length ≤ 2*width then cell D unit j previous index else
    (if low = high then low else cell D unit j previous index)) = _
  by_cases small : order.length ≤ 2*width
  · rw [if_pos small]
  rw [if_neg small]
  by_cases equal : low = high
  · rw [if_pos equal]
    apply Eq.symm
    apply cell_of_interval D unit j index P L low previous read ignored kept
      (List.take_append_drop ..).symm hd prior hPL invariant initial
    · intro k _
      rfl
    · rfl
    · exact equal.symm
  · rw [if_neg equal]

def shortBand (D unit j L width : Nat) (previous : Array Nat) : Array Nat :=
  ((List.range (2*(D+1))).map (fun i => shortCell D unit j i L width previous)).toArray

theorem shortBand_eq (D unit j P L width : Nat) (previous : Array Nat) (hd : 0 < 125*j)
    (prior : ∀ i k, parentValue D j i previous k ≤ P)
    (hPL : P ≤ L) (invariant : 139*L ≤ (L-P)*(125*j))
    (initial : 1 ≤ unit ∧ unit ≤ L) :
    shortBand D unit j L width previous = band D unit j previous := by
  exact congrArg (fun f : Nat → Nat => ((List.range (2*(D+1))).map f).toArray)
    (funext fun i => shortCell_eq D unit j i P L width previous hd (prior i) hPL invariant initial)

def boundedParents (D P : Nat) (previous : Array Nat) : Bool :=
  (List.range (2*(D+1))).all (fun index => decide (previous[index]! ≤ P))

private theorem parentValue_le (D j P : Nat) (previous : Array Nat)
    (h : boundedParents D P previous = true) (i k : Nat) :
    parentValue D j i previous k ≤ P := by
  have cost := Nat.min_le_left D (i/2+k*(j+1))
  have parity := Nat.mod_lt (i%2+k) (by decide : 0 < 2)
  have inside : 2*min D (i/2+k*(j+1))+(i%2+k)%2 < 2*(D+1) := by omega
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr inside))

/-- A universally correct alternative implementation. Invalid suggested bounds
or an interval that fails to collapse trigger the original full computation. -/
def certifiedBand (D unit j P L width : Nat) (previous : Array Nat) : Array Nat :=
  if 0 < 125*j ∧ P ≤ L ∧ 139*L ≤ (L-P)*(125*j) ∧
      1 ≤ unit ∧ unit ≤ L ∧ boundedParents D P previous = true
  then shortBand D unit j L width previous
  else band D unit j previous

theorem certifiedBand_eq (D unit j P L width : Nat) (previous : Array Nat) :
    certifiedBand D unit j P L width previous = band D unit j previous := by
  unfold certifiedBand
  split
  next valid =>
    rcases valid with ⟨hd, hPL, invariant, unitPositive, unitBounded, parentBound⟩
    exact shortBand_eq D unit j P L width previous hd (parentValue_le D j P previous parentBound)
      hPL invariant ⟨unitPositive, unitBounded⟩
  next => rfl

end Fleet687.Rosser.Horner

#print axioms Fleet687.Rosser.Horner.step_interval
#print axioms Fleet687.Rosser.Horner.cell_as_steps
#print axioms Fleet687.Rosser.Horner.cell_of_interval
#print axioms Fleet687.Rosser.Horner.shortCell_eq
#print axioms Fleet687.Rosser.Horner.shortBand_eq
#print axioms Fleet687.Rosser.Horner.certifiedBand_eq

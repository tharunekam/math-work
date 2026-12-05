namespace W99.StrongFilter.W43
open SevenHigh

private def anchorLabel (c p : Nat) := (p+1) % c == 0
private def threeLabel (o : List Nat) (p : Nat) := noOpen o p && (p+1)%3 == 0
private def twoLabel (o : List Nat) (p : Nat) := noOpen o p && (p+1)%3 != 0

private theorem firstAt_w43 (v : Nat) (test : Nat → Bool) (xs : List Nat) :
    W99.StrongFilter.firstAt v test xs = SevenHigh.firstAt v test xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    cases ht : test p <;> simp [W99.StrongFilter.firstAt, SevenHigh.firstAt, ht, ih]

private theorem num_w43 (x xs o : List Nat) (v : Nat) :
    strongNum v (SevenHighStrong.threeCapacity x) o anchorLabel (threeLabel o) (twoLabel o) xs =
    SevenHighStrong.classNumerator x xs o v * (3 * (twoCut xs o v + 1)) := by
  simp only [strongNum, anchorNum, SevenHighStrong.classNumerator, succProd, List.map_map,
    Function.comp_def, firstAt_w43, anchorCut, threeCut, twoCut]
  rfl

private theorem den_w43 (x xs o : List Nat) (v : Nat) :
    strongDen v (SevenHighStrong.threeCapacity x) o anchorLabel (threeLabel o) (twoLabel o) xs =
    SevenHighStrong.classDenominator x xs o v * (3 * twoCut xs o v - 5) := by
  simp only [strongDen, anchorDen, SevenHighStrong.classDenominator, precProd, List.map_map,
    Function.comp_def, firstAt_w43, anchorCut, threeCut, twoCut]
  rfl

private abbrev leftFactor (x : List Nat) := (2^256+1)*2188*succProd x
private abbrev rightFactor (x : List Nat) := 2*2^256*2187*x.prod

def checkList (x : List Nat) (l v : Nat) (xs : List Nat) : Bool :=
  let o := opens x
  let t := twoCut xs o v
  decide (5 ≤ l ∧ l ≤ v) &&
    Nat.blt (leftFactor x * SevenHighStrong.classNumerator x xs o v * (3*(t+1)))
      (rightFactor x * SevenHighStrong.classDenominator x xs o v * (3*t-5))

private theorem checkList_eq (x : List Nat) (l v : Nat) (xs : List Nat) :
    checkList x l v xs = (decide (5 ≤ l ∧ l ≤ v) &&
      Nat.blt (leftFactor x * strongNum v (SevenHighStrong.threeCapacity x) (opens x)
        anchorLabel (threeLabel (opens x)) (twoLabel (opens x)) xs)
        (rightFactor x * strongDen v (SevenHighStrong.threeCapacity x) (opens x)
        anchorLabel (threeLabel (opens x)) (twoLabel (opens x)) xs)) := by
  simp only [checkList, num_w43, den_w43, Nat.mul_assoc]

theorem checkList_filter (x xs : List Nat) (l v : Nat) (keep : Nat → Bool)
    (hx : ∀ p ∈ xs, l ≤ p) (h : checkList x l v xs = true) :
    checkList x l v (xs.filter keep) = true := by
  have side : decide (5 ≤ l ∧ l ≤ v) = true := (Bool.and_eq_true_iff.mp h).1
  have bounds : 5 ≤ l ∧ l ≤ v := of_decide_eq_true side
  rw [checkList_eq] at h ⊢
  exact guard_filter (leftFactor x) (rightFactor x) v (SevenHighStrong.threeCapacity x)
    (opens x) anchorLabel (threeLabel (opens x)) (twoLabel (opens x)) keep xs
    (decide (5 ≤ l ∧ l ≤ v)) (Nat.le_trans bounds.1 bounds.2)
    (fun p hp => Nat.le_trans bounds.1 (hx p hp)) h

open W99.ResidualScreen

theorem withScreen_of_zero (f : Nat → Bool) (x : List Nat) (l v : Nat)
    (h : SevenHighStrong.sharpOkWith zeroScreen x l v = true) :
    SevenHighStrong.sharpOkWith f x l v = true := by
  change checkList x l v (possibleRootsWith zeroScreen x l v) = true at h
  change checkList x l v (possibleRootsWith f x l v) = true
  rw [roots_filter f x l v]
  apply checkList_filter x _ l v _ _ h
  intro p hp
  have hp' := (List.mem_filter.mp hp).2
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hp').1

theorem production_of_zero (x : List Nat) (l v : Nat)
    (h : SevenHighStrong.sharpOkWith zeroScreen x l v = true) :
    SevenHighStrong.sharpOk x l v = true :=
  withScreen_of_zero Row6.FermatComposite.composite235 x l v h

/-- Transfer an entire empty-child node, including its lower branching window. -/
theorem empty_node_of_zero (f : Nat → Bool) (x : List Nat) (n u v : Nat)
    (h : SevenHighStrong.sharpCheckWith zeroScreen [] 1 x n (.node u v []) = true) :
    SevenHighStrong.sharpCheckWith f [] 1 x n (.node u v []) = true := by
  simp only [SevenHighStrong.sharpCheckWith, List.any_nil, List.all_nil,
    Bool.or_false, Bool.and_true] at h ⊢
  obtain ⟨hg, hb⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨withScreen_of_zero f x u v hg, ?_⟩
  rcases Bool.or_eq_true_iff.mp hb with hn | hclear
  · exact Bool.or_eq_true_iff.mpr (Or.inl hn)
  · apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro p hp
    have hz := List.all_eq_true.mp hclear p hp
    rw [skip_or f, hz]
    rfl

theorem production_empty_of_zero (x : List Nat) (n u v : Nat)
    (h : SevenHighStrong.sharpCheckWith zeroScreen [] 1 x n (.node u v []) = true) :
    SevenHighStrong.sharpCheck [] 1 x n (.node u v []) = true :=
  empty_node_of_zero Row6.FermatComposite.composite235 x n u v h

#print axioms checkList_filter
#print axioms production_of_zero
#print axioms production_empty_of_zero
end W99.StrongFilter.W43

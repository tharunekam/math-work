import Std

/-! Finite certificates for the ordered four-against-four relation.

A label is one of eight coordinates, numbered from zero. Labels 0–3
supply the positive side of the relation and 4–7 the negative side.
An order mask marks the positions of the four positive labels.
Each side is numbered in increasing order of position.

Triple sums below enumerate three mark indices in nondecreasing order,
with repetitions. The arithmetic check sorts their integer values by
merge sort and compares adjacent values. The permutation theorem passes
distinctness back to the original list of sums. -/

namespace W872SeedTemplates

structure Site where
  p : Nat
  q : Nat
  r : Nat
deriving DecidableEq

structure Template where
  orderMask : Nat
  deletionMask : Nat
  sites : List Site
deriving DecidableEq

private def labels := List.range 8

private def positions (m : Nat) : List Nat :=
  labels.filter (m.testBit ·) ++ labels.filter (fun i => !(m.testBit i))

/-- A normalized order starts on the positive side, uses four labels of
each sign and has proper prefixes with both signs of excess. -/
def eligibleOrder (m : Nat) : Bool :=
  let left := labels.filter (m.testBit ·)
  let prefixes := (List.range 7).map (· + 1)
  let doubledCount := fun j => 2 * (left.filter (fun i => decide (i < j))).length
  decide (m < 256) && m.testBit 0 && (left.length == 4) &&
    prefixes.any (fun j => decide (doubledCount j < j)) &&
    prefixes.any (fun j => decide (j < doubledCount j))

def middleSite (m : Nat) (s : Site) : Prop :=
  let pos := positions m
  s.p < s.q ∧ s.q < 8 ∧ s.r < 8 ∧
    ((s.q < 4 ∧ 4 ≤ s.r) ∨ (4 ≤ s.p ∧ s.r < 4)) ∧
    pos[s.p]?.getD 8 < pos[s.r]?.getD 8 ∧ pos[s.r]?.getD 8 < pos[s.q]?.getD 8

instance (m : Nat) (s : Site) : Decidable (middleSite m s) := by
  unfold middleSite
  infer_instance

/-- Eliminate coordinate 7 using the relation and encode the other
seven coordinates in base 32. The eighth basis value equals the sum
of the first four values minus the next three. -/
def oldCode : Nat → Int
  | 0 => 1
  | 1 => 32
  | 2 => 1024
  | 3 => 32768
  | 4 => 1048576
  | 5 => 33554432
  | 6 => 1073741824
  | 7 => 1 + 32 + 1024 + 32768 - 1048576 - 33554432 - 1073741824
  | _ => 0

def siteCode (s : Site) : Int := oldCode s.p + oldCode s.q - oldCode s.r

def kept (t : Template) : List Nat :=
  labels.filter (fun i => !(t.deletionMask.testBit i))

def prototype (t : Template) : List Int :=
  (kept t).map oldCode ++ t.sites.map siteCode

private def pairSums : List Int → List Int
  | [] => []
  | x :: xs => (x :: xs).map (fun y => x + y) ++ pairSums xs

def tripleSums : List Int → List Int
  | [] => []
  | x :: xs => (pairSums (x :: xs)).map (fun y => x + y) ++ tripleSums xs

private def strict : List Int → Bool
  | a :: b :: xs => decide (a < b) && strict (b :: xs)
  | _ => true

private theorem strict_pairwise (xs : List Int) :
    strict xs = true → xs.Pairwise (· < ·) := by
  induction xs with
  | nil => intro _; exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => intro _; simp
    | cons b ys =>
      intro h
      change (decide (a < b) && strict (b :: ys)) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hb := ih h.2
      apply List.pairwise_cons.mpr
      constructor
      · intro c hc
        rcases List.mem_cons.mp hc with e | e
        · exact e.symm ▸ h.1
        · exact Int.lt_trans h.1 ((List.pairwise_cons.mp hb).1 c e)
      · exact hb

/- Both recursive functions use structural recursion on natural-number
fuel so the closed certificates reduce in the kernel. Any amount of
fuel gives a permutation, even when it is too small to finish sorting. -/
private def mergeFuel : Nat → List Int → List Int → List Int
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeFuel n xs (y :: ys)
    else y :: mergeFuel n (x :: xs) ys

private theorem mergeFuel_perm (n : Nat) (xs ys : List Int) :
    (mergeFuel n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => exact .refl _
  | succ n ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons y ys =>
        by_cases h : x ≤ y
        · simpa only [mergeFuel, if_pos h, List.cons_append] using
            (ih xs (y :: ys)).cons x
        · simp only [mergeFuel, if_neg h]
          exact List.perm_cons_append_cons y (ih (x :: xs) ys)

private def sortFuel : Nat → List Int → List Int
  | 0, xs => xs
  | n + 1, xs =>
    let mid := xs.length / 2
    mergeFuel xs.length (sortFuel n (xs.take mid)) (sortFuel n (xs.drop mid))

private theorem sortFuel_perm (n : Nat) (xs : List Int) :
    (sortFuel n xs).Perm xs := by
  induction n generalizing xs with
  | zero => exact .refl _
  | succ n ih =>
    let mid := xs.length / 2
    change (mergeFuel xs.length (sortFuel n (xs.take mid))
      (sortFuel n (xs.drop mid))).Perm xs
    have hp := (mergeFuel_perm xs.length (sortFuel n (xs.take mid))
      (sortFuel n (xs.drop mid))).trans ((ih (xs.take mid)).append (ih (xs.drop mid)))
    simpa only [List.take_append_drop] using hp

private def ordered (xs : List Int) : List Int := sortFuel 8 xs

private theorem nodup_of_sorted (xs : List Int) (h : strict (ordered xs) = true) :
    xs.Nodup := by
  have hp : (ordered xs).Perm xs := sortFuel_perm 8 xs
  exact hp.nodup_iff.mp ((strict_pairwise (ordered xs) h).imp
    (fun hij => Int.ne_of_lt hij))

private def coord (s : Site) (i : Nat) : Int :=
  (if s.p = i then 1 else 0) + (if s.q = i then 1 else 0) -
    (if s.r = i then 1 else 0)

private def relation (i : Nat) : Int := if i < 4 then 1 else -1

/-- Twice the transport cost at the displayed integral multiple of
the relation. A witness of cost at most four certifies quotient
distance at most two. -/
def twiceCostAt (s t : Site) (k : Int) : Nat :=
  (labels.map (fun i => (coord s i - coord t i - k * relation i).natAbs)).sum

private def close (s t : Site) : Bool :=
  ([-2, -1, 0, 1, 2] : List Int).any (fun k => decide (twiceCostAt s t k ≤ 4))

structure Good (t : Template) : Prop where
  eligible : eligibleOrder t.orderMask = true
  deletionInRange : t.deletionMask < 256
  keptCount : (kept t).length = 4
  insertedCount : t.sites.length = 5
  middle : ∀ s ∈ t.sites, middleSite t.orderMask s
  nineMarks : (prototype t).length = 9
  sumCount : (tripleSums (prototype t)).length = 165
  distinctSums : (tripleSums (prototype t)).Nodup
  near : ∀ s ∈ t.sites, ∀ r ∈ t.sites, ∃ k : Int, twiceCostAt s r k ≤ 4

private theorem certify (t : Template)
    (horder : eligibleOrder t.orderMask = true)
    (hdel : t.deletionMask < 256)
    (hkeep : (kept t).length = 4)
    (hnew : t.sites.length = 5)
    (hmid : t.sites.all (fun s => decide (middleSite t.orderMask s)) = true)
    (hnine : (prototype t).length = 9)
    (hcount : (tripleSums (prototype t)).length = 165)
    (hsums : strict (ordered (tripleSums (prototype t))) = true)
    (hnear : t.sites.all (fun s => t.sites.all (close s)) = true) :
    Good t := by
  refine ⟨horder, hdel, hkeep, hnew, ?_, hnine, hcount,
    nodup_of_sorted _ hsums, ?_⟩
  · intro s hs
    exact of_decide_eq_true ((List.all_eq_true.mp hmid) s hs)
  · intro s hs r hr
    have h := (List.all_eq_true.mp ((List.all_eq_true.mp hnear) s hs)) r hr
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
    exact ⟨k, of_decide_eq_true hk⟩

/-- LRRLLLRR. -/
def seed57 : Template := ⟨57, 83, [⟨0, 1, 4⟩, ⟨0, 2, 4⟩, ⟨0, 3, 5⟩, ⟨4, 6, 3⟩, ⟨4, 7, 3⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed57_good : Good seed57 :=
  certify seed57 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRRLLRLR. -/
def seed89 : Template := ⟨89, 15, [⟨0, 1, 4⟩, ⟨0, 3, 5⟩, ⟨1, 3, 6⟩, ⟨4, 7, 3⟩, ⟨5, 7, 1⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed89_good : Good seed89 :=
  certify seed89 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LLRRRLLR. -/
def seed99 : Template := ⟨99, 53, [⟨0, 2, 4⟩, ⟨1, 2, 4⟩, ⟨4, 7, 3⟩, ⟨5, 7, 2⟩, ⟨6, 7, 2⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed99_good : Good seed99 :=
  certify seed99 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRLRRLLR. -/
def seed101 : Template := ⟨101, 15, [⟨0, 1, 4⟩, ⟨0, 2, 5⟩, ⟨1, 2, 5⟩, ⟨4, 7, 2⟩, ⟨4, 7, 3⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed101_good : Good seed101 :=
  certify seed101 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRRLRLLR. -/
def seed105 : Template := ⟨105, 15, [⟨0, 1, 4⟩, ⟨0, 2, 5⟩, ⟨1, 2, 6⟩, ⟨4, 7, 2⟩, ⟨5, 7, 1⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed105_good : Good seed105 :=
  certify seed105 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRRRLLLR. -/
def seed113 : Template := ⟨113, 23, [⟨0, 1, 4⟩, ⟨0, 1, 5⟩, ⟨0, 2, 6⟩, ⟨0, 3, 6⟩, ⟨6, 7, 1⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed113_good : Good seed113 :=
  certify seed113 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LLLRRRRL. -/
def seed135 : Template := ⟨135, 57, [⟨0, 3, 4⟩, ⟨0, 3, 5⟩, ⟨0, 3, 6⟩, ⟨1, 3, 4⟩, ⟨2, 3, 7⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed135_good : Good seed135 :=
  certify seed135 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LLRLRRRL. -/
def seed139 : Template := ⟨139, 43, [⟨0, 2, 4⟩, ⟨0, 3, 5⟩, ⟨0, 3, 6⟩, ⟨1, 3, 4⟩, ⟨2, 3, 7⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed139_good : Good seed139 :=
  certify seed139 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRLLRRRL. -/
def seed141 : Template := ⟨141, 27, [⟨0, 3, 4⟩, ⟨1, 3, 5⟩, ⟨2, 3, 6⟩, ⟨4, 5, 2⟩, ⟨4, 6, 1⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed141_good : Good seed141 :=
  certify seed141 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LLRRLRRL. -/
def seed147 : Template := ⟨147, 23, [⟨0, 2, 5⟩, ⟨0, 3, 4⟩, ⟨0, 3, 6⟩, ⟨2, 3, 7⟩, ⟨4, 6, 2⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed147_good : Good seed147 :=
  certify seed147 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRLRLRRL. -/
def seed149 : Template := ⟨149, 15, [⟨0, 2, 5⟩, ⟨1, 2, 5⟩, ⟨2, 3, 6⟩, ⟨4, 6, 1⟩, ⟨4, 7, 2⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed149_good : Good seed149 :=
  certify seed149 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRRLLRRL. -/
def seed153 : Template := ⟨153, 23, [⟨0, 1, 4⟩, ⟨0, 2, 5⟩, ⟨0, 3, 4⟩, ⟨0, 3, 6⟩, ⟨4, 6, 2⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed153_good : Good seed153 :=
  certify seed153 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LLRRRLRL. -/
def seed163 : Template := ⟨163, 23, [⟨0, 2, 4⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨1, 2, 6⟩, ⟨2, 3, 7⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed163_good : Good seed163 :=
  certify seed163 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRLRRLRL. -/
def seed165 : Template := ⟨165, 23, [⟨0, 1, 4⟩, ⟨0, 2, 4⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨1, 2, 6⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed165_good : Good seed165 :=
  certify seed165 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRRLRLRL. -/
def seed169 : Template := ⟨169, 15, [⟨0, 1, 4⟩, ⟨0, 2, 5⟩, ⟨1, 2, 6⟩, ⟨4, 7, 2⟩, ⟨5, 7, 1⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed169_good : Good seed169 :=
  certify seed169 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRRRLLRL. -/
def seed177 : Template := ⟨177, 23, [⟨0, 1, 4⟩, ⟨0, 1, 5⟩, ⟨0, 2, 6⟩, ⟨0, 3, 6⟩, ⟨6, 7, 1⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed177_good : Good seed177 :=
  certify seed177 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LLRRRRLL. -/
def seed195 : Template := ⟨195, 53, [⟨0, 2, 4⟩, ⟨0, 2, 5⟩, ⟨0, 2, 6⟩, ⟨0, 3, 7⟩, ⟨1, 2, 7⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed195_good : Good seed195 :=
  certify seed195 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRLRRRLL. -/
def seed197 : Template := ⟨197, 23, [⟨0, 1, 4⟩, ⟨0, 2, 4⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨1, 2, 6⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed197_good : Good seed197 :=
  certify seed197 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRRLRRLL. -/
def seed201 : Template := ⟨201, 23, [⟨0, 1, 4⟩, ⟨0, 1, 5⟩, ⟨0, 2, 4⟩, ⟨0, 3, 6⟩, ⟨1, 2, 6⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed201_good : Good seed201 :=
  certify seed201 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRRRLRLL. -/
def seed209 : Template := ⟨209, 23, [⟨0, 1, 4⟩, ⟨0, 1, 5⟩, ⟨0, 2, 4⟩, ⟨0, 3, 7⟩, ⟨1, 2, 7⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed209_good : Good seed209 :=
  certify seed209 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- LRRRRLLL. -/
def seed225 : Template := ⟨225, 51, [⟨0, 1, 4⟩, ⟨0, 1, 5⟩, ⟨0, 1, 6⟩, ⟨0, 2, 4⟩, ⟨0, 3, 7⟩]⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem seed225_good : Good seed225 :=
  certify seed225 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

def witnesses : List Template :=
  [seed57, seed89, seed99, seed101, seed105, seed113, seed135, seed139, seed141, seed147, seed149, seed153, seed163, seed165, seed169, seed177, seed195, seed197, seed201, seed209, seed225]

theorem witness_count : witnesses.length = 21 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem covers_eligible_orders :
    witnesses.map Template.orderMask = (List.range 256).filter eligibleOrder := by decide

theorem all_witnesses_good {t : Template} (ht : t ∈ witnesses) : Good t := by
  simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed57_good
  · exact seed89_good
  · exact seed99_good
  · exact seed101_good
  · exact seed105_good
  · exact seed113_good
  · exact seed135_good
  · exact seed139_good
  · exact seed141_good
  · exact seed147_good
  · exact seed149_good
  · exact seed153_good
  · exact seed163_good
  · exact seed165_good
  · exact seed169_good
  · exact seed177_good
  · exact seed195_good
  · exact seed197_good
  · exact seed201_good
  · exact seed209_good
  · exact seed225_good

theorem eligible_order_has_witness {m : Nat} (hm : m < 256) (he : eligibleOrder m = true) :
    ∃ t ∈ witnesses, t.orderMask = m ∧ Good t := by
  have h : m ∈ (List.range 256).filter eligibleOrder :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hm, he⟩
  rw [← covers_eligible_orders] at h
  obtain ⟨t, ht, htOrder⟩ := List.mem_map.mp h
  exact ⟨t, ht, htOrder, all_witnesses_good ht⟩

end W872SeedTemplates

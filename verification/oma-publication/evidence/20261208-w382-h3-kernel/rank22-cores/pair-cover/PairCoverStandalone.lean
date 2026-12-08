module
prelude
public import Init.Data.Nat.Bitwise.Lemmas
public import Lean
public section

namespace OMA.Erdos142P23

namespace FourTermInterval

/-- No nonconstant four-term progression of chosen indices in the half-open interval. -/
def Free (chosen : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 3*d < n →
    chosen a = true → chosen (a+d) = true → chosen (a+2*d) = true →
    chosen (a+3*d) = true → False

/-- Reject an insertion precisely when it completes a progression with earlier choices. -/
def allowed (prior : List Nat) (i : Nat) : Bool :=
  (List.range (i / 3 + 1)).all fun d =>
    d == 0 || !(prior.contains (i-d) && prior.contains (i-2*d) && prior.contains (i-3*d))

theorem allowed_of_free {chosen : Nat → Bool} {n i : Nat} {prior : List Nat}
    (h : Free chosen n) (hi : i < n) (hchoose : chosen i = true)
    (hp : ∀ y ∈ prior, chosen y = true) : allowed prior i = true := by
  unfold allowed
  apply List.all_eq_true.mpr
  intro d hd
  have hbound := List.mem_range.mp hd
  by_cases zero : d = 0
  · simp [zero]
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_imp]
    right
    intro hpair
    have pair : i-d ∈ prior ∧ i-2*d ∈ prior := by
      simpa only [Bool.and_eq_true, List.contains_iff_mem] using hpair
    apply Bool.eq_false_iff.mpr
    intro hd3
    have dp : 0 < d := by omega
    have endp : i-3*d+3*d = i := by omega
    have mid1 : i-3*d+d = i-2*d := by omega
    have mid2 : i-3*d+2*d = i-d := by omega
    apply h (i-3*d) d dp (by omega) (hp _ (List.contains_iff_mem.mp hd3))
    · rw [mid1]; exact hp _ pair.2
    · rw [mid2]; exact hp _ pair.1
    · rw [endp]; exact hchoose

def count (chosen : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => (if chosen i then 1 else 0) + count chosen (i+1) left

theorem count_le (chosen : Nat → Bool) (i left : Nat) : count chosen i left ≤ left := by
  induction left generalizing i with
  | zero => simp [count]
  | succ left ih =>
    have h := ih (i+1)
    simp only [count]
    split <;> omega

end FourTermInterval

namespace FourTermInterval

/-- A shorter translated interval inherits progression-freeness from the full interval. -/
theorem free_translate {chosen : Nat → Bool} {n start width : Nat}
    (h : Free chosen n) (inside : start+width ≤ n) :
    Free (fun j => chosen (start+j)) width := by
  intro a d hd hend h0 h1 h2 h3
  apply h (start+a) d hd (by omega) h0
  · simpa only [Nat.add_assoc] using h1
  · simpa only [Nat.add_assoc] using h2
  · simpa only [Nat.add_assoc] using h3

theorem count_translate (chosen : Nat → Bool) (start i width : Nat) :
    count (fun j => chosen (start+j)) i width = count chosen (start+i) width := by
  induction width generalizing i with
  | zero => rfl
  | succ width ih =>
    simp only [count, ih, Nat.add_assoc]

end FourTermInterval

namespace FourTermInterval.Capped

/-- A suffix cap may depend on the remaining width; every cap supplied to the
soundness theorem has its own proof on actual progression-free selections. -/
def search (cap : Nat → Nat) : Nat → Nat → List Nat → Nat → Bool
  | _, _, _, 0 => true
  | 0, _, _, _+1 => false
  | left+1,i,prior,need+1 =>
    decide (need+1 ≤ cap (left+1)) &&
    (search cap left (i+1) prior (need+1) ||
     (allowed prior i && search cap left (i+1) (i::prior) need))

theorem complete {cap : Nat → Nat} {s : Nat → Bool} {n : Nat} (free : Free s n)
    (bounded : ∀ j r, j+r ≤ n → count s j r ≤ cap r)
    (r i : Nat) (prior : List Nat) (need : Nat) (within : i+r ≤ n)
    (past : ∀ x ∈ prior, s x = true) (enough : need ≤ count s i r) :
    search cap r i prior need = true := by
  induction r generalizing i prior need with
  | zero =>
    have noNeed : need=0 := by simpa only [count] using Nat.eq_zero_of_le_zero enough
    simp only [noNeed,search]
  | succ r ih =>
    cases need with
    | zero => rfl
    | succ need =>
      have c : need+1 ≤ cap (r+1) := Nat.le_trans enough (bounded i (r+1) within)
      simp only [search,c,decide_true,Bool.true_and,Bool.or_eq_true_iff,Bool.and_eq_true_iff]
      cases chosen : s i with
      | false =>
        left
        exact ih (i+1) prior (need+1) (by omega) past (by simpa [count,chosen] using enough)
      | true =>
        right
        refine ⟨allowed_of_free free (by omega) chosen past,?_⟩
        apply ih (i+1) (i::prior) need (by omega)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | h
          · exact chosen
          · exact past x h
        · simp only [count,chosen,if_true] at enough
          omega

def CapsValid (values : List Nat) : Prop :=
  ∀ n, n < values.length → ∀ s : Nat → Bool, Free s n → count s 0 n ≤ values[n]!

theorem first : CapsValid [0] := by
  intro n range s _
  have eq : n=0 := by simpa using range
  subst n
  simp [count]

theorem extend {cs : List Nat} {b : Nat} (old : CapsValid cs)
    (new : ∀ s : Nat → Bool, Free s cs.length → count s 0 cs.length ≤ b) :
    CapsValid (cs++[b]) := by
  intro n hn s free
  by_cases before : n<cs.length
  · simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left before] using old n before s free
  · have last : n=cs.length := by simp only [List.length_append,List.length_singleton] at hn; omega
    subst n
    simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl cs.length),Nat.sub_self,List.getElem?_cons_zero,Option.getD_some] using new s free

def bound (cs : List Nat) (n : Nat) : Nat := if n<cs.length then cs[n]! else n

theorem bound_sound {cs : List Nat} (known : CapsValid cs) {s : Nat → Bool} {n : Nat}
    (free : Free s n) (start width : Nat) (inside : start+width≤n) :
    count s start width ≤ bound cs width := by
  by_cases shorter : width<cs.length
  · have direct := known width shorter (fun j=>s (start+j)) (free_translate free inside)
    simpa only [bound,if_pos shorter,count_translate,Nat.add_zero] using direct
  · simpa only [bound,if_neg shorter] using count_le s start width

theorem upper {cs : List Nat} (known : CapsValid cs) {b : Nat}
    (checked : search (bound cs) cs.length 0 [] (b+1)=false) :
    ∀ s : Nat → Bool, Free s cs.length → count s 0 cs.length≤b := by
  intro s free
  apply Nat.le_of_not_lt
  intro large
  have impossible := complete free (bound_sound known free) cs.length 0 [] (b+1)
    (by omega) (by simp) (by omega)
  rw [checked] at impossible
  contradiction

theorem next {cs : List Nat} (known : CapsValid cs) (positive : 0<cs.length) :
    ∀ s : Nat → Bool, Free s cs.length → count s 0 cs.length≤cs[cs.length-1]!+1 := by
  intro s free
  have shorter := known (cs.length-1) (by omega) (fun j=>s (1+j))
    (free_translate free (by omega))
  rw [count_translate,Nat.add_zero] at shorter
  have one : cs.length = (cs.length-1)+1 := by omega
  have head : count s 0 cs.length = (if s 0 then 1 else 0) + count s 1 (cs.length-1) := by
    calc
      count s 0 cs.length = count s 0 ((cs.length-1)+1) := congrArg (count s 0) one
      _ = (if s 0 then 1 else 0) + count s 1 (cs.length-1) := rfl
  cases chosen : s 0 <;> simp [chosen] at head <;> omega

end FourTermInterval.Capped

namespace FourTermInterval
theorem count_append (chosen : Nat → Bool) (start width tail : Nat) :
    count chosen start (width + tail) =
      count chosen start width + count chosen (start + width) tail := by
  induction width generalizing start with
  | zero => simp [count]
  | succ width ih =>
    rw [Nat.succ_add, count, count, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 width]
end FourTermInterval

namespace FourTermInterval.ForwardCap44
open FourTermInterval.Capped
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap1 : Capped.CapsValid [0, 1] := Capped.extend Capped.first (Capped.next Capped.first (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap2 : Capped.CapsValid [0, 1, 2] := Capped.extend cap1 (Capped.next cap1 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap3 : Capped.CapsValid [0, 1, 2, 3] := Capped.extend cap2 (Capped.next cap2 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap4 : Capped.CapsValid [0, 1, 2, 3, 3] := Capped.extend cap3 (Capped.upper cap3 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap5 : Capped.CapsValid [0, 1, 2, 3, 3, 4] := Capped.extend cap4 (Capped.next cap4 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap6 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5] := Capped.extend cap5 (Capped.next cap5 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap7 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5] := Capped.extend cap6 (Capped.upper cap6 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap8 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6] := Capped.extend cap7 (Capped.next cap7 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap9 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7] := Capped.extend cap8 (Capped.next cap8 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap10 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8] := Capped.extend cap9 (Capped.next cap9 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap11 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8] := Capped.extend cap10 (Capped.upper cap10 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap12 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8] := Capped.extend cap11 (Capped.upper cap11 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap13 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9] := Capped.extend cap12 (Capped.next cap12 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap14 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9] := Capped.extend cap13 (Capped.upper cap13 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap15 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10] := Capped.extend cap14 (Capped.next cap14 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap16 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10] := Capped.extend cap15 (Capped.upper cap15 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap17 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11] := Capped.extend cap16 (Capped.next cap16 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap18 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11] := Capped.extend cap17 (Capped.upper cap17 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap19 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12] := Capped.extend cap18 (Capped.next cap18 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap20 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12] := Capped.extend cap19 (Capped.upper cap19 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap21 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13] := Capped.extend cap20 (Capped.next cap20 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap22 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13] := Capped.extend cap21 (Capped.upper cap21 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem all : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14] := Capped.extend cap22 (Capped.next cap22 (by decide))
end FourTermInterval.ForwardCap44

namespace FourTermInterval.Portable23

def Known (s : Nat → Bool) (word : Nat) := ∀ i, word.testBit i = true → i < 90 ∧ s i = true
abbrev capacities : List Nat := [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap24 : Capped.CapsValid [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14] :=
  Capped.extend ForwardCap44.all (Capped.upper ForwardCap44.all (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap25 : Capped.CapsValid [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15] :=
  Capped.extend cap24 (Capped.next cap24 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap26 : Capped.CapsValid [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15] :=
  Capped.extend cap25 (Capped.upper cap25 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap27 : Capped.CapsValid [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16] :=
  Capped.extend cap26 (Capped.next cap26 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap28 : Capped.CapsValid [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17] :=
  Capped.extend cap27 (Capped.next cap27 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem cap29 : Capped.CapsValid [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17] :=
  Capped.extend cap28 (Capped.upper cap28 (by decide +kernel))

end FourTermInterval.Portable23
end OMA.Erdos142P23

namespace OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds

/-- An occupied triple immediately preceding a site forbids the fourth point of its progression. -/
def forced (word i : Nat) : Bool :=
  (List.range (i / 3)).any fun t =>
    let d := t + 1
    (word.testBit (i-d) && word.testBit (i-2*d)) && word.testBit (i-3*d)

theorem forced_off {word i : Nat} {s : Nat → Bool}
    (free : Free s 90) (inside : i < 90)
    (known : ∀ j, word.testBit j = true → s j = true)
    (hit : forced word i = true) : s i = false := by
  obtain ⟨t, member, marks⟩ := List.any_eq_true.mp hit
  let d := t + 1
  change ((word.testBit (i-d) && word.testBit (i-2*d)) && word.testBit (i-3*d)) = true at marks
  have marked := Bool.and_eq_true.mp marks
  have pair := Bool.and_eq_true.mp marked.1
  have hd : 0 < d := by dsimp [d]; omega
  have upto : t < i / 3 := List.mem_range.mp member
  have fit : 3*d ≤ i := by dsimp [d]; omega
  have h₁ : i - 3*d + d = i - 2*d := by omega
  have h₂ : i - 3*d + 2*d = i - d := by omega
  have h₃ : i - 3*d + 3*d = i := by omega
  cases chosen : s i with
  | false => rfl
  | true =>
    exact False.elim (free (i-3*d) d hd (by omega) (known _ marked.2)
      (by simpa only [h₁] using known _ pair.2)
      (by simpa only [h₂] using known _ pair.1)
      (by simpa only [h₃] using chosen))

/-- A singleton with a forced or already known zero is free of cost.
All other tiles use the certified extremal capacity for their width. -/
def price (yes no i width : Nat) : Nat :=
  if width = 1 ∧ (no.testBit i || forced yes i) = true then 0
  else Capped.bound capacities width

def charge (yes no i : Nat) : List Nat → Nat
  | [] => 0
  | w :: rest => price yes no i w + charge yes no (i+w) rest

theorem price_sound {s : Nat → Bool} {yes no i w : Nat}
    (free : Free s 90) (inside : i+w ≤ 90)
    (on : ∀ j, yes.testBit j = true → s j = true)
    (off : ∀ j, no.testBit j = true → s j = false) :
    count s i w ≤ price yes no i w := by
  unfold price
  split
  next h =>
    obtain ⟨rfl, blocked⟩ := h
    have dark : s i = false := by
      rcases Bool.or_eq_true.mp blocked with known | hit
      · exact off i known
      · exact forced_off free (by omega) on hit
    simp [count, dark]
  next _ => exact Capped.bound_sound cap29 free i w inside

theorem charge_sound {s : Nat → Bool} {yes no : Nat} (free : Free s 90)
    (on : ∀ j, yes.testBit j = true → s j = true)
    (off : ∀ j, no.testBit j = true → s j = false)
    (i : Nat) (pieces : List Nat) (inside : i + pieces.sum ≤ 90) :
    count s i pieces.sum ≤ charge yes no i pieces := by
  induction pieces generalizing i with
  | nil => simp [count, charge]
  | cons w rest ih =>
    simp only [List.sum_cons] at inside ⊢
    rw [count_append]
    exact Nat.add_le_add (price_sound free (by omega) on off) (ih (i+w) (by omega))

theorem right_of_partition {s : Nat → Bool} {word b : Nat} (pieces : List Nat)
    (width : pieces.sum = 45) (cost : charge word 0 45 pieces ≤ b)
    (free : Free s 90) (known : Known s word) : count s 45 45 ≤ b := by
  have h := charge_sound (yes := word) (no := 0) free
    (fun j on => (known j on).2) (fun j off => by simp at off) 45 pieces (by omega)
  rw [width] at h
  exact Nat.le_trans h cost

/-- Two sets of selected sites which are disjoint on an interval have total
population at most its length. -/
theorem count_disjoint (s t : Nat → Bool) (i n : Nat)
    (avoid : ∀ j, i ≤ j → j < i+n → t j = true → s j = false) :
    count s i n + count t i n ≤ n := by
  induction n generalizing i with
  | zero => simp [count]
  | succ n ih =>
    have tail := ih (i+1) (fun j ge lt on => avoid j (by omega) (by omega) on)
    have top : (if s i then 1 else 0) + (if t i then 1 else 0) ≤ 1 := by
      cases ht : t i with
      | false => cases hs : s i <;> simp [hs, ht]
      | true => simp [ht, avoid i (by omega) (by omega) ht]
    change ((if s i then 1 else 0) + count s (i+1) n) +
      ((if t i then 1 else 0) + count t (i+1) n) ≤ n+1
    omega

/-- One cutoff suffices when a dense prefix of the right half is forbidden by
the occupied left sites. Each forbidden site reduces the upper bound by one.
The unchanged suffix contributes its verified progression-free capacity. -/
theorem front_exclusions {s : Nat → Bool} {word k : Nat}
    (free : Free s 90) (known : Known s word) (fits : k ≤ 45) :
    count s 45 45 + count (forced word) 45 k ≤ k + Capped.bound capacities (45-k) := by
  have front := count_disjoint s (forced word) 45 k
    (fun j _ lt hit => forced_off free (by omega) (fun q h => (known q h).2) hit)
  have tail := Capped.bound_sound cap29 free (45+k) (45-k) (by omega)
  have whole := count_append s 45 k (45-k)
  rw [show k+(45-k)=45 by omega] at whole
  omega

theorem right_le_18_of_front {s : Nat → Bool} {word : Nat} (k : Nat)
    (fits : k ≤ 45) (charge : k + Capped.bound capacities (45-k) ≤ 18 + count (forced word) 45 k)
    (free : Free s 90) (known : Known s word) : count s 45 45 ≤ 18 := by
  have both := front_exclusions free known fits
  omega

end OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds

set_option pp.width 1000
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.forced_off
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.charge_sound
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.right_of_partition
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.front_exclusions
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.right_le_18_of_front

namespace OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.PairCover

/-- The two final sites of a progression cannot both be chosen when its first two sites are known. -/
def edge (word p d : Nat) : Bool :=
  decide (0 < d ∧ 2*d ≤ p ∧ p+d < 90) &&
    (word.testBit (p-2*d) && word.testBit (p-d))

theorem incompatible {s : Nat → Bool} {word p d : Nat} (free : Free s 90)
    (positive : ∀ j, word.testBit j = true → s j = true) (valid : edge word p d = true)
    (first : s p = true) : s (p+d) = false := by
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨hd,start,room⟩,left,second⟩ := valid
  apply Bool.eq_false_iff.mpr
  intro last
  have step₁ : p-2*d+d = p-d := by omega
  have step₂ : p-2*d+2*d = p := by omega
  have step₃ : p-2*d+3*d = p+d := by omega
  exact free (p-2*d) d hd (by omega) (positive _ left)
    (by simpa only [step₁] using positive _ second)
    (by simpa only [step₂] using first)
    (by simpa only [step₃] using last)

theorem add_dark {s : Nat → Bool} {no i : Nat}
    (off : ∀ j, no.testBit j = true → s j = false) (dark : s i = false) :
    ∀ j, (no ||| 2^i).testBit j = true → s j = false := by
  intro j hit
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
  rcases hit with old | same
  · exact off _ old
  · subst j
    exact dark

/-- Every leaf uses the original certified interval partition after one endpoint from each pair is excluded. -/
def check (word no b : Nat) (pieces : List Nat) : List (Nat × Nat) → Bool
  | [] => decide (charge word no 45 pieces ≤ b)
  | (p,d) :: rest =>
    edge word p d && (check word (no ||| 2^p) b pieces rest &&
      check word (no ||| 2^(p+d)) b pieces rest)

theorem sound {s : Nat → Bool} {word b : Nat} (free : Free s 90)
    (positive : ∀ j, word.testBit j = true → s j = true)
    (pieces : List Nat) (width : pieces.sum = 45) (edges : List (Nat × Nat)) :
    ∀ no : Nat, (∀ j, no.testBit j = true → s j = false) →
      check word no b pieces edges = true → count s 45 45 ≤ b := by
  induction edges with
  | nil =>
    intro no off pass
    have total := charge_sound (yes := word) (no := no) free positive off 45 pieces (by omega)
    rw [width] at total
    exact Nat.le_trans total (of_decide_eq_true pass)
  | cons e es ih =>
    obtain ⟨p,d⟩ := e
    intro no off pass
    simp only [check,Bool.and_eq_true] at pass
    by_cases chosen : s p = true
    · exact ih _ (add_dark off (incompatible free positive pass.1 chosen)) pass.2.2
    · exact ih _ (add_dark off (Bool.eq_false_iff.mpr chosen)) pass.2.1

theorem certified {s : Nat → Bool} {word b : Nat} (pieces : List Nat)
    (width : pieces.sum = 45) (edges : List (Nat × Nat))
    (pass : check word 0 b pieces edges = true) (free : Free s 90) (held : Known s word) :
    count s 45 45 ≤ b :=
  sound free (fun j hit => (held j hit).2) pieces width edges 0 (by simp) pass

end OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.PairCover

namespace OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.PairExamples
open PairCover

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem core_32470194980391 {s : Nat → Bool} (free : Free s 90) (held : Known s 32470194980391) :
    count s 45 45 ≤ 17 :=
  certified (List.replicate 21 1 ++ [24]) (by decide) [(49, 5), (52, 13)]
    (by decide +kernel) free held

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem core_30279625347810 {s : Nat → Bool} (free : Free s 90) (held : Known s 30279625347810) :
    count s 45 45 ≤ 17 :=
  certified (List.replicate 21 1 ++ [24]) (by decide) [(51, 8), (52, 13)]
    (by decide +kernel) free held

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem core_24906543661283 {s : Nat → Bool} (free : Free s 90) (held : Known s 24906543661283) :
    count s 45 45 ≤ 17 :=
  certified (List.replicate 19 1 ++ [26]) (by decide) [(52, 10)]
    (by decide +kernel) free held

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem core_32006289231168 {s : Nat → Bool} (free : Free s 90) (held : Known s 32006289231168) :
    count s 45 45 ≤ 17 :=
  certified (List.replicate 19 1 ++ [26]) (by decide) [(50, 8), (53, 9)]
    (by decide +kernel) free held

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem core_12515642708628 {s : Nat → Bool} (free : Free s 90) (held : Known s 12515642708628) :
    count s 45 45 ≤ 17 :=
  certified (List.replicate 19 1 ++ [26]) (by decide) [(50, 12), (53, 10)]
    (by decide +kernel) free held

end OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.PairExamples
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.PairExamples.core_32470194980391
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.PairExamples.core_30279625347810
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.PairExamples.core_24906543661283
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.PairExamples.core_32006289231168
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.PairExamples.core_12515642708628

namespace OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.HereditaryPairs
open PairCover

abbrev Row := Nat × Nat × List (Nat × Nat)
def pieces (cut : Nat) : List Nat := List.replicate cut 1 ++ [45-cut]
def valid (row : Row) : Bool :=
  decide ((pieces row.2.1).sum = 45) && check row.1 0 17 (pieces row.2.1) row.2.2

private def page0 : List Row := [
  (7357394325149, 19, [(48, 6)]),
  (7877027694247, 19, [(47, 7)]),
  (11656636927530, 19, [(46, 5)]),
  (12446923231892, 19, [(50, 12), (53, 10)]),
  (12515630126822, 19, [(49, 6), (50, 13)]),
  (12515642708628, 19, [(50, 12), (53, 10)]),
  (12517777609959, 19, [(50, 13)]),
  (12679472223911, 21, [(46, 17), (53, 12)]),
  (12679740659365, 21, [(46, 17), (52, 12), (53, 12)]),
  (13692728642461, 19, [(45, 17), (48, 10)]),
  (13984662035082, 21, [(46, 10), (49, 13), (50, 15)]),
  (13984662100538, 21, [(49, 6)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page0_valid : page0.all valid = true := by decide +kernel

private def page1 : List Row := [
  (14191233074539, 21, [(46, 4), (48, 13)]),
  (14208000335016, 19, [(48, 14), (49, 11)]),
  (14596640611501, 19, [(47, 7), (49, 9)]),
  (14887133648550, 21, [(49, 10), (52, 13), (53, 10)]),
  (14904312469156, 19, [(49, 10), (53, 10)]),
  (14950809993655, 19, [(46, 11)]),
  (14987638735516, 19, [(48, 8)]),
  (15052009201772, 19, [(48, 6), (50, 11)]),
  (15122137614136, 19, [(46, 4), (49, 10)]),
  (15126969206584, 19, [(46, 3)]),
  (15128579819288, 19, [(46, 16), (49, 10)]),
  (15144831685765, 19, [(49, 10), (53, 10)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page1_valid : page1.all valid = true := by decide +kernel

private def page2 : List Row := [
  (15144831686276, 19, [(49, 10), (53, 10)]),
  (15146396424365, 19, [(49, 9)]),
  (15153812752184, 19, [(46, 3), (51, 8)]),
  (15154349868856, 19, [(46, 4), (49, 10)]),
  (15161865815857, 19, [(46, 11), (49, 10)]),
  (15162011554983, 21, [(49, 10), (52, 13), (53, 10)]),
  (15616890768285, 19, [(45, 17), (48, 7)]),
  (15782032716039, 21, [(47, 11)]),
  (15823049198041, 19, [(45, 17)]),
  (15823049198489, 19, [(45, 17), (48, 5)]),
  (15891768543705, 19, [(45, 17)]),
  (15999135910094, 21, [(51, 8), (54, 11)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page2_valid : page2.all valid = true := by decide +kernel

private def page3 : List Row := [
  (16033227214286, 21, [(47, 4), (54, 11)]),
  (16222535100429, 19, [(47, 4), (50, 11)]),
  (16269393529061, 19, [(48, 7), (51, 8)]),
  (16269393660357, 19, [(48, 7)]),
  (16269460375749, 19, [(48, 7), (51, 8)]),
  (16269460375777, 19, [(48, 7), (51, 8)]),
  (16269664453517, 19, [(48, 14)]),
  (16269664977804, 19, [(48, 14)]),
  (16290986133917, 19, [(47, 4)]),
  (16290986134295, 21, [(47, 4)]),
  (16290986142471, 21, [(47, 4)]),
  (16291254575501, 19, [(47, 4)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page3_valid : page3.all valid = true := by decide +kernel

private def page4 : List Row := [
  (16292059810583, 21, [(47, 4), (49, 11)]),
  (16292059818759, 21, [(47, 4), (49, 11)]),
  (16292059875740, 19, [(47, 11), (51, 12)]),
  (16338079449319, 21, [(48, 7)]),
  (16338112741829, 19, [(48, 7)]),
  (19293491168711, 21, [(45, 5), (51, 12), (52, 12)]),
  (21478086017943, 21, [(46, 11), (52, 11), (53, 9)]),
  (21481391132871, 21, [(45, 19), (48, 4)]),
  (21481659568326, 21, [(45, 19), (48, 4)]),
  (21490249503458, 19, [(48, 4)]),
  (21490249504326, 21, [(48, 4)]),
  (21493118534039, 21, [(46, 11), (52, 11), (53, 9)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page4_valid : page4.all valid = true := by decide +kernel

private def page5 : List Row := [
  (21493185511831, 21, [(46, 11), (52, 11)]),
  (21495265886615, 21, [(46, 11), (52, 11), (53, 9)]),
  (21591181234914, 19, [(48, 4)]),
  (21591181235810, 19, [(48, 4)]),
  (21593060282595, 19, [(48, 4)]),
  (21593328718050, 19, [(48, 4)]),
  (21593393794153, 19, [(51, 7)]),
  (21593393798252, 21, [(48, 16), (51, 7)]),
  (22978400098093, 19, [(48, 10), (50, 11)]),
  (23201629605911, 21, [(49, 7), (50, 14), (51, 9)]),
  (23249038612068, 21, [(49, 12), (52, 10)]),
  (23257360107109, 21, [(49, 12), (52, 10), (54, 10)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page5_valid : page5.all valid = true := by decide +kernel

private def page6 : List Row := [
  (23332440115991, 21, [(45, 14)]),
  (23339068559509, 21, [(50, 14), (51, 9)]),
  (23691185751495, 21, [(45, 11), (53, 9), (54, 10)]),
  (23759905098951, 21, [(53, 9)]),
  (23788026598957, 21, [(48, 4), (50, 11)]),
  (23789377176377, 21, [(50, 10), (52, 13)]),
  (24386973472173, 21, [(51, 7), (54, 10)]),
  (24386973734061, 21, [(50, 8), (54, 10)]),
  (24421332948397, 21, [(51, 7), (54, 10)]),
  (24631665295541, 21, [(52, 10)]),
  (24631665819829, 21, [(49, 8), (52, 10)]),
  (24760601938333, 21, [(45, 3), (54, 10)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page6_valid : page6.all valid = true := by decide +kernel

private def page7 : List Row := [
  (24760601939101, 21, [(45, 3), (54, 10)]),
  (24829321415065, 19, [(48, 6)]),
  (24829329803657, 19, [(48, 7)]),
  (24880860892829, 21, [(45, 19), (48, 11), (49, 5)]),
  (24885161626419, 21, [(46, 2), (52, 13)]),
  (24885396638011, 21, [(48, 11), (52, 13)]),
  (24893745924509, 21, [(45, 3), (46, 12), (54, 10)]),
  (24895859852601, 21, [(48, 7), (52, 13), (54, 10)]),
  (24898016248935, 19, [(48, 11)]),
  (24898040760733, 21, [(45, 3), (51, 7), (54, 10)]),
  (24898049805383, 19, [(48, 11)]),
  (24902293914923, 21, [(48, 11), (52, 13), (54, 10)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page7_valid : page7.all valid = true := by decide +kernel

private def page8 : List Row := [
  (24902302172985, 21, [(52, 13), (54, 10)]),
  (24902340447123, 21, [(46, 2), (52, 13)]),
  (24902341495571, 21, [(46, 2), (52, 13)]),
  (24902545441197, 19, [(46, 2), (50, 11)]),
  (24902546489769, 19, [(48, 14), (50, 11)]),
  (24902576376123, 21, [(48, 11), (52, 13)]),
  (24904441267499, 21, [(48, 11), (52, 13), (54, 10)]),
  (24906543661283, 19, [(52, 10)]),
  (24906543726773, 21, [(52, 10)]),
  (24966735594599, 19, [(48, 11)]),
  (24966758141596, 21, [(48, 11), (54, 10)]),
  (24966760237213, 21, [(48, 11), (51, 7), (54, 10)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page8_valid : page8.all valid = true := by decide +kernel

private def page9 : List Row := [
  (24966760237465, 19, [(48, 6), (51, 7)]),
  (24966769150150, 19, [(48, 11)]),
  (24966769151046, 19, [(48, 11)]),
  (25026804712247, 21, [(45, 13), (48, 15)]),
  (25033298675001, 21, [(45, 3), (52, 13), (54, 10)]),
  (25037541802157, 21, [(51, 10), (53, 11)]),
  (25037541802213, 21, [(51, 10), (53, 11)]),
  (25037542785253, 21, [(51, 10)]),
  (25039779400083, 21, [(45, 3), (52, 13)]),
  (25039906801448, 21, [(51, 12), (52, 13), (54, 10)]),
  (25043984449845, 21, [(45, 13), (48, 15)]),
  (25160039008539, 21, [(46, 2), (52, 13)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page9_valid : page9.all valid = true := by decide +kernel

private def page10 : List Row := [
  (25160039009043, 21, [(46, 2), (52, 13)]),
  (25160227754413, 19, [(48, 10), (50, 11)]),
  (25160274543415, 21, [(48, 11), (52, 13)]),
  (25160274545459, 21, [(48, 11), (52, 13)]),
  (25170686771429, 21, [(50, 13), (51, 10)]),
  (25177128437045, 21, [(48, 15)]),
  (25177185845559, 21, [(48, 11), (52, 13)]),
  (25177218876215, 21, [(52, 13)]),
  (25177390842093, 19, [(50, 11)]),
  (25177423349037, 19, [(48, 10), (50, 11)]),
  (25177423353637, 19, [(48, 10), (50, 11)]),
  (25177424396524, 19, [(50, 11)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page10_valid : page10.all valid = true := by decide +kernel

private def page11 : List Row := [
  (25177424397028, 19, [(50, 11)]),
  (25177486788883, 21, [(48, 10), (52, 13)]),
  (25181421633591, 21, [(52, 10)]),
  (25303909995749, 21, [(45, 19), (51, 10), (52, 10)]),
  (25304177384549, 21, [(45, 17), (51, 10), (53, 11)]),
  (25304178433124, 21, [(45, 17), (48, 16), (51, 10)]),
  (25314765971911, 21, [(45, 19)]),
  (25315034409159, 21, [(45, 17), (52, 12)]),
  (25315034410055, 21, [(45, 17), (52, 12)]),
  (25319262267847, 21, [(45, 17), (52, 12)]),
  (25329947188321, 19, [(45, 17), (51, 10)]),
  (25329947188324, 21, [(45, 17), (48, 16), (51, 10)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page11_valid : page11.all valid = true := by decide +kernel

private def page12 : List Row := [
  (25441348945001, 19, [(51, 10), (52, 10)]),
  (25441617384548, 21, [(48, 16), (51, 10)]),
  (25448061867557, 21, [(48, 14), (49, 12), (52, 12)]),
  (25448061867616, 19, [(49, 12), (52, 10)]),
  (25452339134919, 21, [(48, 7), (52, 12)]),
  (25452339135815, 21, [(48, 7), (52, 12)]),
  (25467387186281, 19, [(45, 17), (51, 10)]),
  (25467387188453, 21, [(45, 19), (51, 10)]),
  (25469213737702, 19, [(47, 7)]),
  (25469213737838, 19, [(47, 5)]),
  (25469347956452, 19, [(47, 7)]),
  (25469350315466, 19, [(47, 3), (53, 9)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page12_valid : page12.all valid = true := by decide +kernel

private def page13 : List Row := [
  (25503665493165, 21, [(50, 14), (51, 7)]),
  (25503707694956, 19, [(47, 5)]),
  (25520845100429, 21, [(51, 7), (54, 10)]),
  (25529480381898, 19, [(47, 3), (53, 9)]),
  (25529498744867, 19, [(49, 13), (51, 7)]),
  (25529498744881, 19, [(49, 13), (51, 7)]),
  (25538080290983, 19, [(51, 7)]),
  (25538088417329, 19, [(49, 13), (51, 7)]),
  (25538091552917, 21, [(50, 14), (51, 9)]),
  (26990032722146, 21, [(45, 10), (46, 11)]),
  (26990032723042, 21, [(45, 10)]),
  (26990034819304, 19, [(45, 10), (46, 12)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page13_valid : page13.all valid = true := by decide +kernel

private def page14 : List Row := [
  (26990034820200, 19, [(45, 10)]),
  (27059517066633, 19, [(52, 8), (53, 9)]),
  (27264906434790, 19, [(45, 10), (46, 11)]),
  (27352930196652, 21, [(46, 18), (48, 10)]),
  (27367989845090, 21, [(45, 20), (47, 10)]),
  (27385406707258, 21, [(46, 17), (49, 11)]),
  (27402350632040, 19, [(45, 10), (48, 10)]),
  (27774723497226, 19, [(50, 10)]),
  (27935168841245, 21, [(45, 5), (49, 6)]),
  (27943758775324, 21, [(45, 5), (49, 11)]),
  (28089582095815, 21, [(45, 5), (52, 12)]),
  (28093661585613, 21, [(50, 11), (52, 12), (53, 9)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page14_valid : page14.all valid = true := by decide +kernel

private def page15 : List Row := [
  (28093661589708, 21, [(50, 11), (52, 12), (53, 9)]),
  (28093661655180, 21, [(48, 16), (50, 11), (53, 9)]),
  (28149277786567, 21, [(45, 5)]),
  (28159292935305, 19, [(53, 9)]),
  (28186609979694, 21, [(48, 4), (50, 11), (51, 7)]),
  (28187423687224, 21, [(50, 13), (52, 13)]),
  (28315889375626, 19, [(48, 4), (50, 10)]),
  (28315889376522, 19, [(48, 4), (50, 10)]),
  (28323276132551, 21, [(45, 7), (50, 12)]),
  (28323276133062, 21, [(45, 7), (50, 12)]),
  (28323410350307, 21, [(50, 12), (52, 13)]),
  (28323410350818, 21, [(50, 12), (52, 13)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page15_valid : page15.all valid = true := by decide +kernel

private def page16 : List Row := [
  (28323410351686, 21, [(46, 13), (50, 12)]),
  (28330975330615, 21, [(52, 9)]),
  (28339296796855, 21, [(45, 6), (52, 9)]),
  (28346841830631, 21, [(45, 20), (46, 11), (48, 5)]),
  (28346976044263, 21, [(45, 20), (46, 11), (48, 5)]),
  (28347110266086, 21, [(45, 20), (46, 11), (48, 5)]),
  (28348073911414, 21, [(49, 11), (50, 12)]),
  (28348342346982, 21, [(50, 10)]),
  (28364460002755, 19, [(45, 5)]),
  (28364462097607, 21, [(45, 19), (50, 12)]),
  (28365335036215, 21, [(52, 9)]),
  (28372582793399, 21, [(45, 6), (52, 9)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page16_valid : page16.all valid = true := by decide +kernel

private def page17 : List Row := [
  (28373654438071, 21, [(51, 8), (52, 9)]),
  (28384608590216, 19, [(50, 7), (52, 8)]),
  (28384608722184, 19, [(50, 6), (52, 8)]),
  (28384608852104, 19, [(50, 12), (52, 8)]),
  (28416992619750, 21, [(50, 10), (53, 9)]),
  (28416994706550, 21, [(50, 10), (53, 9)]),
  (28416994714854, 21, [(50, 10), (53, 9)]),
  (28424138916039, 21, [(45, 5)]),
  (28948562060649, 19, [(45, 11)]),
  (28948564026728, 19, [(45, 11)]),
  (28956900852647, 21, [(45, 18), (46, 10), (52, 9)]),
  (29077025981095, 21, [(46, 10), (50, 13)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page17_valid : page17.all valid = true := by decide +kernel

private def page18 : List Row := [
  (29077040857914, 19, [(50, 6)]),
  (29086000883050, 21, [(45, 11), (51, 14)]),
  (29094201262775, 21, [(46, 10), (50, 13), (52, 9)]),
  (29094205457077, 21, [(46, 10), (50, 13)]),
  (29167219770037, 21, [(48, 15), (52, 9)]),
  (29176882004662, 21, [(46, 11), (52, 11)]),
  (29180868694754, 21, [(51, 8), (53, 12)]),
  (29181002913378, 21, [(46, 13), (53, 12)]),
  (29188711254924, 21, [(46, 12), (51, 8), (54, 10)]),
  (29193264445770, 19, [(48, 7), (50, 9)]),
  (29197484953832, 19, [(52, 9)]),
  (29197551540456, 19, [(52, 9)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page18_valid : page18.all valid = true := by decide +kernel

private def page19 : List Row := [
  (29212280360506, 21, [(48, 12), (51, 10)]),
  (29241360319787, 21, [(46, 19), (53, 9)]),
  (29241360386443, 21, [(46, 19), (53, 9)]),
  (29241360449931, 21, [(46, 19), (53, 9)]),
  (29257430469516, 21, [(46, 12), (51, 8), (54, 10)]),
  (29257430731657, 19, [(46, 12), (51, 8)]),
  (29258405971307, 21, [(53, 9)]),
  (29258406102411, 21, [(53, 9)]),
  (29258538099755, 21, [(50, 7), (53, 9)]),
  (29427028722747, 21, [(51, 10), (54, 11)]),
  (29427028723242, 19, [(51, 10)]),
  (29429466268987, 21, [(48, 10), (52, 13)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page19_valid : page19.all valid = true := by decide +kernel

private def page20 : List Row := [
  (29431613637946, 21, [(48, 10), (52, 13)]),
  (29431747970360, 21, [(52, 13), (54, 10)]),
  (29437803233831, 21, [(46, 12), (52, 9)]),
  (29437803233845, 21, [(46, 12), (52, 9)]),
  (29487158266939, 21, [(48, 12), (51, 10), (54, 11)]),
  (29489360012189, 21, [(51, 13)]),
  (29489360012213, 21, [(51, 13)]),
  (29489360535965, 21, [(51, 13)]),
  (29498066600881, 21, [(46, 19), (51, 12), (52, 9)]),
  (29506518516405, 21, [(46, 10), (52, 9)]),
  (29506518516637, 21, [(46, 10), (52, 9)]),
  (29506522317749, 21, [(46, 5), (52, 9)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page20_valid : page20.all valid = true := by decide +kernel

private def page21 : List Row := [
  (29506522448285, 21, [(46, 10), (52, 9)]),
  (29506522448679, 21, [(46, 12), (52, 9)]),
  (29506522579637, 21, [(46, 5), (52, 9)]),
  (29506535687053, 21, [(51, 13)]),
  (29506535687077, 21, [(51, 13)]),
  (29506538832805, 21, [(46, 12), (51, 13)]),
  (29766568771950, 21, [(47, 7), (51, 10)]),
  (29783738691886, 19, [(50, 7)]),
  (29783872385326, 19, [(50, 7), (53, 10)]),
  (29808294044779, 21, [(47, 3), (53, 9)]),
  (29808624938312, 19, [(50, 10)]),
  (29837515365601, 19, [(51, 7)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page21_valid : page21.all valid = true := by decide +kernel

private def page22 : List Row := [
  (29837516412129, 19, [(51, 7)]),
  (29837516412132, 21, [(48, 16), (51, 7)]),
  (29859107577068, 21, [(45, 19), (48, 4), (49, 6)]),
  (29859109681258, 19, [(45, 4), (48, 4)]),
  (29859109681482, 19, [(45, 4), (48, 4)]),
  (29863387871562, 19, [(45, 4), (48, 4)]),
  (29867394466533, 19, [(47, 7)]),
  (29867430120681, 19, [(48, 4), (49, 6)]),
  (29867662906084, 19, [(47, 7)]),
  (29867697511656, 19, [(48, 4), (49, 6)]),
  (29871809039593, 19, [(51, 7)]),
  (29871809043692, 21, [(48, 16), (51, 7)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page22_valid : page22.all valid = true := by decide +kernel

private def page23 : List Row := [
  (29901619987310, 21, [(47, 11)]),
  (29901754206060, 19, [(47, 11)]),
  (29901860241774, 21, [(47, 7), (51, 7)]),
  (29904007594350, 21, [(47, 7), (51, 7)]),
  (29935975532398, 19, [(47, 11), (52, 8)]),
  (29935979725541, 19, [(47, 7)]),
  (30031542355175, 21, [(45, 20), (50, 10)]),
  (30101442922215, 21, [(48, 5), (50, 13)]),
  (30101711361766, 21, [(48, 5), (50, 13)]),
  (30107828749028, 19, [(50, 12), (51, 7)]),
  (30107948291812, 21, [(49, 6), (50, 13)]),
  (30167974546661, 19, [(45, 4)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page23_valid : page23.all valid = true := by decide +kernel

private def page24 : List Row := [
  (30168981308645, 19, [(45, 4), (50, 10)]),
  (30176548225932, 19, [(51, 7), (53, 10)]),
  (30176552420154, 19, [(50, 6)]),
  (30244275228272, 21, [(47, 4), (50, 10)]),
  (30246328861590, 21, [(49, 8), (52, 11)]),
  (30249569030371, 21, [(52, 13)]),
  (30249703249443, 21, [(51, 12), (52, 13)]),
  (30251716513891, 21, [(51, 10), (52, 13)]),
  (30251817178211, 21, [(51, 12), (52, 13)]),
  (30253938413168, 21, [(47, 3)]),
  (30255012122224, 21, [(47, 4), (50, 10)]),
  (30258075140327, 21, [(46, 7), (52, 9)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page24_valid : page24.all valid = true := by decide +kernel

private def page25 : List Row := [
  (30262701332716, 21, [(50, 11), (52, 12)]),
  (30271171728998, 21, [(46, 3), (52, 13)]),
  (30271574382182, 21, [(46, 3), (51, 11), (52, 13)]),
  (30271574382246, 21, [(46, 17), (51, 11), (52, 13)]),
  (30271926699749, 21, [(46, 18), (53, 12)]),
  (30271926703718, 21, [(46, 3), (53, 12)]),
  (30271926703780, 21, [(46, 17), (52, 12), (53, 12)]),
  (30272098665366, 21, [(46, 11), (52, 11)]),
  (30276393631927, 21, [(46, 11), (52, 11)]),
  (30279625347810, 21, [(51, 8), (52, 13)]),
  (30279747246263, 21, [(48, 15), (49, 8)]),
  (30279759566434, 21, [(46, 13), (52, 13)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page25_valid : page25.all valid = true := by decide +kernel

private def page26 : List Row := [
  (30280380318433, 21, [(51, 8), (52, 12), (53, 12)]),
  (30280380322528, 21, [(51, 8), (52, 12), (53, 12)]),
  (30284042211511, 21, [(49, 8)]),
  (30288471132393, 19, [(52, 9)]),
  (30288471136488, 19, [(52, 9)]),
  (30289332404366, 21, [(46, 12), (53, 9)]),
  (30289332412430, 21, [(46, 12), (53, 9)]),
  (30289346825414, 21, [(50, 10), (52, 11), (53, 9)]),
  (30289529153934, 21, [(50, 10), (54, 10)]),
  (30289663369486, 21, [(50, 10), (54, 10)]),
  (30289663372300, 21, [(50, 10), (54, 10)]),
  (30292792848714, 19, [(50, 9)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page26_valid : page26.all valid = true := by decide +kernel

private def page27 : List Row := [
  (30296726044905, 19, [(52, 9)]),
  (30296994484456, 19, [(52, 9)]),
  (30307625504368, 21, [(47, 3), (52, 8)]),
  (30322497946039, 21, [(46, 5), (50, 7)]),
  (30322565054871, 21, [(46, 5), (50, 7)]),
  (30322565055382, 21, [(46, 5), (50, 7)]),
  (30324023110988, 21, [(50, 10), (54, 10)]),
  (30339744400278, 21, [(46, 5), (50, 7)]),
  (30339744403002, 21, [(46, 5)]),
  (30339744664619, 19, [(46, 5)]),
  (30339744665130, 19, [(46, 5)]),
  (30340817093526, 21, [(46, 5), (50, 7), (52, 11)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page27_valid : page27.all valid = true := by decide +kernel

private def page28 : List Row := [
  (30340818141922, 19, [(46, 10), (52, 11)]),
  (30340869850475, 21, [(46, 19), (53, 9)]),
  (30340869918155, 21, [(46, 19), (53, 9)]),
  (30340869981643, 21, [(46, 19), (53, 9)]),
  (30348466718901, 21, [(49, 8)]),
  (30356924268951, 21, [(46, 5), (50, 7)]),
  (30356941308614, 21, [(46, 10), (54, 10)]),
  (30356942095260, 21, [(46, 10), (51, 8), (54, 10)]),
  (30356942357401, 19, [(46, 10), (51, 8)]),
  (30357917663438, 21, [(46, 12), (53, 9)]),
  (30357981252294, 21, [(46, 16), (52, 11), (54, 10)]),
  (30357998010595, 19, [(46, 10), (52, 11)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page28_valid : page28.all valid = true := by decide +kernel

private def page29 : List Row := [
  (30358316189835, 19, [(53, 9)]),
  (30358383102347, 19, [(50, 10)]),
  (31113504429573, 19, [(47, 9)]),
  (31113522206288, 19, [(49, 7)]),
  (31122094298309, 19, [(47, 9)]),
  (31122094298337, 19, [(47, 9)]),
  (31122094298757, 19, [(47, 9)]),
  (31139271673397, 21, [(46, 13), (49, 16)]),
  (31139271673621, 21, [(46, 13), (49, 16)]),
  (31225096983196, 21, [(49, 11), (50, 8)]),
  (31225096984204, 21, [(49, 11), (50, 8)]),
  (31225097011868, 21, [(49, 11), (50, 8)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page29_valid : page29.all valid = true := by decide +kernel

private def page30 : List Row := [
  (31233661210059, 21, [(46, 2), (47, 18), (49, 7)]),
  (31233745688262, 21, [(46, 17), (50, 15)]),
  (31233747785413, 19, [(46, 4)]),
  (31233779242692, 19, [(46, 4)]),
  (31233781536538, 21, [(46, 17), (49, 7), (50, 15)]),
  (31250801248067, 21, [(49, 7), (52, 9)]),
  (31250801313601, 19, [(49, 7), (52, 9)]),
  (31250926606021, 19, [(47, 9)]),
  (31250943382597, 19, [(47, 9), (48, 11)]),
  (31250956965401, 19, [(48, 14), (49, 7)]),
  (31259456721052, 21, [(49, 11), (50, 8)]),
  (31259456749724, 21, [(49, 11), (50, 8)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page30_valid : page30.all valid = true := by decide +kernel

private def page31 : List Row := [
  (31276146625735, 21, [(47, 11)]),
  (31276710626407, 19, [(46, 13)]),
  (31276710626631, 19, [(46, 13)]),
  (31276710626855, 19, [(46, 13)]),
  (31276710627079, 19, [(46, 13)]),
  (31284602079687, 21, [(47, 11), (49, 13), (51, 13)]),
  (31284602339783, 21, [(47, 11), (49, 13), (51, 13)]),
  (31358739156421, 21, [(48, 9), (54, 10)]),
  (31374764736731, 21, [(50, 15), (51, 8), (53, 9)]),
  (31379271194214, 21, [(46, 13), (49, 5), (52, 13)]),
  (31391944540378, 21, [(50, 15), (51, 8), (53, 9)]),
  (31457563577736, 19, [(52, 8), (53, 9)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page31_valid : page31.all valid = true := by decide +kernel

private def page32 : List Row := [
  (31479548087522, 21, [(48, 9), (54, 11)]),
  (31479548218566, 21, [(48, 9), (54, 11)]),
  (31499371939640, 21, [(48, 11), (52, 13), (54, 10)]),
  (31508122568490, 21, [(46, 19), (49, 6)]),
  (31508581586662, 21, [(46, 17), (49, 10)]),
  (31525274918056, 19, [(48, 14)]),
  (31576713921338, 21, [(49, 6)]),
  (31576713921418, 21, [(49, 7)]),
  (31576814525082, 21, [(46, 10), (49, 13), (50, 15)]),
  (31645561525170, 21, [(46, 19)]),
  (31645561526066, 21, [(46, 19), (49, 5)]),
  (31646020539622, 21, [(46, 17), (48, 5), (49, 10)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page32_valid : page32.all valid = true := by decide +kernel

private def page33 : List Row := [
  (31646096102982, 21, [(46, 4), (52, 13)]),
  (31646098133938, 21, [(46, 17), (52, 13)]),
  (31646288975526, 21, [(46, 17)]),
  (31646540896438, 21, [(48, 5), (49, 11)]),
  (31649760086043, 19, [(53, 9)]),
  (31649760090131, 19, [(53, 9)]),
  (31650075399060, 21, [(48, 10), (52, 10)]),
  (31650075400852, 21, [(48, 10), (52, 10)]),
  (31654540232241, 21, [(46, 11), (49, 7)]),
  (31654540232248, 21, [(49, 7)]),
  (31654540232465, 21, [(46, 11), (49, 7)]),
  (31654540232472, 21, [(49, 7)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page33_valid : page33.all valid = true := by decide +kernel

private def page34 : List Row := [
  (31655613974040, 21, [(46, 16), (49, 7)]),
  (31662559199645, 21, [(48, 14), (50, 8)]),
  (31666822447194, 21, [(51, 8), (53, 9)]),
  (31666824806619, 21, [(53, 9)]),
  (31683009385864, 19, [(50, 6), (52, 8)]),
  (31683009451400, 19, [(46, 4), (52, 8)]),
  (31683143735432, 19, [(50, 12), (52, 8)]),
  (31697021177287, 21, [(50, 7)]),
  (31731380915399, 21, [(50, 7), (53, 9)]),
  (31731383012550, 21, [(50, 7)]),
  (31749151278906, 21, [(46, 2), (49, 5), (52, 13)]),
  (31750706175212, 21, [(46, 2), (51, 7)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page34_valid : page34.all valid = true := by decide +kernel

private def page35 : List Row := [
  (31750708268268, 21, [(46, 2), (51, 7)]),
  (31750974610604, 21, [(46, 2), (51, 7)]),
  (31751164413754, 21, [(46, 2), (52, 13)]),
  (31757015057975, 21, [(46, 13), (50, 13)]),
  (31757153469959, 21, [(46, 13), (50, 13)]),
  (31765659911992, 21, [(48, 11), (52, 13), (54, 10)]),
  (31765785872185, 21, [(48, 11), (52, 13), (54, 10)]),
  (31765820349497, 19, [(47, 13), (48, 14)]),
  (31774194795575, 21, [(50, 13)]),
  (31782882248138, 21, [(46, 2), (50, 6)]),
  (31782916327227, 21, [(46, 19), (49, 11)]),
  (31782949881657, 21, [(46, 19), (49, 11)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page35_valid : page35.all valid = true := by decide +kernel

private def page36 : List Row := [
  (31782949881658, 21, [(46, 19), (49, 11)]),
  (31782966921018, 21, [(46, 19), (49, 14)]),
  (31783000213306, 21, [(46, 19), (49, 14)]),
  (31783417021803, 21, [(46, 4), (48, 13)]),
  (31783417023850, 21, [(46, 11), (48, 13)]),
  (31783419118954, 21, [(46, 4), (48, 13)]),
  (31783449024055, 21, [(46, 2), (49, 11)]),
  (31783453213755, 21, [(46, 2), (49, 11)]),
  (31783453214259, 21, [(46, 11), (49, 11)]),
  (31783453218354, 21, [(46, 17), (49, 11)]),
  (31783537087382, 21, [(46, 17), (50, 15)]),
  (31783711151334, 21, [(46, 17), (48, 5)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page36_valid : page36.all valid = true := by decide +kernel

private def page37 : List Row := [
  (31800112974907, 21, [(48, 14)]),
  (31800146529339, 21, [(48, 14), (52, 13)]),
  (31800180083769, 19, [(48, 14)]),
  (31800252588940, 21, [(54, 10)]),
  (31804263759963, 21, [(53, 9)]),
  (31804547425164, 21, [(54, 10)]),
  (31916011161030, 21, [(48, 8), (51, 9), (54, 10)]),
  (31916145378630, 21, [(48, 8), (51, 9), (54, 10)]),
  (31924736302121, 19, [(52, 10)]),
  (31924870520033, 19, [(51, 8)]),
  (31924870520036, 21, [(48, 16), (51, 8)]),
  (31933460452577, 19, [(51, 8)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page37_valid : page37.all valid = true := by decide +kernel

private def page38 : List Row := [
  (31933460452580, 21, [(48, 16), (51, 8)]),
  (32006155144641, 19, [(50, 8), (53, 9)]),
  (32006155404741, 21, [(47, 11), (53, 9)]),
  (32006289231168, 19, [(50, 8), (53, 9)]),
  (32006289491268, 21, [(47, 11), (53, 9)]),
  (32032254205347, 19, [(48, 4)]),
  (32062309467369, 19, [(51, 8)]),
  (32062309471457, 19, [(51, 8)]),
  (32062309471460, 21, [(48, 16), (51, 8)]),
  (32126417503463, 21, [(47, 11)]),
  (32442386088597, 21, [(48, 8), (53, 11)]),
  (32444545893271, 21, [(48, 4)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page38_valid : page38.all valid = true := by decide +kernel

private def page39 : List Row := [
  (32444571065731, 19, [(48, 4)]),
  (32445070200858, 21, [(48, 4), (51, 11)]),
  (32447217684504, 19, [(48, 4), (51, 11)]),
  (32455416351972, 21, [(51, 12), (52, 12)]),
  (32455418447076, 21, [(51, 12), (52, 12)]),
  (32457177042373, 21, [(48, 8), (54, 10)]),
  (32461458244837, 21, [(52, 9)]),
  (32461458244844, 21, [(52, 9)]),
  (32465766843844, 21, [(48, 8), (51, 9), (54, 10)]),
  (32470067843978, 21, [(49, 7), (50, 15)]),
  (32470192883554, 21, [(49, 5), (52, 13)]),
  (32470194980391, 21, [(49, 5), (52, 13)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page39_valid : page39.all valid = true := by decide +kernel

private def page40 : List Row := [
  (32470698362407, 21, [(49, 5), (52, 13)]),
  (32470728709734, 21, [(49, 10), (52, 13)]),
  (32470729758246, 21, [(49, 10), (52, 13)]),
  (32470729822311, 21, [(48, 13), (49, 10), (52, 13)]),
  (32470729822946, 21, [(49, 10), (52, 13)]),
  (32471171665034, 19, [(50, 10), (53, 9)]),
  (32474458557673, 19, [(49, 5), (52, 10)]),
  (32474458561705, 19, [(52, 10)]),
  (32474492111969, 19, [(49, 5), (52, 10)]),
  (32474626331873, 19, [(51, 8)]),
  (32474626331876, 21, [(48, 16), (51, 8)]),
  (32487278642375, 21, [(53, 9), (54, 10)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page40_valid : page40.all valid = true := by decide +kernel

private def page41 : List Row := [
  (32487293324742, 21, [(53, 9)]),
  (32491523014883, 19, [(51, 8), (52, 9)]),
  (32506756211052, 21, [(49, 5), (50, 11)]),
  (32506756227180, 21, [(49, 5), (50, 11)]),
  (32522675293636, 21, [(47, 4), (54, 10)]),
  (32522809511236, 21, [(47, 4), (54, 10)]),
  (32538820090039, 21, [(49, 5)]),
  (32539154585766, 21, [(50, 11)]),
  (32539328907018, 19, [(49, 14)]),
  (32539328907032, 21, [(49, 14), (52, 13)]),
  (32539413648405, 19, [(49, 7)]),
  (32539447137301, 19, [(49, 7)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page41_valid : page41.all valid = true := by decide +kernel

private def page42 : List Row := [
  (32575529816890, 21, [(48, 11), (52, 13)]),
  (32575542395829, 21, [(48, 4)]),
  (32579059322054, 21, [(49, 10), (54, 11)]),
  (32579556213404, 21, [(48, 8), (53, 11)]),
  (32579825042068, 21, [(48, 8), (53, 11)]),
  (32581703832119, 21, [(48, 4)]),
  (32581718508438, 21, [(48, 11), (50, 13)]),
  (32581718511730, 21, [(48, 11), (50, 13), (52, 13)]),
  (32581972133422, 21, [(48, 4), (49, 5), (50, 11)]),
  (32581972149774, 21, [(48, 4), (49, 5), (50, 11)]),
  (32581972263479, 21, [(48, 4)]),
  (32581972263738, 21, [(48, 11), (52, 13)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page42_valid : page42.all valid = true := by decide +kernel

private def page43 : List Row := [
  (32581972267322, 21, [(48, 4), (51, 14)]),
  (32581972267574, 21, [(48, 4)]),
  (32581972267578, 21, [(48, 11), (52, 13)]),
  (32581972267802, 21, [(48, 11), (52, 13)]),
  (32581972268583, 21, [(48, 4)]),
  (32581972268842, 21, [(48, 11), (52, 13)]),
  (32581972280090, 21, [(48, 11), (52, 13)]),
  (32581972283406, 21, [(48, 4), (51, 7)]),
  (32581972283926, 21, [(48, 4)]),
  (32581972283930, 21, [(48, 11), (52, 13)]),
  (32582010017187, 19, [(48, 4)]),
  (32582255395382, 21, [(48, 4), (50, 13)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page43_valid : page43.all valid = true := by decide +kernel

private def page44 : List Row := [
  (32582500881707, 21, [(49, 10), (50, 11), (52, 13)]),
  (32582501925163, 21, [(49, 10), (50, 11), (52, 13)]),
  (32582507057686, 21, [(48, 4)]),
  (32582509137978, 21, [(48, 11), (51, 11), (52, 13)]),
  (32582509151000, 19, [(48, 4), (49, 5)]),
  (32583851184695, 21, [(48, 4)]),
  (32583865860720, 21, [(48, 11), (50, 13), (52, 13)]),
  (32583995890920, 19, [(48, 4)]),
  (32583996935400, 19, [(48, 4)]),
  (32584119619630, 21, [(48, 4), (50, 11), (51, 7)]),
  (32584119621159, 21, [(48, 4), (50, 11)]),
  (32584119621164, 21, [(48, 4), (50, 11)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page44_valid : page44.all valid = true := by decide +kernel

private def page45 : List Row := [
  (32584119621418, 21, [(48, 11), (50, 11), (52, 13)]),
  (32584119635982, 21, [(48, 4), (50, 11), (51, 7)]),
  (32584264326312, 19, [(48, 4)]),
  (32584335639152, 21, [(48, 4), (50, 13)]),
  (32584402748080, 21, [(48, 17), (50, 13)]),
  (32584402748180, 21, [(48, 4), (50, 13)]),
  (32584402748304, 21, [(48, 17), (50, 13)]),
  (32585470199338, 21, [(50, 13), (52, 13)]),
  (32588091623644, 21, [(52, 10)]),
  (32588158732956, 21, [(52, 10)]),
  (32607453578807, 21, [(48, 4), (49, 7)]),
  (32607506006842, 21, [(49, 6), (52, 13)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page45_valid : page45.all valid = true := by decide +kernel

private def page46 : List Row := [
  (32607506006922, 21, [(49, 7), (50, 15)]),
  (32607506010822, 21, [(49, 7)]),
  (32607515970890, 21, [(48, 13), (49, 5), (52, 13)]),
  (32607539567259, 21, [(49, 7), (50, 15), (53, 9)]),
  (32607606676026, 21, [(49, 6), (52, 13)]),
  (32607640230538, 21, [(49, 7), (50, 15)]),
  (32607874095270, 21, [(50, 11)]),
  (32607990465595, 21, [(48, 4), (49, 7), (51, 14)]),
  (32608052579658, 21, [(48, 13), (49, 5)]),
  (32641999964984, 19, [(47, 10), (49, 6)]),
  (32676159161223, 21, [(49, 7)]),
  (32676221289370, 19, [(49, 7), (50, 7)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page46_valid : page46.all valid = true := by decide +kernel

private def page47 : List Row := [
  (32676221551498, 19, [(49, 7), (50, 7)]),
  (32676225483147, 21, [(49, 7), (51, 14)]),
  (32676225483576, 19, [(49, 6)]),
  (32676225483672, 19, [(49, 7)]),
  (32676225487047, 21, [(49, 7), (51, 8)]),
  (32676225487750, 21, [(49, 7)]),
  (32676259043385, 19, [(49, 6), (53, 9)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem page47_valid : page47.all valid = true := by decide +kernel

def rows : List Row := page0 ++ page1 ++ page2 ++ page3 ++ page4 ++ page5 ++ page6 ++ page7 ++ page8 ++ page9 ++ page10 ++ page11 ++ page12 ++ page13 ++ page14 ++ page15 ++ page16 ++ page17 ++ page18 ++ page19 ++ page20 ++ page21 ++ page22 ++ page23 ++ page24 ++ page25 ++ page26 ++ page27 ++ page28 ++ page29 ++ page30 ++ page31 ++ page32 ++ page33 ++ page34 ++ page35 ++ page36 ++ page37 ++ page38 ++ page39 ++ page40 ++ page41 ++ page42 ++ page43 ++ page44 ++ page45 ++ page46 ++ page47

set_option maxRecDepth 131072 in
theorem all_valid : rows.all valid = true := by
  simp only [rows,List.all_append,
    page0_valid,page1_valid,page2_valid,page3_valid,page4_valid,page5_valid,page6_valid,page7_valid,page8_valid,page9_valid,page10_valid,page11_valid,page12_valid,page13_valid,page14_valid,page15_valid,page16_valid,page17_valid,page18_valid,page19_valid,page20_valid,page21_valid,page22_valid,page23_valid,page24_valid,page25_valid,page26_valid,page27_valid,page28_valid,page29_valid,page30_valid,page31_valid,page32_valid,page33_valid,page34_valid,page35_valid,page36_valid,page37_valid,page38_valid,page39_valid,page40_valid,page41_valid,page42_valid,page43_valid,page44_valid,page45_valid,page46_valid,page47_valid,Bool.and_self]

theorem opposite_at_most_seventeen {s : Nat → Bool} (row : Row) (member : row ∈ rows)
    (free : Free s 90) (held : Known s row.1) : count s 45 45 ≤ 17 := by
  have yes := List.all_eq_true.mp all_valid row member
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact certified (pieces row.2.1) yes.1 row.2.2 yes.2 free held

end OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.HereditaryPairs

#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.HereditaryPairs.opposite_at_most_seventeen

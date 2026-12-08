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

namespace OMA.Erdos142P23.FourTermInterval.Portable23.MovingWindow

def cropped (s : Nat → Bool) (a j : Nat) : Bool :=
  if j+a < 90 then s (j+a) else false

private theorem cropped_selected {s : Nat → Bool} {a j : Nat}
    (selected : cropped s a j = true) : j+a < 90 ∧ s (j+a) = true := by
  by_cases inside : j+a < 90
  · exact ⟨inside, by simpa only [cropped, if_pos inside] using selected⟩
  · simp [cropped, inside] at selected

theorem cropped_free {s : Nat → Bool} (free : Free s 90) (a : Nat) :
    Free (cropped s a) 90 := by
  intro q d pos _ h0 h1 h2 h3
  have z0 := (cropped_selected h0).2
  have z1 := (cropped_selected h1).2
  have z2 := (cropped_selected h2).2
  obtain ⟨edge, z3⟩ := cropped_selected h3
  apply free (q+a) d pos (by omega) z0
  · have eq : q+a+d = q+d+a := by omega
    rw [eq]
    exact z1
  · have eq : q+a+2*d = q+2*d+a := by omega
    rw [eq]
    exact z2
  · have eq : q+a+3*d = q+3*d+a := by omega
    rw [eq]
    exact z3

theorem cropped_count (s : Nat → Bool) (a i n : Nat) (inside : i+n+a ≤ 90) :
    count (cropped s a) i n = count s (i+a) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (i+1) (by omega)
    have atHead : i+a < 90 := by omega
    have eq : (i+a)+1 = i+1+a := by omega
    simp only [count, cropped, if_pos atHead] at ⊢
    rw [eq]
    exact congrArg (fun t => (if s (i+a) then 1 else 0) + t) ih'

theorem right_shift_bound (s : Nat → Bool) (a limit cap : Nat) (small : a ≤ 45)
    (virtual : count (cropped s a) 45 45 ≤ limit)
    (prefixBound : count s 45 a ≤ cap) : count s 45 45 ≤ limit + cap := by
  have shorter := count_append (cropped s a) 45 (45-a) a
  have original := count_append s 45 a (45-a)
  have e1 : (45-a)+a = 45 := by omega
  have e2 : a+(45-a) = 45 := by omega
  rw [e1, cropped_count s a 45 (45-a) (by omega)] at shorter
  rw [e2] at original
  omega

theorem known_cropped {s : Nat → Bool} {word : Nat} (held : Known s word) (a : Nat) :
    Known (cropped s a) (word >>> a) := by
  intro i hit
  have previous : word.testBit (i+a) = true := by
    simpa only [Nat.testBit_shiftRight, Nat.add_comm] using hit
  obtain ⟨inside,chosen⟩ := held _ previous
  exact ⟨by omega, by simpa only [cropped, if_pos inside] using chosen⟩

theorem known_insert {s : Nat → Bool} {word i : Nat} (held : Known s word)
    (within : i < 90) (chosen : s i = true) : Known s (word ||| 2^i) := by
  intro j hit
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hit
  rcases hit with old | same
  · exact held j old
  · subst j
    exact ⟨within,chosen⟩

/-- Closing both first-site branches pays precisely one site on the selected branch. -/
theorem one_step {s : Nat → Bool} {word k : Nat} (free : Free s 90) (held : Known s word)
    (clear : ∀ t, Free t 90 → Known t (word >>> 1) → count t 45 45 ≤ k+1)
    (marked : ∀ t, Free t 90 → Known t ((word >>> 1) ||| 2^44) → count t 45 45 ≤ k) :
    count s 45 45 ≤ k+1 := by
  have legal := cropped_free free 1
  have known := known_cropped held 1
  cases h : s 45 with
  | false =>
    have virtual := clear _ legal known
    have prefixBound : count s 45 1 ≤ 0 := by simp [count,h]
    have bound := right_shift_bound s 1 (k+1) 0 (by decide) virtual prefixBound
    simpa using bound
  | true =>
    have sat : cropped s 1 44 = true := by simpa [cropped] using h
    have virtual := marked _ legal (known_insert known (by decide) sat)
    have prefixBound : count s 45 1 ≤ 1 := count_le s 45 1
    exact right_shift_bound s 1 k 1 (by decide) virtual prefixBound

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem half_28424723089208 {s : Nat → Bool} (free : Free s 90) (held : Known s 28424723089208) :
    count s 45 45 ≤ 18 := by
  apply one_step (k := 17) free held
  · intro t f h
    exact PartitionBounds.PairCover.certified (List.replicate 21 1 ++ [24]) (by decide)
      [(54, 11)] (by decide +kernel) f h
  · intro t f h
    exact PartitionBounds.PairCover.certified (List.replicate 21 1 ++ [24]) (by decide)
      [(54, 10)] (by decide +kernel) f h

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem half_15891768675228 {s : Nat → Bool} (free : Free s 90) (held : Known s 15891768675228) :
    count s 45 45 ≤ 18 := by
  apply one_step (k := 17) free held
  · intro t f h
    exact PartitionBounds.PairCover.certified (List.replicate 19 1 ++ [26]) (by decide)
      [(47, 14), (50, 13)] (by decide +kernel) f h
  · intro t f h
    exact PartitionBounds.PairCover.certified (List.replicate 21 1 ++ [24]) (by decide)
      [(47, 3)] (by decide +kernel) f h

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem half_23818576087898 {s : Nat → Bool} (free : Free s 90) (held : Known s 23818576087898) :
    count s 45 45 ≤ 18 := by
  apply one_step (k := 17) free held
  · intro t f h
    exact PartitionBounds.PairCover.certified (List.replicate 19 1 ++ [26]) (by decide)
      [(52, 9)] (by decide +kernel) f h
  · intro t f h
    exact PartitionBounds.PairCover.certified (List.replicate 21 1 ++ [24]) (by decide)
      [] (by decide +kernel) f h

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem half_15891863464794 {s : Nat → Bool} (free : Free s 90) (held : Known s 15891863464794) :
    count s 45 45 ≤ 18 := by
  apply one_step (k := 17) free held
  · intro t f h
    exact PartitionBounds.PairCover.certified (List.replicate 19 1 ++ [26]) (by decide)
      [(48, 13)] (by decide +kernel) f h
  · intro t f h
    exact PartitionBounds.PairCover.certified (List.replicate 19 1 ++ [26]) (by decide)
      [] (by decide +kernel) f h

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem half_21552707101146 {s : Nat → Bool} (free : Free s 90) (held : Known s 21552707101146) :
    count s 45 45 ≤ 18 := by
  apply one_step (k := 17) free held
  · intro t f h
    exact PartitionBounds.PairCover.certified (List.replicate 19 1 ++ [26]) (by decide)
      [] (by decide +kernel) f h
  · intro t f h
    exact PartitionBounds.PairCover.certified (List.replicate 21 1 ++ [24]) (by decide)
      [(53, 9)] (by decide +kernel) f h

end OMA.Erdos142P23.FourTermInterval.Portable23.MovingWindow

#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.MovingWindow.one_step
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.MovingWindow.half_28424723089208
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.MovingWindow.half_15891768675228
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.MovingWindow.half_23818576087898
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.MovingWindow.half_15891863464794
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.MovingWindow.half_21552707101146

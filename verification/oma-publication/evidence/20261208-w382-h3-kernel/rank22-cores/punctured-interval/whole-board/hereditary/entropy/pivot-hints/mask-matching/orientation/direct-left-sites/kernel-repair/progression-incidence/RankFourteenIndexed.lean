module
prelude
public import Lean
public section

namespace OMA.Erdos142P23Suffix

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

namespace FourTermInterval.Extrema
def mask (s : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if s i then 1 else 0) + 2 * mask s (i+1) n

theorem mask_testBit (s : Nat → Bool) (i n j : Nat) (hj : j < n) :
    (mask s i n).testBit j = s (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      cases e : s i <;> simp [mask, e, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ, mask]
      have eq : ((if s i = true then 1 else 0) + 2 * mask s (i+1) n)/2 = mask s (i+1) n := by
        split <;> omega
      rw [eq, ih (i+1) j (by omega)]
      congr 1
      omega
end FourTermInterval.Extrema

namespace Erdos142Interval90.PhysicalDecision
open FourTermInterval FourTermInterval.Capped

/-- Every set bit denotes an actual selected site of the physical interval. -/
def Known (s : Nat → Bool) (word : Nat) := ∀ i, word.testBit i = true → i < 90 ∧ s i = true

/-- The fourth site of a progression can be any of its four positions. -/
def forced (w d : Nat) : Nat :=
  (((w >>> d) &&& (w >>> (2*d))) &&& (w >>> (3*d))) |||
  (((w <<< d) &&& (w >>> d)) &&& (w >>> (2*d))) |||
  (((w <<< (2*d)) &&& (w <<< d)) &&& (w >>> d)) |||
  (((w <<< (3*d)) &&& (w <<< (2*d))) &&& (w <<< d))

theorem forced_clear {s : Nat → Bool} (free : Free s 90) {w : Nat} (known : Known s w)
    (i d : Nat) (inside : i < 90) (pos : 0 < d) (on : s i = true) :
    (forced w d).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have shiftRight (k : Nat) : (w >>> k).testBit i = w.testBit (i+k) := by
    simp only [Nat.testBit_shiftRight,Nat.add_comm]
  simp only [forced,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
    shiftRight,Nat.testBit_shiftLeft,decide_eq_true_eq] at hit
  rcases hit with ((a | b) | c) | d'
  · exact free i d pos (known _ a.2).1 on (known _ a.1.1).2 (known _ a.1.2).2 (known _ a.2).2
  · obtain ⟨⟨⟨first,point⟩,third⟩,last⟩ := b
    have eq1 : i-d+d=i := by omega
    have eq2 : i-d+2*d=i+d := by omega
    have eq3 : i-d+3*d=i+2*d := by omega
    apply free (i-d) d pos (by rw [eq3]; exact (known _ last).1) (known _ point).2
    · simpa only [eq1] using on
    · simpa only [eq2] using (known _ third).2
    · simpa only [eq3] using (known _ last).2
  · obtain ⟨⟨⟨first,point⟩,⟨_,second⟩⟩,last⟩ := c
    have eq1 : i-2*d+d=i-d := by omega
    have eq2 : i-2*d+2*d=i := by omega
    have eq3 : i-2*d+3*d=i+d := by omega
    apply free (i-2*d) d pos (by rw [eq3]; exact (known _ last).1) (known _ point).2
    · simpa only [eq1] using (known _ second).2
    · simpa only [eq2] using on
    · simpa only [eq3] using (known _ last).2
  · obtain ⟨⟨⟨first,point⟩,⟨_,second⟩⟩,⟨_,third⟩⟩ := d'
    have eq1 : i-3*d+d=i-2*d := by omega
    have eq2 : i-3*d+2*d=i-d := by omega
    have eq3 : i-3*d+3*d=i := by omega
    apply free (i-3*d) d pos (by rwa [eq3]) (known _ point).2
    · simpa only [eq1] using (known _ second).2
    · simpa only [eq2] using (known _ third).2
    · simpa only [eq3] using on

def forbidden (word : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => forced word (k+1) ||| forbidden word k

theorem forbidden_clear {s : Nat → Bool} (free : Free s 90) {w : Nat} (known : Known s w)
    {i : Nat} (inside : i < 90) (selected : s i = true) (k : Nat) :
    (forbidden w k).testBit i = false := by
  induction k with
  | zero => simp [forbidden]
  | succ k ih => simp only [forbidden,Nat.testBit_or,forced_clear free known i (k+1) inside
      (Nat.zero_lt_succ k) selected,ih,Bool.or_self]

theorem count_mono {s t : Nat → Bool} (a n : Nat)
    (supported : ∀ i, a ≤ i → i < a+n → s i = true → t i = true) :
    count s a n ≤ count t a n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have tail := ih (a+1) (fun i lo hi => supported i (by omega) (by omega))
    rw [count,count]
    cases hs : s a with
    | false => cases t a <;> simp <;> omega
    | true =>
      have ht := supported a (Nat.le_refl _) (by omega) hs
      simp only [ht,↓reduceIte]
      omega
end Erdos142Interval90.PhysicalDecision

namespace FourTermInterval.AvailabilityCatalogue
def available (width banned : Nat) : Nat := (2^width-1) ^^^ (banned % 2^width)
theorem bit_of_clear {width banned i : Nat} (inside : i < width)
    (clear : banned.testBit i = false) : (available width banned).testBit i = true := by
  unfold available
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    decide_eq_true inside, clear] <;> rfl
end FourTermInterval.AvailabilityCatalogue

namespace Erdos142Interval90.ImplicitTwelve
open FourTermInterval FourTermInterval.Capped
open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.PhysicalDecision

def Supports (s : Nat → Bool) (word : Nat) : Prop :=
  ∀ i, i < 90 → s i = true → word.testBit i = true

def permitted (on : Nat) : Nat := available 90 (forbidden on 29)

theorem supported {s : Nat → Bool} (free : Free s 90) {on : Nat} (held : Known s on) :
    Supports s (permitted on) := by
  intro i inside selected
  have clear := forbidden_clear free held inside selected 29
  exact bit_of_clear inside clear

end Erdos142Interval90.ImplicitTwelve

namespace Erdos142Interval90.DirectionalAvailability

open FourTermInterval FourTermInterval.AvailabilityCatalogue Erdos142Interval90.PhysicalDecision

/-- With the next site smallest (or largest), just one of the four AP positions can be missing. -/
def triple (first : Bool) (word d : Nat) : Nat :=
  if first then ((word >>> d) &&& (word >>> (2*d))) &&& (word >>> (3*d))
  else ((word <<< (3*d)) &&& (word <<< (2*d))) &&& (word <<< d)

def excluded (first : Bool) (word : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => triple first word (d+1) ||| excluded first word d

def allowed (first : Bool) (limit word : Nat) : Nat := available 90 (excluded first word limit)

private theorem triple_clear {s : Nat → Bool} (free : Free s 90) {word : Nat} (held : Known s word)
    (first : Bool) (i d : Nat) (inside : i < 90) (positive : 0 < d) (occupied : s i = true) :
    (triple first word d).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have total : (forced word d).testBit i = true := by
    simp only [forced,Nat.testBit_or,Bool.or_eq_true]
    cases first with
    | false => exact Or.inr hit
    | true => exact Or.inl (Or.inl (Or.inl hit))
  exact Bool.noConfusion (total.symm.trans (forced_clear free held i d inside positive occupied))

theorem supports {s : Nat → Bool} (free : Free s 90) {word : Nat} (held : Known s word)
    (first : Bool) (limit : Nat) : ImplicitTwelve.Supports s (allowed first limit word) := by
  intro i inside occupied
  apply bit_of_clear inside
  induction limit with
  | zero => simp [excluded]
  | succ k ih =>
    simp only [excluded,Nat.testBit_or,triple_clear free held first i (k+1) inside
      (Nat.zero_lt_succ k) occupied,ih,Bool.or_self]
end Erdos142Interval90.DirectionalAvailability

namespace Erdos142Interval90.LeftTwentyThree
open FourTermInterval FourTermInterval.Capped
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.ImplicitTwelve

abbrev caps : List Nat := [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14]

def nextBoard (word : Nat) : Nat :=
  Erdos142Interval90.DirectionalAvailability.allowed true 14 word

def choose (start : Nat) (accept : Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | _, 0, word, _ => accept word
  | 0, _+1, _, _ => true
  | n+1, k+1, word, board =>
    let site := start+n
    let next := word ||| 2^site
    decide (min (bound caps (n+1)) (count board.testBit start (n+1)) < k+1) ||
      (choose start accept n (k+1) word board &&
        (!(board.testBit site) || choose start accept n k next (nextBoard next)))

theorem choose_sound {s : Nat → Bool} {start : Nat} (free : Free s 90)
    (accept : Nat → Bool) {P : Prop}
    (finish : ∀ word, Known s word → accept word = true → P)
    (n k word board : Nat) (area : start+n ≤ 90) (held : Known s word)
    (possible : Supports s board) (size : count s start n = k)
    (ok : choose start accept n k word board = true) : P := by
  induction n generalizing k word board with
  | zero =>
    cases k with
    | zero => exact finish word held ok
    | succ k => simp [count] at size
  | succ n ih =>
    cases k with
    | zero => exact finish word held ok
    | succ k =>
      have upper := bound_sound (show CapsValid caps from ForwardCap44.all) free start (n+1) area
      have supportCount := count_mono (s := s) (t := board.testBit) start (n+1)
        (fun j _ below on => possible j (by omega) on)
      have enough : k+1 ≤ min (bound caps (n+1)) (count board.testBit start (n+1)) := by
        rw [← size]
        exact Nat.le_min.mpr ⟨upper, supportCount⟩
      simp only [choose, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at ok
      rcases ok with cut | ⟨without, withSite⟩
      · omega
      · have split := count_append s start n 1
        cases on : s (start+n) with
        | false =>
          have unit : count s (start+n) 1 = 0 := by simp [count, on]
          rw [unit] at split
          exact ih (k+1) word board (by omega) held possible (by omega) without
        | true =>
          have unit : count s (start+n) 1 = 1 := by simp [count, on]
          rw [unit] at split
          let next := word ||| 2^(start+n)
          have known : Known s next := by
            intro j value
            simp only [next, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at value
            rcases value with before | same
            · exact held j before
            · subst j
              exact ⟨by omega, on⟩
          have permitted := possible (start+n) (by omega) on
          have step : choose start accept n k next (nextBoard next) = true := by
            simpa [next, permitted] using withSite
          exact ih k next (nextBoard next) (by omega) known
            (Erdos142Interval90.DirectionalAvailability.supports free known true 14) (by omega) step

/-- Classify the 23-site suffix before selecting the remaining sites among the first 22. -/
def checkRank (test : Nat → Bool) (k : Nat) : Bool :=
  choose 22 (fun tail => choose 0 test 22 (23-k) tail (nextBoard tail))
    23 k 0 (nextBoard 0)

theorem rank_covers {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23)
    (k : Nat) (size : count s 22 23 = k) (test : Nat → Bool) {P : Prop}
    (finish : ∀ w, Known s w → test w = true → P) (checked : checkRank test k = true) : P := by
  have split : count s 0 45 = count s 0 22 + count s 22 23 := count_append s 0 22 23
  rw [left, size] at split
  have front : count s 0 22 = 23-k := by omega
  have empty : Known s 0 := by intro j bit; simp at bit
  refine choose_sound (start := 22) free
    (fun tail => choose 0 test 22 (23-k) tail (nextBoard tail)) ?_
    23 k 0 (nextBoard 0) (by decide) empty
    (Erdos142Interval90.DirectionalAvailability.supports free empty true 14) size checked
  intro tail held finishTail
  exact choose_sound (start := 0) free test finish 22 (23-k) tail (nextBoard tail)
    (by decide) held (Erdos142Interval90.DirectionalAvailability.supports free held true 14)
    front finishTail

end Erdos142Interval90.LeftTwentyThree

end OMA.Erdos142P23Suffix

namespace OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalRank14
open _root_.OMA.Erdos142P23Suffix.FourTermInterval
open _root_.OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalDecision
open _root_.OMA.Erdos142P23Suffix.Erdos142Interval90.LeftTwentyThree

set_option maxRecDepth 131072 in
def words : List Nat :=
  [25179493254971,29501488639207,29501488639213,29501488639339,29501488639431,29501488639435,29501488639437,29501488639438,30284808480569,30284808484073,30284808484409,30284808484465,30284808484577,31719856024027,31719856024807,31719856024813,31719856024891,31719856024939,31719856025031,31719856025035] ++
  [31719856025037,31719856025038,31719856049863,31719856056007,31719856057543,31719856057797,31719856087515,31719856089499,31719856089561,31719856122321,32588899156919]

def recognized (word : Nat) : Bool := words.contains word

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem enumeration : checkRank recognized 14 = true := by decide +kernel

theorem all_words {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23)
    (suffix : count s 22 23 = 14) : ∃ word, word ∈ words ∧ Known s word := by
  refine rank_covers free left 14 suffix recognized ?_ enumeration
  intro word held hit
  exact ⟨word, List.contains_iff_mem.mp hit, held⟩

end OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalRank14


namespace OMA.Erdos142.Omission

/-- Count the physically missing sites on a list of possible omissions. -/
def weight (missing : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if missing x then 1 else 0) + weight missing xs

def Needs (missing : Nat → Bool) (xs : List Nat) : Prop :=
  ∃ x ∈ xs, missing x = true

private theorem andParts {a b : Bool} (accepted : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

theorem positive_of_witness {missing : Nat → Bool} {xs : List Nat}
    (h : Needs missing xs) : 0 < weight missing xs := by
  obtain ⟨x, hx, on⟩ := h
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with eq | later
    · subst y
      simp [weight, on] <;> omega
    · have tail := ih later
      simp only [weight]
      omega

/-- Separate a potential missing set into a row and its complement. -/
theorem split_weight (missing member : Nat → Bool) (xs : List Nat) :
    weight missing xs = weight missing (xs.filter member) +
      weight missing (xs.filter (fun j => !(member j))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hit : member x <;> simp [List.filter_cons, hit, weight, ih] <;> omega

/-- A row of required omissions needs a witness even after all other sites
have been fixed as present. -/
theorem project_required {missing : Nat → Bool} {original eligible : List Nat}
    (h : Needs missing original)
    (fixed : ∀ x ∈ original, x ∉ eligible → missing x = false) :
    Needs missing eligible := by
  obtain ⟨x, hx, on⟩ := h
  by_cases possible : x ∈ eligible
  · exact ⟨x, possible, on⟩
  · have off := fixed x hx possible
    rw [off] at on
    contradiction

def rest (xs row : List Nat) : List Nat := xs.filter (fun j => !(row.contains j))

/-- Check that each row consumes only sites which preceding rows did not use. -/
def packed : List Nat → List (List Nat) → Bool
  | _, [] => true
  | xs, row::rows => row.all xs.contains && packed (rest xs row) rows

theorem packing_lower_bound {missing : Nat → Bool} (rows : List (List Nat)) (xs : List Nat)
    (certified : packed xs rows = true)
    (needs : ∀ row ∈ rows, Needs missing row) :
    rows.length ≤ weight missing xs := by
  induction rows generalizing xs with
  | nil => simp
  | cons row rows ih =>
    have both := _root_.OMA.Erdos142.Omission.andParts certified
    have head := needs row (by simp)
    have tail := ih (rest xs row) both.2 (fun r hr => needs r (by simp [hr]))
    obtain ⟨j, contained, absent⟩ := head
    have inside := List.all_eq_true.mp both.1 j contained
    have inSelected : j ∈ xs.filter row.contains := by
      exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp inside, List.contains_iff_mem.mpr contained⟩
    have positive := positive_of_witness (xs := xs.filter row.contains) ⟨j, inSelected, absent⟩
    have budget := split_weight missing row.contains xs
    change rows.length ≤ weight missing (xs.filter (fun j => !(row.contains j))) at tail
    simp only [List.length_cons]
    omega

/-- Every branch treats the first missing site of the active row as absent
and all its predecessors as present. -/
def EveryFirst (P : List Nat → Nat → Prop) : List Nat → List Nat → Prop
  | _, [] => True
  | earlier, x::xs => P earlier x ∧ EveryFirst P (x::earlier) xs

theorem first_witness {missing : Nat → Bool} {P : List Nat → Nat → Prop}
    (row earlier : List Nat) (needs : Needs missing row)
    (held : ∀ y ∈ earlier, missing y = false) (checked : EveryFirst P earlier row) :
    ∃ previous x, P previous x ∧ (∀ y ∈ previous, missing y = false) ∧ missing x = true := by
  induction row generalizing earlier with
  | nil => obtain ⟨x, hx, _⟩ := needs; simp at hx
  | cons x xs ih =>
    have children : P earlier x ∧ EveryFirst P (x::earlier) xs := checked
    cases present : missing x with
    | true => exact ⟨earlier, x, children.1, held, present⟩
    | false =>
      obtain ⟨y, hy, on⟩ := needs
      have later : y ∈ xs := by
        rcases List.mem_cons.mp hy with eq | hy'
        · subst y
          rw [present] at on
          contradiction
        · exact hy'
      apply ih (x::earlier) ⟨y, later, on⟩ _ children.2
      intro y hy
      rcases List.mem_cons.mp hy with eq | hy'
      · simpa [eq] using present
      · exact held y hy'

theorem cost_of_omission {missing : Nat → Bool} (xs : List Nat) (x : Nat)
    (available : x ∈ xs) (absent : missing x = true) :
    weight missing (rest xs [x]) + 1 ≤ weight missing xs := by
  have single : x ∈ xs.filter ([x] : List Nat).contains := by
    exact List.mem_filter.mpr ⟨available, by simp⟩
  have one := positive_of_witness (xs := xs.filter ([x] : List Nat).contains) ⟨x, single, absent⟩
  have combined := split_weight missing ([x] : List Nat).contains xs
  unfold rest
  omega

/-- If every first-omission branch requires its residual budget, a further
unit of budget is necessary at their parent. -/
theorem split_lower_bound {missing : Nat → Bool} (xs row : List Nat) (budget : Nat)
    (needs : Needs missing row)
    (children : EveryFirst (fun earlier x =>
      x ∈ xs ∧ ((∀ y ∈ earlier, missing y = false) → missing x = true →
        budget ≤ weight missing (rest xs [x]))) [] row) :
    budget < weight missing xs := by
  obtain ⟨earlier, x, cert, held, absent⟩ := first_witness row [] needs
    (by intro y hy; simp at hy) children
  have localBound := cert.2 held absent
  have cost := cost_of_omission xs x cert.1 absent
  omega

/-- Every physical positive-step four-term progression on a free board
contains a missing site. -/
def Free (s : Nat → Bool) (N : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a+3*d<N →
    s a=true → s (a+d)=true → s (a+2*d)=true → s (a+3*d)=true → False

theorem physical_row {s : Nat → Bool} {N : Nat} (free : Free s N)
    (a d : Nat) (step : 0<d) (inside : a+3*d<N) :
    Needs (fun j => !(s j)) [a,a+d,a+2*d,a+3*d] := by
  cases h0 : s a with
  | false => exact ⟨a, by simp, by simp [h0]⟩
  | true =>
    cases h1 : s (a+d) with
    | false => exact ⟨a+d, by simp, by simp [h1]⟩
    | true =>
      cases h2 : s (a+2*d) with
      | false => exact ⟨a+2*d, by simp, by simp [h2]⟩
      | true =>
        cases h3 : s (a+3*d) with
        | false => exact ⟨a+3*d, by simp, by simp [h3]⟩
        | true => exact (free a d step inside h0 h1 h2 h3).elim

end OMA.Erdos142.Omission


namespace OMA.Erdos142.Omission

abbrev RowDB := Nat → Option (List Nat)

/-- A referenced AP has to be active, and all the places it could still
force an omission on are obtained by removing the sites held present. -/
def visible (lookup : RowDB) (candidateSites held : List Nat) (key : Nat) : Option (List Nat) :=
  match lookup key with
  | none => none
  | some row => if row.all candidateSites.contains then some (rest row held) else none

theorem visible_sound {missing : Nat → Bool} (lookup : RowDB)
    (required : ∀ key row, lookup key = some row → Needs missing row)
    (candidateSites held : List Nat) (locked : ∀ x ∈ held, missing x = false)
    (key : Nat) (residual : List Nat) (found : visible lookup candidateSites held key = some residual) :
    Needs missing residual ∧ ∀ x ∈ residual, x ∈ candidateSites := by
  cases readBack : lookup key with
  | none => simp [visible, readBack] at found
  | some row =>
    by_cases active : row.all candidateSites.contains = true
    · have equal : rest row held = residual := by simpa [visible, readBack, active] using found
      subst residual
      constructor
      · apply project_required (required key row readBack)
        intro x hx unavailable
        by_cases hxHeld : x ∈ held
        · exact locked x hxHeld
        · exfalso
          apply unavailable
          apply List.mem_filter.mpr
          exact ⟨hx, by simp [List.contains_iff_mem, hxHeld]⟩
      · intro x hx
        have member := (List.mem_filter.mp hx).1
        exact List.contains_iff_mem.mp (List.all_eq_true.mp active x member)
    · simp [visible, readBack, active] at found

def visibleRows (lookup : RowDB) (candidateSites held : List Nat) :
    List Nat → Option (List (List Nat))
  | [] => some []
  | key::keys =>
    match visible lookup candidateSites held key, visibleRows lookup candidateSites held keys with
    | some row, some rows => some (row::rows)
    | _, _ => none

theorem visibleRows_sound {missing : Nat → Bool} (lookup : RowDB)
    (required : ∀ key row, lookup key = some row → Needs missing row)
    (u held : List Nat) (locked : ∀ x ∈ held, missing x = false)
    (keys : List Nat) (rs : List (List Nat)) (accepted : visibleRows lookup u held keys = some rs) :
    ∀ row ∈ rs, Needs missing row := by
  induction keys generalizing rs with
  | nil =>
    have eq : ([] : List (List Nat)) = rs := by simpa [visibleRows] using accepted
    subst rs
    simp
  | cons key keys ih =>
    cases front : visible lookup u held key with
    | none => simp [visibleRows, front] at accepted
    | some r =>
      cases back : visibleRows lookup u held keys with
      | none => simp [visibleRows, front, back] at accepted
      | some tail =>
        have eq : r::tail = rs := by simpa [visibleRows, front, back] using accepted
        subst rs
        intro row hr
        rcases List.mem_cons.mp hr with first | later
        · subst row
          exact (visible_sound lookup required u held locked key r front).1
        · exact ih tail back row later

inductive Tree where
  | enough
  | matching (rows : List Nat)
  | completed (row : Nat)
  | branch (row : Nat) (children : List Tree)

def checkChildren (next : List Nat → List Nat → Nat → Tree → Bool)
    (candidateSites : List Nat) (requiredCount : Nat) :
    List Nat → List Nat → List Tree → Bool
  | _, [], [] => true
  | earlier, x::xs, child::children =>
    next (rest candidateSites [x]) earlier requiredCount child &&
      checkChildren next candidateSites requiredCount (x::earlier) xs children
  | _, _, _ => false

theorem children_sound {missing : Nat → Bool}
    (next : List Nat → List Nat → Nat → Tree → Bool)
    (next_sound : ∀ u held want proof, (∀ x ∈ held, missing x = false) →
      next u held want proof = true → want ≤ weight missing u)
    (u : List Nat) (want : Nat) (row earlier : List Nat) (children : List Tree)
    (subset : ∀ x ∈ row, x ∈ u)
    (accepted : checkChildren next u want earlier row children = true) :
    EveryFirst (fun prior x => x ∈ u ∧ ((∀ y ∈ prior, missing y = false) →
      want ≤ weight missing (rest u [x]))) earlier row := by
  induction row generalizing earlier children with
  | nil => trivial
  | cons x xs ih =>
    cases children with
    | nil => simp [checkChildren] at accepted
    | cons child children =>
      have pair := _root_.OMA.Erdos142.Omission.andParts accepted
      constructor
      · exact ⟨subset x (by simp), fun hold => next_sound _ _ _ child hold pair.1⟩
      · exact ih (x::earlier) children (fun y hy => subset y (by simp [hy])) pair.2

/-- Fuel is a bound on certificate depth. Its exhaustion cannot discharge
a mathematical obligation. -/
def verify (lookup : RowDB) :
    Nat → List Nat → List Nat → Nat → Tree → Bool
  | 0, _, _, _, _ => false
  | _+1, _, _, 0, _ => true
  | _+1, _, _, _+1, .enough => false
  | _+1, u, held, n+1, .matching keys =>
    match visibleRows lookup u held keys with
    | none => false
    | some rows => decide (n+1 ≤ rows.length) && packed u rows
  | _+1, u, held, _+1, .completed key =>
    match visible lookup u held key with
    | some [] => true
    | _ => false
  | fuel+1, u, held, n+1, .branch key children =>
    match visible lookup u held key with
    | none => false
    | some row => checkChildren (verify lookup fuel) u n held row children

theorem verify_sound {missing : Nat → Bool} (lookup : RowDB)
    (required : ∀ key row, lookup key = some row → Needs missing row)
    (fuel : Nat) (u held : List Nat) (want : Nat) (proof : Tree)
    (locked : ∀ x ∈ held, missing x = false) (accepted : verify lookup fuel u held want proof = true) :
    want ≤ weight missing u := by
  induction fuel generalizing u held want proof with
  | zero => simp [verify] at accepted
  | succ fuel ih =>
    cases want with
    | zero => omega
    | succ n =>
      cases proof with
      | enough => simp [verify] at accepted
      | matching keys =>
        cases rowsEq : visibleRows lookup u held keys with
        | none => simp [verify, rowsEq] at accepted
        | some rows =>
          have h : n+1 ≤ rows.length ∧ packed u rows = true := by
            simpa [verify, rowsEq, Bool.and_eq_true] using accepted
          exact Nat.le_trans h.1 (packing_lower_bound rows u h.2
            (visibleRows_sound lookup required u held locked keys rows rowsEq))
      | completed key =>
        cases rowEq : visible lookup u held key with
        | none => simp [verify, rowEq] at accepted
        | some row =>
          cases row with
          | nil =>
            obtain ⟨x, hx, _⟩ := (visible_sound lookup required u held locked key [] rowEq).1
            simp at hx
          | cons x xs => simp [verify, rowEq] at accepted
      | branch key children =>
        cases rowEq : visible lookup u held key with
        | none => simp [verify, rowEq] at accepted
        | some row =>
          have active := visible_sound lookup required u held locked key row rowEq
          have checked : checkChildren (verify lookup fuel) u n held row children = true := by
            simpa [verify, rowEq] using accepted
          have allBranches := children_sound (verify lookup fuel) ih u n row held children active.2 checked
          obtain ⟨earlier, x, branch, heldEarlier, absent⟩ :=
            first_witness row held active.1 locked allBranches
          have lower := branch.2 heldEarlier
          have unit := cost_of_omission u x branch.1 absent
          omega

end OMA.Erdos142.Omission


namespace OMA.Erdos142.Omission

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


def physicalSites (start : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => start :: physicalSites (start+1) n

theorem physicalSites_inside (start n : Nat) {x : Nat} (hx : x ∈ physicalSites start n) :
    start ≤ x ∧ x < start+n := by
  induction n generalizing start with
  | zero => simp [physicalSites] at hx
  | succ n ih =>
    rcases List.mem_cons.mp hx with first | later
    · omega
    · have h := ih (start+1) later
      omega

def available (fixedSites : List Nat) : List Nat :=
  (physicalSites 45 45).filter (allowed fixedSites)

def rightRow (fixedSites : List Nat) (key : Nat) : Option (List Nat) :=
  let a := key % 90
  let d := key / 90 + 1
  let points := [a,a+d,a+2*d,a+3*d]
  let left := points.filter (fun x => decide (x<45))
  if decide (a+3*d<90) && left.all fixedSites.contains then
    some (points.filter (fun x => decide (45≤x)))
  else none

theorem rightRow_required {s : Nat → Bool} (free : Free s 90)
    (fixedSites : List Nat) (prior : ∀ x ∈ fixedSites, s x = true)
    (key : Nat) (row : List Nat) (readBack : rightRow fixedSites key = some row) :
    Needs (fun j => !(s j)) row := by
  let a := key % 90
  let d := key / 90 + 1
  let points := [a,a+d,a+2*d,a+3*d]
  let left := points.filter (fun x => decide (x<45))
  change (if decide (a+3*d<90) && left.all fixedSites.contains then
    some (points.filter (fun x => decide (45≤x))) else none) = some row at readBack
  by_cases active : (decide (a+3*d<90) && left.all fixedSites.contains) = true
  · have eq : points.filter (fun x => decide (45≤x)) = row := by
      simpa [active] using readBack
    subst row
    obtain ⟨inside, allLeft⟩ := _root_.OMA.Erdos142.Omission.andParts active
    have need := physical_row free a d (by simp [d]) (of_decide_eq_true inside)
    apply project_required (original := points) need
    intro x hx excluded
    have small : x < 45 := by
      by_cases right : 45 ≤ x
      · exact False.elim (excluded (List.mem_filter.mpr ⟨hx, by simp [right]⟩))
      · omega
    have insideLeft : x ∈ left := List.mem_filter.mpr ⟨hx, by simp [small]⟩
    have fixedMember := List.contains_iff_mem.mp (List.all_eq_true.mp allLeft x insideLeft)
    simp [prior x fixedMember]
  · simp [active] at readBack

theorem complement_weight (s : Nat → Bool) (xs : List Nat) :
    weight s xs + weight (fun j => !(s j)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : s x <;> simp [weight, hx] <;> omega

theorem useful_filter (s accept : Nat → Bool) (xs : List Nat)
    (kept : ∀ x ∈ xs, s x = true → accept x = true) :
    weight s (xs.filter accept) = weight s xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => kept y (by simp [hy]))
    cases ha : accept x with
    | true => simp [List.filter_cons, ha, weight, tail]
    | false =>
      have absent : s x = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        have yes := kept x (by simp) on
        rw [ha] at yes
        contradiction
      simp [List.filter_cons, ha, weight, absent, tail]

/-- The verifier at the root consumes actual left occupancy, actual forbidden
right sites and the desired numerical upper bound. Only the original physical
four-term-progression-free statement is assumed. -/
theorem certified_right {s : Nat → Bool} (free : Free s 90)
    (fixedSites : List Nat) (prior : ∀ x ∈ fixedSites, s x = true)
    (goal fuel : Nat) (certificate : Tree)
    (accepted : verify (rightRow fixedSites) fuel (available fixedSites) []
      ((available fixedSites).length-goal) certificate = true) :
    weight s (physicalSites 45 45) ≤ goal := by
  have right := verify_sound (missing := fun j => !(s j)) (rightRow fixedSites)
    (rightRow_required free fixedSites prior) fuel (available fixedSites) []
    ((available fixedSites).length-goal) certificate (by intro j hj; simp at hj) accepted
  have exactTotal := complement_weight s (available fixedSites)
  have kept : weight s (available fixedSites) = weight s (physicalSites 45 45) := by
    apply useful_filter
    intro j hj on
    have inside := physicalSites_inside 45 45 hj
    exact allowed_of_free free (by omega) on prior
  omega

end OMA.Erdos142.Omission


namespace OMA.Erdos142.Omission

def readAPs : Nat → Nat → List Nat × Nat
  | 0, data => ([],data)
  | n+1, data =>
    let tail := readAPs n (data/65536)
    ((data%65536)::tail.1, tail.2)

def parseMany (one : Nat → Option (Tree × Nat)) :
    Nat → Nat → Option (List Tree × Nat)
  | 0, data => some ([],data)
  | n+1, data =>
    match one data with
    | none => none
    | some (first, afterFirst) =>
      match parseMany one n afterFirst with
      | none => none
      | some (more, last) => some (first::more,last)

def decode : Nat → Nat → Option (Tree × Nat)
  | 0, _ => none
  | fuel+1, data =>
    let tag := data%256
    let tail := data/256
    if tag=0 then some (.enough,tail)
    else if tag≤45 then
      let (rows,left) := readAPs tag tail
      some (.matching rows,left)
    else if tag=128 then some (.completed (tail%65536),tail/65536)
    else if 129≤tag ∧ tag≤132 then
      match parseMany (decode fuel) (tag-128) (tail/65536) with
      | none => none
      | some (children,left) => some (.branch (tail%65536) children,left)
    else none

structure Entry where
  word : Nat
  depth : Nat
  encoded : Nat

def leftSites (w : Nat) : List Nat := (List.range 45).filter (fun j => w.testBit j)

def acceptedEntry (e : Entry) : Bool :=
  let fixedSites := leftSites e.word
  match decode e.depth e.encoded with
  | none => false
  | some (tree,left) =>
    decide (left=1) && verify (rightRow fixedSites) e.depth (available fixedSites) []
      ((available fixedSites).length-17) tree

def Statement (word : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → (∀ j ∈ leftSites word, s j = true) →
    weight s (physicalSites 45 45) ≤ 17

theorem entry_sound (e : Entry) (certified : acceptedEntry e = true) : Statement e.word := by
  intro s free held
  cases readBack : decode e.depth e.encoded with
  | none => simp [acceptedEntry,readBack] at certified
  | some witness =>
    obtain ⟨tree,left⟩ := witness
    have ok : left=1 ∧ verify (rightRow (leftSites e.word)) e.depth (available (leftSites e.word))
        [] ((available (leftSites e.word)).length-17) tree = true := by
      simpa [acceptedEntry,readBack,Bool.and_eq_true] using certified
    exact certified_right free (leftSites e.word) held 17 e.depth tree ok.2

/-- The executable lookup is separated from the already checked numerical witnesses. -/
structure Dictionary where
  has : Nat → Bool
  sound : ∀ w, has w = true → Statement w

def bucket (entries : List Entry) (certified : entries.all acceptedEntry = true) : Dictionary where
  has := fun w => entries.any (fun e => e.word == w)
  sound := by
    intro w ok
    obtain ⟨e, belongs, eq⟩ := List.any_eq_true.mp ok
    have same : e.word = w := beq_iff_eq.mp eq
    subst w
    exact entry_sound e (List.all_eq_true.mp certified e belongs)

def fork (pivot : Nat) (left right : Dictionary) : Dictionary where
  has := fun word => if word < pivot then left.has word else right.has word
  sound := by
    intro word good
    by_cases smaller : word < pivot
    · exact left.sound word (by simpa [smaller] using good)
    · exact right.sound word (by simpa [smaller] using good)

/-- A proof for a fixed left support applies to every larger support on the
same physical board. -/
def includesCore (larger smaller : Nat) : Bool :=
  (leftSites smaller).all (fun j => larger.testBit j)

theorem inherit_statement (small large : Nat)
    (contains : includesCore large small = true) (proved : Statement small) : Statement large := by
  intro s free held
  apply proved s free
  intro j hj
  have present := List.all_eq_true.mp contains j hj
  exact held j (List.mem_filter.mpr ⟨(List.mem_filter.mp hj).1, present⟩)

structure ProvedWord where
  word : Nat
  bound : Statement word

def fromEntry (e : Entry) (ok : acceptedEntry e = true) : ProvedWord :=
  ⟨e.word, entry_sound e ok⟩

structure WordMember where
  word : Nat
  parent : ProvedWord

def certifiedMember (m : WordMember) : Bool := includesCore m.word m.parent.word

def inheritedBucket (members : List WordMember) (ok : members.all certifiedMember = true) : Dictionary where
  has := fun w => members.any (fun m => m.word == w)
  sound := by
    intro w recognized
    obtain ⟨m, found, eq⟩ := List.any_eq_true.mp recognized
    have same : m.word = w := beq_iff_eq.mp eq
    subst w
    exact inherit_statement m.parent.word m.word (List.all_eq_true.mp ok m found) m.parent.bound


/-- Canonical Huffman books use consecutive code words at each depth. -/
structure PackedBook where
  counts : List Nat
  symbols : Array Nat

def readSymbol (symbols : Array Nat) : List Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | [], _, _, _ => none
  | count :: more, digitCode, offset, data =>
    if data ≤ 1 then none else
    let code := 2 * digitCode + data % 2
    if code < count then
      (symbols[offset + code]?).map (fun value => (value, data / 2))
    else
      readSymbol symbols more (code - count) (offset + count) (data / 2)

def PackedBook.read (b : PackedBook) (data : Nat) : Option (Nat × Nat) :=
  readSymbol b.symbols b.counts 0 0 data


def sharedBounds (cores : List ProvedWord) : Dictionary where
  has := fun w => cores.any (fun p => includesCore w p.word)
  sound := by
    intro w yes
    obtain ⟨p, _, matched⟩ := List.any_eq_true.mp yes
    exact inherit_statement p.word w matched p.bound


structure HintAlphabet where
  tags : PackedBook
  keys : PackedBook

inductive OmissionHint where
  | enough
  | complete (key : Nat)
  | matching (preferred : List Nat)
  | branch (key : Nat) (children : List OmissionHint)

def readKeys (book : PackedBook) : Nat → Nat → Option (List Nat × Nat)
  | 0, data => some ([], data)
  | n + 1, data => do
    let (key, rest) ← book.read data
    let (later, ending) ← readKeys book n rest
    return (key :: later, ending)

def readChildren (next : Nat → Option (OmissionHint × Nat)) :
    Nat → Nat → Option (List OmissionHint × Nat)
  | 0, data => some ([], data)
  | n + 1, data => do
    let (child, rest) ← next data
    let (children, ending) ← readChildren next n rest
    return (child :: children, ending)

def readHints (book : HintAlphabet) : Nat → Nat → Option (OmissionHint × Nat)
  | 0, _ => none
  | fuel + 1, data => do
    let (tag, rest) ← book.tags.read data
    if tag ≤ 45 then
      let (chosen, ending) ← readKeys book.keys tag rest
      return (.matching chosen, ending)
    else if tag = 64 then return (.enough, rest)
    else if tag = 65 then
      let (key, ending) ← book.keys.read rest
      return (.complete key, ending)
    else if 66 ≤ tag ∧ tag ≤ 69 then
      let (key, middle) ← book.keys.read rest
      let (children, ending) ← readChildren (readHints book fuel) (tag - 65) middle
      return (.branch key children, ending)
    else none

/-- Use absolute board coordinates for a finite mask. -/
def physicalMask (sites : List Nat) : Nat :=
  sites.foldl (fun mask site => mask ||| (1 <<< site)) 0

structure RankedAP where
  key : Nat
  mask : Nat

/-- A key is kept only when all four underlying sites can occur. -/
def activeProgressions (keys : List Nat) (lookup : RowDB)
    (candidateSites : List Nat) : List RankedAP :=
  let allowedMask := physicalMask candidateSites
  keys.filterMap fun key => do
    let sites ← lookup key
    let mask := physicalMask sites
    if (mask &&& allowedMask) == mask then return ⟨key, mask⟩ else none

structure WidthGroups where
  one : List RankedAP := []
  two : List RankedAP := []
  three : List RankedAP := []
  four : List RankedAP := []

/-- One physical progression has at most four available sites. Removing its
lowest set bit distinguishes the four possible nonempty cardinalities. -/
def appendByWidth (row : RankedAP) (groups : WidthGroups) : WidthGroups :=
  let first := row.mask &&& (row.mask - 1)
  if first == 0 then {groups with one := row :: groups.one} else
    let second := first &&& (first - 1)
    if second == 0 then {groups with two := row :: groups.two} else
      let third := second &&& (second - 1)
      if third == 0 then {groups with three := row :: groups.three}
      else {groups with four := row :: groups.four}

/-- Group the active rows by width in one traversal, preserving the fixed
order within each group. -/
def eligibleProgressions (rows : List RankedAP) (candidateSites held : List Nat) : List RankedAP :=
  let live := physicalMask candidateSites
  let present := physicalMask held
  let collect := fun (row : RankedAP) (groups : WidthGroups) =>
    if (row.mask &&& live) != row.mask then groups else
      let freeMask := row.mask ^^^ (row.mask &&& present)
      if freeMask == 0 then groups else
        appendByWidth {row with mask := freeMask} groups
  let groups := rows.foldr collect ({} : WidthGroups)
  groups.one ++ groups.two ++ groups.three ++ groups.four

def takeDisjoint : List RankedAP → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: _, 0, _ => []
  | row :: rows, budget + 1, occupied =>
    if (row.mask &&& occupied) == 0 then
      row.key :: takeDisjoint rows budget (occupied ||| row.mask)
    else takeDisjoint rows (budget + 1) occupied

def realizeChildren (next : List Nat → List Nat → Nat → OmissionHint → Option Tree)
    (candidateSites : List Nat) (need : Nat) : List Nat → List Nat → List OmissionHint → Option (List Tree)
  | _, [], [] => some []
  | earlier, x :: xs, child :: children => do
    let first ← next (rest candidateSites [x]) earlier need child
    let more ← realizeChildren next candidateSites need (x :: earlier) xs children
    return first :: more
  | _, _, _ => none

def realizeHints (lookup : RowDB) (pool : List RankedAP) :
    Nat → List Nat → List Nat → Nat → OmissionHint → Option Tree
  | 0, _, _, _, _ => none
  | _ + 1, _, _, 0, _ => some .enough
  | _ + 1, _, _, _ + 1, .enough => some .enough
  | _ + 1, _, _, _ + 1, .complete key => some (.completed key)
  | _ + 1, candidateSites, held, need + 1, .matching preferred =>
    let rows := eligibleProgressions pool candidateSites held
    let before := preferred.filterMap fun key => rows.find? (fun r => r.key == key)
    some (.matching (takeDisjoint (before ++ rows) (need + 1) 0))
  | fuel + 1, candidateSites, held, need + 1, .branch key hints => do
    let sites ← visible lookup candidateSites held key
    let children ← realizeChildren (realizeHints lookup pool fuel) candidateSites need held sites hints
    return .branch key children

/-- Test occupancy in the 45-site left word by a machine-independent natural bit. -/
def wordSite (word site : Nat) : Bool := decide (site < 45) && word.testBit site

theorem wordSite_eq (word : Nat) : wordSite word = (leftSites word).contains := by
  funext site
  have equivalence : wordSite word site = true ↔ (leftSites word).contains site = true := by
    simp only [wordSite, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
      leftSites, List.mem_filter, List.mem_range]
  cases a : wordSite word site <;> cases b : (leftSites word).contains site <;> simp_all

/-- Read a physical progression with direct bit queries for its left sites. -/
def wordRow (word key : Nat) : Option (List Nat) :=
  let a := key % 90
  let d := key / 90 + 1
  let points := [a,a+d,a+2*d,a+3*d]
  let left := points.filter (fun x => decide (x<45))
  if decide (a+3*d<90) && left.all (wordSite word) then
    some (points.filter (fun x => decide (45≤x)))
  else none

theorem wordRow_eq (word : Nat) : wordRow word = rightRow (leftSites word) := by
  funext key
  simp only [wordRow, rightRow, wordSite_eq]

/-- The right positions whose addition completes no progression with the known word. -/
def wordAvailable (word : Nat) : List Nat :=
  (physicalSites 45 45).filter fun i =>
    (List.range (i / 3 + 1)).all fun d =>
      d == 0 || !(wordSite word (i-d) && wordSite word (i-2*d) && wordSite word (i-3*d))

theorem wordAvailable_eq (word : Nat) : wordAvailable word = available (leftSites word) := by
  simp only [wordAvailable, available, wordSite_eq] <;> rfl

def hintedTree (book : HintAlphabet) (keys : List Nat) (e : Entry) : Option Tree := do
  let (hint, ending) ← readHints book e.depth e.encoded
  if ending != 1 then none else
    let candidateSites := wordAvailable e.word
    let lookup := wordRow e.word
    let pool := activeProgressions keys lookup candidateSites
    realizeHints lookup pool e.depth candidateSites [] (candidateSites.length - 17) hint

def hintedAccepted (book : HintAlphabet) (keys : List Nat) (e : Entry) : Bool :=
  match hintedTree book keys e with
  | none => false
  | some tree =>
    let candidateSites := wordAvailable e.word
    verify (wordRow e.word) e.depth candidateSites [] (candidateSites.length - 17) tree

theorem hintedSound (book : HintAlphabet) (keys : List Nat) (e : Entry)
    (ok : hintedAccepted book keys e = true) : Statement e.word := by
  intro s free held
  cases result : hintedTree book keys e with
  | none => simp [hintedAccepted, result] at ok
  | some tree =>
    have accepted : verify (rightRow (leftSites e.word)) e.depth (available (leftSites e.word))
        [] ((available (leftSites e.word)).length - 17) tree = true := by
      simpa [hintedAccepted, result, wordRow_eq, wordAvailable_eq] using ok
    exact certified_right free (leftSites e.word) held 17 e.depth tree accepted

def useHints (book : HintAlphabet) (keys : List Nat) (e : Entry)
    (ok : hintedAccepted book keys e = true) : ProvedWord :=
  ⟨e.word, hintedSound book keys e ok⟩

def chosenBounds (refs : List (List ProvedWord × Nat)) : Dictionary :=
  sharedBounds (refs.filterMap fun pair => pair.1[pair.2]?)

/-- Bit i of each column denotes the ith progression in the original order. -/
structure IncidenceIndex where
  through : Array Nat
  keys : Array Nat
  width1 : Nat
  width2 : Nat
  width3 : Nat
  width4 : Nat

structure RowWidths where
  one : Nat
  two : Nat
  three : Nat
  four : Nat

def removeBits (word erased : Nat) : Nat := word ^^^ (word &&& erased)

def RowWidths.without (g : RowWidths) (mask : Nat) : RowWidths :=
  ⟨removeBits g.one mask, removeBits g.two mask, removeBits g.three mask, removeBits g.four mask⟩

def RowWidths.hold (g : RowWidths) (mask : Nat) : RowWidths :=
  ⟨removeBits g.one mask ||| (g.two &&& mask), removeBits g.two mask ||| (g.three &&& mask),
   removeBits g.three mask ||| (g.four &&& mask), removeBits g.four mask⟩

def RowWidths.union (g : RowWidths) : Nat := g.one ||| g.two ||| g.three ||| g.four

def IncidenceIndex.active (db : IncidenceIndex) (permitted : Nat) : RowWidths :=
  let missing := (List.range 90).foldl (fun bad i =>
    if permitted.testBit i then bad else bad ||| db.through[i]!) 0
  (RowWidths.mk db.width1 db.width2 db.width3 db.width4).without missing

def IncidenceIndex.right (db : IncidenceIndex) (row : Nat) : List Nat :=
  let key := db.keys[row]!
  let a := key % 90
  let d := key / 90 + 1
  [a,a+d,a+2*d,a+3*d].filter (fun p => decide (45 ≤ p))

def IncidenceIndex.conflicts (db : IncidenceIndex) (held row : Nat) : Nat :=
  (db.right row).foldl (fun bad p => if held.testBit p then bad else bad ||| db.through[p]!) 0

def firstBit (candidates : Nat) : Nat :=
  (candidates ^^^ (candidates &&& (candidates-1))).log2

def nextMatchingRow (g : RowWidths) (blocked : Nat) : Option Nat :=
  let a := removeBits g.one blocked
  if a != 0 then some (firstBit a) else
  let b := removeBits g.two blocked
  if b != 0 then some (firstBit b) else
  let c := removeBits g.three blocked
  if c != 0 then some (firstBit c) else
  let d := removeBits g.four blocked
  if d != 0 then some (firstBit d) else none

def completeMatching (db : IncidenceIndex) (g : RowWidths) (held : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, blocked =>
    match nextMatchingRow g blocked with
    | none => []
    | some row => db.keys[row]! :: completeMatching db g held n (blocked ||| db.conflicts held row)

def preferMatching (db : IncidenceIndex) (g : RowWidths) (held : Nat) :
    List Nat → Nat → Nat → List Nat
  | _, 0, _ => []
  | [], n+1, blocked => completeMatching db g held (n+1) blocked
  | row::rows, n+1, blocked =>
    if (removeBits g.union blocked).testBit row then
      db.keys[row]! :: preferMatching db g held rows n (blocked ||| db.conflicts held row)
    else preferMatching db g held rows (n+1) blocked

def scanChildren (db : IncidenceIndex) (next : RowWidths → Nat → Nat → OmissionHint → Option Tree)
    (need : Nat) : RowWidths → Nat → List Nat → List OmissionHint → Option (List Tree)
  | _, _, [], [] => some []
  | g, held, j::js, h::hs => do
    let child ← next (g.without db.through[j]!) held need h
    let more ← scanChildren db next need (g.hold db.through[j]!) (held ||| (1 <<< j)) js hs
    return child :: more
  | _, _, _, _ => none

def buildIndexedTree (db : IncidenceIndex) : Nat → RowWidths → Nat → Nat → OmissionHint → Option Tree
  | 0, _, _, _, _ => none
  | _+1, _, _, 0, _ => some .enough
  | _+1, _, _, _+1, .enough => some .enough
  | _+1, _, _, _+1, .complete row => some (.completed db.keys[row]!)
  | _+1, g, held, n+1, .matching preferred => some (.matching (preferMatching db g held preferred (n+1) 0))
  | fuel+1, g, held, n+1, .branch row branches => do
    if !g.union.testBit row then none else
      let residual := (db.right row).filter (fun j => !(held.testBit j))
      let children ← scanChildren db (buildIndexedTree db fuel) n g held residual branches
      return .branch db.keys[row]! children

def indexedTree (db : IncidenceIndex) (book : HintAlphabet) (e : Entry) : Option Tree := do
  let (hint, ending) ← readHints book e.depth e.encoded
  if ending != 1 then none else
    let sites := wordAvailable e.word
    let permitted := (e.word % 2^45) ||| physicalMask sites
    buildIndexedTree db e.depth (db.active permitted) 0 (sites.length-17) hint

def indexedAccepted (db : IncidenceIndex) (book : HintAlphabet) (e : Entry) : Bool :=
  match indexedTree db book e with
  | none => false
  | some certificate =>
    let sites := wordAvailable e.word
    verify (wordRow e.word) e.depth sites [] (sites.length-17) certificate

theorem indexedSound (db : IncidenceIndex) (book : HintAlphabet) (e : Entry)
    (ok : indexedAccepted db book e = true) : Statement e.word := by
  intro s free held
  cases h : indexedTree db book e with
  | none => simp [indexedAccepted,h] at ok
  | some certificate =>
    have good : verify (rightRow (leftSites e.word)) e.depth (available (leftSites e.word)) []
        ((available (leftSites e.word)).length-17) certificate = true := by
      simpa only [indexedAccepted,h,wordRow_eq,wordAvailable_eq] using ok
    exact certified_right free (leftSites e.word) held 17 e.depth certificate good

private def hintsAlphabet : HintAlphabet := ⟨⟨[0,3,1,1,1,1,0,1,5,1,1,1,2], #[0,1,67,66,68,69,2,7,5,6,8,9,10,12,11,13,14,15]⟩,
  ⟨[0,0,0,0,1,6,25,58,130,127,94,73,52,53,48,28], #[165,66,335,336,607,1911,2000,74,79,173,244,245,333,334,424,425,426,512,513,514,515,606,1733,1734,1820,1823,1909,1910,1998,1999,2086,2087,65,67,80,86,153,154,155,163,164,167,172,243,246,247,248,254,332,337,338,339,346,422,423,427,430,511,517,519,520,521,604,605,608,695,1213,1214,1288,1304,1378,1556,1727,1729,1817,1818,1822,1895,1907,1908,1912,1980,1990,1996,1997,2070,2085,2172,2260,2435,64,68,69,70,73,75,78,82,152,156,157,158,159,160,161,162,166,168,169,170,242,249,250,253,255,256,260,331,340,342,343,347,421,428,429,431,432,433,434,510,516,518,601,602,603,693,694,782,1022,1034,1123,1124,1212,1282,1287,1289,1297,1301,1302,1303,1376,1377,1385,1391,1456,1462,1463,1465,1546,1547,1551,1554,1563,1632,1634,1638,1642,1643,1644,1645,1717,1721,1722,1726,1728,1732,1810,1811,1816,1819,1821,1894,1896,1904,1906,1981,1982,1985,1987,1988,1991,1992,1994,2072,2074,2079,2080,2084,2160,2161,2162,2167,2168,2169,2170,2171,2173,2174,2250,2251,2257,2258,2259,2261,2340,2345,2347,2348,2433,2434,63,71,72,76,77,81,83,84,85,151,171,241,251,252,257,258,259,330,341,344,345,419,420,509,599,600,688,689,690,691,692,778,781,842,853,868,1033,1106,1110,1111,1119,1122,1194,1198,1199,1200,1207,1209,1283,1286,1295,1296,1298,1369,1370,1374,1375,1390,1455,1461,1464,1466,1467,1473,1474,1475,1545,1552,1553,1555,1564,1630,1631,1633,1635,1636,1637,1640,1641,1718,1719,1720,1724,1725,1731,1805,1808,1809,1812,1814,1815,1891,1892,1893,1897,1898,1899,1901,1902,1903,1905,1983,1986,1989,1993,1995,2071,2073,2075,2078,2081,2082,2083,2163,2166,2252,2255,2256,2341,2342,2344,2346,2430,2432,2520,2521,2522,62,150,240,310,329,418,507,508,576,597,598,687,754,755,779,780,840,843,844,854,869,933,940,942,943,956,1018,1021,1029,1031,1032,1103,1104,1105,1107,1108,1109,1118,1121,1192,1205,1206,1208,1210,1211,1278,1281,1284,1285,1299,1300,1365,1368,1371,1372,1373,1382,1383,1384,1386,1387,1388,1389,1454,1460,1476,1477,1542,1544,1550,1562,1565,1627,1647,1652,1715,1716,1723,1736,1738,1806,1807,1813,1825,1900,1984,2076,2077,2164,2165,2253,2254,2343,2431,61,239,309,328,575,577,596,663,664,665,666,674,686,752,753,760,761,762,763,764,777,841,852,867,924,926,927,931,932,1015,1017,1019,1020,1028,1030,1039,1041,1042,1102,1117,1120,1195,1196,1204,1277,1279,1280,1293,1364,1366,1380,1451,1453,1457,1458,1470,1471,1472,1541,1543,1549,1559,1561,1639,1649,1650,1651,1730,1737,1803,1804,1824,1913,149,221,237,238,308,395,396,416,417,506,672,673,751,776,836,838,839,848,851,865,866,925,928,930,937,941,944,1012,1027,1099,1114,1115,1116,1130,1190,1193,1197,1216,1217,1292,1294,1363,1459,1469,1478,1548,1557,1560,1628,1629,1648,1826,43,60,132,220,307,326,413,483,485,488,494,573,583,595,661,684,685,750,758,759,770,773,835,837,847,849,850,929,939,954,1013,1016,1025,1026,1040,1043,1101,1112,1113,1127,1128,1129,1188,1191,1290,1367,1379,1452,1540,1558,1646,1735,1739,148,219,236,327,397,399,414,415,484,486,487,501,502,503,505,574,580,591,592,593,594,671,678,682,683,748,749,769,774,857,858,860,864,935,936,951,955,1011,1014,1035,1038,1100,1126,1187,1203,1381,1468,1539,56,57,59,131,140,234,314,325,398,493,504,572,670,772,859,861,862,863,934,938,949,950,952,1037,1201,1215,1276,1291]⟩⟩
private def allAPKeys : List Nat := [43,131,483,219,307,835,396,747,2341,395,2253,2261,2522,132,220,309,2165,2173,2340,2434,748,2000,2252,484,572,660,1912,2077,2085,2087,2174,2346,2348,2521,308,661,1997,1999,2086,2164,2251,2258,2260,2431,2435,2520,397,485,573,1989,2161,2343,2347,2432,2433,221,487,574,1909,1911,1998,2073,2076,2163,2170,2172,2250,2345,310,398,399,486,1011,1821,1823,1901,1910,1985,2082,2084,2255,2259,2344,2430,1813,1988,2075,2162,2167,2171,2256,2257,923,1539,1725,1733,1822,1900,1987,1994,1996,2074,2079,2169,2342,1099,1637,1645,1734,1812,1897,1899,1906,1908,1986,1991,2083,2168,2254,924,1187,1633,1724,1803,1809,1811,1818,1891,1898,1980,1981,1995,2080,2081,2160,2166,1451,1627,1715,1721,1730,1820,1903,1992,1993,2071,2072,2078,836,837,1188,1363,1452,1545,1549,1732,1807,1892,1893,1894,1904,1905,1907,1983,2070,1012,1285,1461,1636,1642,1644,1723,1810,1815,1817,1819,1895,1982,1990,663,749,750,753,1017,1100,1101,1365,1372,1373,1457,1459,1546,1548,1556,1635,1716,1719,1722,1731,1804,1805,1806,1816,1984,577,925,1197,1364,1460,1540,1547,1554,1628,1634,1643,1720,1727,1729,1896,1902,575,662,665,927,1013,1014,1191,1276,1278,1281,1284,1369,1371,1458,1629,1631,1639,1717,1718,1728,1808,576,751,838,929,1105,1109,1193,1277,1453,1466,1541,1551,1555,1632,1641,1814,666,839,841,843,926,930,1189,1196,1283,1370,1378,1455,1463,1542,1543,1630,1640,1726,488,840,933,1021,1103,1104,1190,1279,1366,1367,1454,1467,1544,1552,1553,1638,664,1015,1020,1102,1107,1108,1194,1195,1282,1464,1465,1550,752,755,842,844,931,932,1018,1019,1106,1368,1375,1376,1377,1456,754,1016,1111,1192,1280,1287,1289,928,1199,1462,1198,1288,1374,1200,1286,1110,1022,86,1652,1913,85,1478,1824,1739,1826,1563,1564,1565,1825,1477,173,1389,1476,1735,1738,1388,1651,1736,84,223,1300,1557,1650,1737,1474,1475,1646,172,1391,1304,1387,1647,1648,1649,1299,1562,260,1211,1469,1561,83,1302,1303,1385,1386,1390,1468,1558,1560,1559,1296,1298,1472,171,1122,1210,1290,1381,1470,1473,845,1213,1214,1301,1471,259,1297,1379,1383,82,402,579,667,1124,1207,1209,1212,1380,1382,1384,170,1121,1208,1293,757,1023,1033,1294,347,668,1029,1120,1201,1205,1295,314,491,492,1112,1118,1291,1292,81,258,403,1032,1123,580,944,1119,346,493,1114,1117,1203,1204,1206,169,934,935,941,1031,1113,1116,943,1030,1034,80,434,762,940,942,1026,1115,257,853,854,936,938,1025,846,847,937,1028,168,850,851,1027,345,759,849,79,671,758,848,852,584,673,674,763,764,256,670,760,939,433,583,344,761,167,494,672,78,521,255,520,432,166,343,608,77,254,431,519,165,342,430,607,1216,518,76,253,695,1041,1215,164,955,1130,1217,47,48,341,429,1043,606,694,782,1129,1042,252,340,693,869,1125,1127,75,781,954,1035,1128,52,517,605,780,952,953,1126,163,865,868,956,251,692,1040,74,428,951,1036,1038,516,603,864,867,339,604,1039,162,863,1037,250,765,779,949,866,73,427,690,691,774,775,338,515,777,861,945,514,778,860,862,140,426,513,602,685,766,771,950,161,249,425,773,859,72,160,337,689,772,776,857,600,601,684,688,856,858,336,248,424,512,687,143,768,71,595,682,142,159,681,683,767,769,423,501,599,686,770,230,247,70,158,232,589,593,679,335,510,594,596,597,598,511,591,680,69,246,507,678,55,234,415,504,334,590,592,333,420,422,502,505,508,68,144,413,509,157,245,411,503,145,325,332,412,414,421,156,500,233,323,419,506,67,243,244,324,418,235,330,417,155,237,240,331,56,57,154,329,66,328,153,242,326,327,416,146,147,241,58,60,65,148,63,150,152,236,239,59,62,149,151,61,64,238]
private def rowIndex : IncidenceIndex :=
  ⟨#[0x100000004200000000000800040000200000040000,0x2000480000000000000000004090200000100,0x200002004000000000100008000000020000000401000,0x8400000000800000000000000a048000000000400,0x880000000008000000000400020000400000000008000080000,0x100000100000000040000000000004120080000100000010000,0x4000208000000000000008000040000040000004000000080000000,0x200000000000000000001000020000004004090000000010000008000000,0x1400000100000000000000008000100200000002000000000020100000000,0x400000000100000000000000000100080c0200200000002000000000000,0x100000000000000820000000410000000001000000002000000010000040000000000,0x800080000000000000000000000092020080000020008000000000000000800,0x40004000000008000020000000000100800000002000000040020000000000000000,0x80000200000000000000000008000081400002100000001000000000000000020000,0xa00000010000000000208000000000010000000004000008000080000000000040000000,0x10000000000000000004040020020200000800000000400000000000000010000000,0x10000000080400000000000800000400800001000000000000010010000000000000004000000000,0x100000000100000001040000200040040000000001000400000000000000001020000000,0x1000004000000000000821000000001000000000040000040020000000000001000000000000000,0x40000800000108002000000400080000400000000000200000000000400002000000000,0x200004000020204000000000000010000010000000000300000000000000010000000000000200000,0x9000012400000040020000800000000000000000000003000800000000000000,0x4100000841000000000000000000000000080002200800000000000001000000000000000004000000,0x1000000000002008022000080000100400000100000000000000280000000900004000000000000000000,0x8020000001200010000000000004200080000000004102000000408801000000000000000000000000000,0x4200000002002410000000002020000000002080000200404002044000000800000000000000000000000020,0x804002008004480000000000120040000000000010a000000088014020000000000000000040004000000000000,0x101400000000408000080400000000000200080104a00008100000020000000000000208000002000010000040080,0x1800200008000019000200100000008000008440004020000000000001000010000000020000820008000000000500100,0x100004008400000010002800400000000100040851000000000010001000000180000000044100004000000000288000000400,0x40000a02000000800000140000000020001040400200080000808000002000000000000110400004000000004028000202010000,0x20200000020400010000020000000080080000204080084004000800000000040010000000088001008000002500000040000808001000,0x48000080000020001000000000a00000128000880010000100000020000020000000000048000022000202050000080002000001080000,0x8080000005000201000000000000040000010000000102000900000001000200000014c08000200000000202040080009000001100080000004,0x920000010100000000000002000080000021040008060000000000000008000004a20000200000001004080080101000000210020000800000,0x104001000000c00000002000100004000100000200010040000000010000028550040000000001000000c02000800000400200010000800100000220,0x2420102000000000000000082000000020000001000000000084040200020022000020014000200100110000000004000200408000000400000000c0,0x10c0000004000000200a080000000080000400000000000814010000200080010001011400000000020420000000100008000000020100400000100810,0xc01080000000010040800000010000000010004000040004200000802000028900080000000081040800000000800010000000080200000000402020000,0x2000c000000000400008001100000000080000100000500080040000020004100000400200000010a00004000000004000001000000040000000085100800c,0x180004000840001000100000000100400000200000020000200081001021008014000020000000000080400000100000020000000000100001005000804200,0x2000208000006000002000400010000004020000000080002409102000000480000000000004040000802000000200000000000000000001680800020000052,0x100010000014000004040000208000800400000000000084040a2028000000000040000010480000004000000800000000000000000012800000402400002008,0x814000010020010a0000800000400008000010000011202810000000400010240200004000000000000400000000000000000180000020090000000020c003,0x802a000020080002001000004008000000040000000240880050000402808020000000000001002000000000000000000001800000004500080000004002001,0x20008000000084000080000000000000000008000082040021022008000084040090000000000000000000000000000000000000000000000800700890002003000010000000000000002bf,0x40000800000000400800000000200000000000200009000020042041000001008100140200000000000000000000000000000800128088010000202150000200800000000000000000000403906041,0x4000020000000002000000008001800000000004005400000a1042000000800c04000201000020000000000000000000800b00240100002100061000004020000400000000000000000081c00800008002,0x20000000040800000000000008000100003000000000808408060001002050010800200020004000080000000000000402a0140200008401220000200002200108000000000000000000000b00200000000002008,0x1400800000040000002040000000010300000000100290080010010000410000200020010000900010000000000010148090040004080490000010000900081002000000000000000000400100000000004010,0x4000008020003000000000205000000004000000034000001aa00005000000240000800100001000001000020000001351008008811800004003000004800800000000000004004000000000000000000080000400000200,0x200000100002100000001001000000200000000204000000006008000c000000100800080000081000020000408000000000000000000800b000a04000100020c000000200080012004000000020002004000000008044,0x4001100000200060000800060000000000220020000000000019000000042004001000800880000200004100080000020a20a00000004420000020000200020800010000000000100040020008000140000400000800000,0x180420000000820202000020000000100000420001000000000020000011004000202100013000010000080002100000000490480000002100000010000040004400008000000000020008004004000208000810001000000,0x4008010028008000040010000040080804000024000000000000000000020020001404040400000100000800010400000000140120000001000000004000010001080001000000000004002002002000c04001008002440080,0x10001802014000200012000000c0010000000202000002000000000000000000001200000a000002080004000201004000000000000006000000040000000004000100000c00400000000000400401008000302000808110520,0x1006808004c02100060104284400410000420040000080000000000000080804002000808008010000200100004000000000003ac000004004000c00010000000038000000001400000018008000400100100800000000000000000000,0x90194010480008d021002007002000000800008000008000000000000800240400001000000004004804000040020000000002482000000000020001002100001000000002820000020400000880040010101000008080000000000,0x1001241181c0000350043402008400a000000800000040400040000000001010280004000000020800000000800008000000000005000400100900020000000c800000003400000000210000801000200200040400000020200000000000,0x1702805800289c4010000003410200044000000120000080020000800000200408090000800000220000000000000004000000000080800a002000000248000000142000000010040020001002001000080080000080040000200000000,0x456481320000010438004800020004001010022000800100800000200000008004082400020004000001000200000000000000000000000000001008020400000280080000024002000040100040010008000040010000020080081000,0x17407b00410110a02000088200200008802001040040000012000080000000210018004000091020000002100000000000000000001020000050400000882000000800400040000080040080000800100000020200000010100000000000,0x4fd44500444c6000800000000010810020220000000260000018000000008021001000810100040040040000000800000000000000040030000028000000110000000008002000004000800210000020010000080020000040100000000,0x7824824309001020209010403000000000500080902000200100044000000000000010002040000481000000400008000400000000000000000010000500000001400000000048000000100000000000800a00002000400001010020800,0x1c8f10820322080050c20200080004000008041000240004000240000000008800000210402000100120800008010000080000000001002c00000c0000000220000000020000000000000000020000001001000010001000004040000000,0xbb28160480100540410143000401001010000400000002084001002000000002600000024004000800008222004000100004000000200d00000300000000880000000100000000000000000040000000000000004000800002020000000,0x80e821a305032200120a0400400416000008080400100000000202000001000004020000000240010090000002a0002000400080000010002a0002050000000042000000008000000000000000008000000000000000000000004200000,0x1a00902c0c2805082a0008084090000660000a010008008040000000100000104000400000800000008410081000110401000201000010000d00004180000000208000000080000000000000000080000000000000000000000000000000,0x2880ca028c60128040008111020a88000000221000104000000000401002008800000081000000000000000190201002808020200000000000800007000040480000000100200000002000000000000000000000000000000000000000,0x128681a08088001c02002290400049300040010000108200800010000000080040400000800004000000000004884020050100000000000000000004000034000004210000000004200000200000000000000000000000000000000,0x101200282200d4104105c0000110910014000402420002080000080100010004800000000000000024000000000000212080808080000000000000000000000000800000c80000409000000402000000000000000000000000000000,0x2440800105c8280420080088200224481402220010000508400008040020008180000000008000000014000000000001500082000000000000000000001000000250000100300000000080000000000000000000000000000000000,0x61020000862d4418800800018a020290881800880044000040200201000002008000000000000008000440000000004060400000000000000000000000004000025000000980000000010000000000000000000000000000000,0x40a0000821000830c508900008480010855030104080200b000800400010010800020000200000000000080020000000014002000000000000000000000000000800000019000402000000004000000000000000000000000000,0x602100000200900408f251800000080840d0210080810704001000001024202000000000000000000000040000000000804004000000020000000000000000000000000000004000124000400000020000000000000000000,0x60180800018400869c1008080000834010504840b108000002000101008000008000000020000000000000000000800100400000000100000000000000000000000000000400004a000400000002000000000000000,0x1000404000004083004010028c22c480080005020051848500040000000060148020000000000000000000000000000000002001000408000000100000000000000000000000000000000026001000000004000000000000,0x4080001201020020200400045101a091001001020826a4400000000800400205042000010000000000000000000000000000200020001040000000100000000000000000000000000000000e008000000000000000000,0x240010001900090020000a112c1010c00108024a140000200000020450000104000000000000000000000000000000040000000800080000808000000002000000000000000000000000004c002000000000000,0xc0000000400a404000004000010c2300c01822024040120000200400000118008040400800000000000000000000000000000002000000002000400000402000000400000000000000000000000018008000000,0xc00080003001020000001000000e0104c6420000102008180008000800e8000000000a000000000000000000000000000000000000000400002000040010008100000080000000000000000000000410000,0x10040001810800100000080400021388a40001000001004001800200102008c8000000400000000000000000000000000000000000000040000004020000808040000040000000000000000000040400,0x280000241120004000000800010017010401020001000008800003004e0101000010000000000000000000000000000000000000000000000080000801001000410800010000000000000000000100,0x1402200400300100000000400004044400020008100400080000004400074126008000800000000000000000000000000000000000000000000040000202000200108800100000000000000000000,0x820007a00000400800040080000002000200008180000220401002220910080000000000000000000000000000000000000000000000000000000800021080040842000008000000000000,0x8040060002a40000000080800040000000000400000020000444040030282284802000000000000000000000000000000000000000000000000000000100011080400010400080000000000,0x50000604808000004080010000000080000000000002000180000234140d0002400000000000000000000000000000000000000000000000000000000000020094080020021000000000,0x800011410200c01020000002000000000010000000000004004000188384a400000000000000000000000000000000000000000000000000000000000000200021840200090000000,0x40020340203001004000000000000080000000000400004800100286824000000000000000000000000000000000000000000000000000000000000000000000100462040a0000,0x80002090c2001040000000000200000000020000000000002060000935c00000000000000000000000000000000000000000000000000000000000000000000000100160201800], #[43,131,483,219,307,835,396,747,2341,395,2253,2261,2522,132,220,309,2165,2173,2340,2434,748,2000,2252,484,572,660,1912,2077,2085,2087,2174,2346,2348,2521,308,661,1997,1999,2086,2164,2251,2258,2260,2431,2435,2520,397,485,573,1989,2161,2343,2347,2432,2433,221,487,574,1909,1911,1998,2073,2076,2163,2170,2172,2250,2345,310,398,399,486,1011,1821,1823,1901,1910,1985,2082,2084,2255,2259,2344,2430,1813,1988,2075,2162,2167,2171,2256,2257,923,1539,1725,1733,1822,1900,1987,1994,1996,2074,2079,2169,2342,1099,1637,1645,1734,1812,1897,1899,1906,1908,1986,1991,2083,2168,2254,924,1187,1633,1724,1803,1809,1811,1818,1891,1898,1980,1981,1995,2080,2081,2160,2166,1451,1627,1715,1721,1730,1820,1903,1992,1993,2071,2072,2078,836,837,1188,1363,1452,1545,1549,1732,1807,1892,1893,1894,1904,1905,1907,1983,2070,1012,1285,1461,1636,1642,1644,1723,1810,1815,1817,1819,1895,1982,1990,663,749,750,753,1017,1100,1101,1365,1372,1373,1457,1459,1546,1548,1556,1635,1716,1719,1722,1731,1804,1805,1806,1816,1984,577,925,1197,1364,1460,1540,1547,1554,1628,1634,1643,1720,1727,1729,1896,1902,575,662,665,927,1013,1014,1191,1276,1278,1281,1284,1369,1371,1458,1629,1631,1639,1717,1718,1728,1808,576,751,838,929,1105,1109,1193,1277,1453,1466,1541,1551,1555,1632,1641,1814,666,839,841,843,926,930,1189,1196,1283,1370,1378,1455,1463,1542,1543,1630,1640,1726,488,840,933,1021,1103,1104,1190,1279,1366,1367,1454,1467,1544,1552,1553,1638,664,1015,1020,1102,1107,1108,1194,1195,1282,1464,1465,1550,752,755,842,844,931,932,1018,1019,1106,1368,1375,1376,1377,1456,754,1016,1111,1192,1280,1287,1289,928,1199,1462,1198,1288,1374,1200,1286,1110,1022,86,1652,1913,85,1478,1824,1739,1826,1563,1564,1565,1825,1477,173,1389,1476,1735,1738,1388,1651,1736,84,223,1300,1557,1650,1737,1474,1475,1646,172,1391,1304,1387,1647,1648,1649,1299,1562,260,1211,1469,1561,83,1302,1303,1385,1386,1390,1468,1558,1560,1559,1296,1298,1472,171,1122,1210,1290,1381,1470,1473,845,1213,1214,1301,1471,259,1297,1379,1383,82,402,579,667,1124,1207,1209,1212,1380,1382,1384,170,1121,1208,1293,757,1023,1033,1294,347,668,1029,1120,1201,1205,1295,314,491,492,1112,1118,1291,1292,81,258,403,1032,1123,580,944,1119,346,493,1114,1117,1203,1204,1206,169,934,935,941,1031,1113,1116,943,1030,1034,80,434,762,940,942,1026,1115,257,853,854,936,938,1025,846,847,937,1028,168,850,851,1027,345,759,849,79,671,758,848,852,584,673,674,763,764,256,670,760,939,433,583,344,761,167,494,672,78,521,255,520,432,166,343,608,77,254,431,519,165,342,430,607,1216,518,76,253,695,1041,1215,164,955,1130,1217,47,48,341,429,1043,606,694,782,1129,1042,252,340,693,869,1125,1127,75,781,954,1035,1128,52,517,605,780,952,953,1126,163,865,868,956,251,692,1040,74,428,951,1036,1038,516,603,864,867,339,604,1039,162,863,1037,250,765,779,949,866,73,427,690,691,774,775,338,515,777,861,945,514,778,860,862,140,426,513,602,685,766,771,950,161,249,425,773,859,72,160,337,689,772,776,857,600,601,684,688,856,858,336,248,424,512,687,143,768,71,595,682,142,159,681,683,767,769,423,501,599,686,770,230,247,70,158,232,589,593,679,335,510,594,596,597,598,511,591,680,69,246,507,678,55,234,415,504,334,590,592,333,420,422,502,505,508,68,144,413,509,157,245,411,503,145,325,332,412,414,421,156,500,233,323,419,506,67,243,244,324,418,235,330,417,155,237,240,331,56,57,154,329,66,328,153,242,326,327,416,146,147,241,58,60,65,148,63,150,152,236,239,59,62,149,151,61,64,238], 0x0, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x1abbfeddff7cffbf7e7ffdfdffbbffbffddfeff7f7fd800000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe5440122008300408180020200440040022010080802400000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

private def indexedAlphabet : HintAlphabet :=
  ⟨hintsAlphabet.tags, ⟨hintsAlphabet.keys.counts, #[521,723,661,632,524,59,21,571,488,347,709,692,681,678,634,616,607,635,608,602,598,541,95,108,141,74,58,76,60,37,38,29,735,707,464,334,725,721,715,564,532,506,364,708,671,654,633,518,697,621,597,580,447,683,648,592,523,667,558,520,512,510,581,559,516,529,398,399,328,366,267,193,216,217,174,126,96,176,162,113,26,129,178,100,36,164,28,65,42,44,747,687,670,655,591,552,509,406,739,701,691,656,643,620,614,583,514,481,454,417,726,615,586,528,511,498,373,718,547,522,515,425,700,572,539,519,513,502,465,662,576,526,627,609,577,548,542,543,333,463,443,410,413,299,322,323,403,400,378,379,314,315,380,365,316,326,269,301,191,210,252,211,342,254,213,290,169,214,170,107,237,139,197,274,239,155,172,125,202,175,73,159,218,160,112,130,177,77,98,85,115,143,99,146,101,102,132,79,134,50,87,88,117,103,64,89,17,30,66,40,91,41,81,11,18,67,52,32,54,19,737,639,619,527,517,439,377,355,337,745,390,732,568,546,471,440,402,713,538,504,485,705,682,690,650,626,629,622,593,594,569,603,553,305,472,566,423,311,332,319,446,391,297,327,325,330,411,412,265,331,431,387,388,231,266,329,313,382,268,167,300,250,286,396,361,362,153,288,289,253,343,272,235,121,194,168,106,273,255,238,196,215,122,94,198,200,240,124,109,256,173,127,157,158,110,128,111,75,219,142,161,163,114,49,144,131,145,61,86,147,133,78,116,63,135,22,80,90,8,104,82,31,83,53,45,33,12,743,738,717,68,722,711,672,686,241,665,666,636,317,304,588,560,276,260,306,473,549,277,467,468,461,567,309,278,427,458,442,279,280,245,295,296,246,436,418,320,430,453,419,392,374,228,229,230,166,371,357,186,312,232,187,188,415,405,416,381,367,352,348,285,208,349,346,270,287,302,372,344,137,368,335,138,195,171,354,351,201,156,84,345,97,203,62,27,39,16,10,118,51,43,746,741,15,724,220,204,664,179,291,222,257,495,651,303,182,500,505,466,496,497,599,259,492,579,119,261,223,307,308,292,183,310,293,480,462,582,530,545,294,450,428,298,264,452,248,282,321,420,207,283,414,136,249,189,233,395,401,389,251,271,154,386,376,236,370,359,353,140,360,123,199,339,336,744,55,716,748,34,9,6,729,714,706,508,494,242,624,148,243,258,491,483,565,590,205,324,262,479,457,445,165,484,105,449,470,460,534,281,247,206,525,535,438,424,151,190,375,338,192,358,385,212,234,369,341,0,734,13,14,4,727,689,2,47,275,507,48,503,640,35,628,610,181,490,486,652,617,5,149,478,487,482,244,501,554,224,318,476,469,570,540,185,435,459,551,556,544,150,226,393,284,404,152,209,384,363,350,340,736,3,740,728,46,70,699,676,23,71,56,649,684,694,685,57,444,668,680,659,663,489,673,641,645,20,180,647,595,625,631,604,578,456,474,573,533,72,225,555,575,184,563,120,451,394,383,93,719,720,742,1,606,675,432,696,69,448,677,24,499,623,618,600,605,584,455,475,589,613,561,585,429,531,227,437]⟩⟩

private def checkedHints (e : Entry) (ok : indexedAccepted rowIndex indexedAlphabet e = true) : ProvedWord :=
  ⟨e.word, indexedSound rowIndex indexedAlphabet e ok⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1453 : ProvedWord := checkedHints ⟨31719856023685, 8, 0x49ac2583db8b7e8b4ca8b2ddf90691c70003df91e66af2ef35e9d⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1452 : ProvedWord := checkedHints ⟨31719856021915, 8, 0x400d8c8929a3cf4d8898491838001e891e4a6db5e1b07d⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1127 : ProvedWord := checkedHints ⟨30284808483937, 9, 0x81d653e105967486e9504836cdb7445e4f2f8448056a23e69efc90d59de9d31d⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core963 : ProvedWord := checkedHints ⟨29501471862091, 7, 0x2005db2d66d0d469449183a8a0599638001ea2a27e74facd5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1441 : ProvedWord := checkedHints ⟨31715561055531, 8, 0x9cf839f414f2f9493a44a8d8923070003d123c94db6bd3bfbd⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1408 : ProvedWord := checkedHints ⟨31650062868945, 9, 0x1000b6963a2479e9ba16352740d238e8912460e0007a25f91e6dac2ef0d⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1126 : ProvedWord := checkedHints ⟨30284808472121, 7, 0x9b223a22cd4852ce8059e8afb1d1ac34576a358448056a23e69e0379a90d⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1451 : ProvedWord := checkedHints ⟨31719856021702, 8, 0x2a9aee5dccbee72c6ffd75539e377fe0085f94ca8b2dd0502107e638001e828f3357a757aed5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1455 : ProvedWord := checkedHints ⟨31719856049863, 6, 0x44b027400078f2dccd571d⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1852 : ProvedWord := checkedHints ⟨32588899156919, 6, 0x83343cb0b99c0001e3cf95f8c0d⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core968 : ProvedWord := checkedHints ⟨29501488639213, 7, 0x44cd63e4e93a0003cbabf33d57a9f5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1454 : ProvedWord := checkedHints ⟨31719856025035, 7, 0x100a49d22546c491838001e891e6daf0d85d⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core970 : ProvedWord := checkedHints ⟨29501488639437, 7, 0x205ca1f7b5b0dac9a3df0000ff9d7e59ab2e9f5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core964 : ProvedWord := checkedHints ⟨29501471862094, 7, 0x414682c1094e2c1298e43816658e0007a8a82fceb2e9f5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core530 : ProvedWord := checkedHints ⟨25179493254971, 7, 0x40269a9a90458d8f63512052c1c49183d8dc90cf8001f63513cd5daef5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core967 : ProvedWord := checkedHints ⟨29501488639207, 8, 0x201d98ba9f51e57ab2fb31b005767aa6ec7981764e8000f2eb3d7c69f526bf1⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core969 : ProvedWord := checkedHints ⟨29501488639431, 8, 0x12266ddf0594b51e4facd5516cbf1d58aabe9f2f9768001f2d4fafc49ab2eb35⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
private def suffix14Members : List WordMember := [
  ⟨25179493254971, suffix14Core530⟩,
  ⟨29501488639207, suffix14Core967⟩,
  ⟨29501488639213, suffix14Core968⟩,
  ⟨29501488639339, suffix14Core963⟩,
  ⟨29501488639431, suffix14Core969⟩,
  ⟨29501488639435, suffix14Core963⟩,
  ⟨29501488639437, suffix14Core970⟩,
  ⟨29501488639438, suffix14Core964⟩,
  ⟨30284808480569, suffix14Core1126⟩,
  ⟨30284808484073, suffix14Core1127⟩,
  ⟨30284808484409, suffix14Core1126⟩,
  ⟨30284808484465, suffix14Core1127⟩,
  ⟨30284808484577, suffix14Core1127⟩,
  ⟨31719856024027, suffix14Core1452⟩,
  ⟨31719856024807, suffix14Core1453⟩,
  ⟨31719856024813, suffix14Core1453⟩,
  ⟨31719856024891, suffix14Core1441⟩,
  ⟨31719856024939, suffix14Core1441⟩,
  ⟨31719856025031, suffix14Core1453⟩,
  ⟨31719856025035, suffix14Core1454⟩,
  ⟨31719856025037, suffix14Core1453⟩,
  ⟨31719856025038, suffix14Core1451⟩,
  ⟨31719856049863, suffix14Core1455⟩,
  ⟨31719856056007, suffix14Core1451⟩,
  ⟨31719856057543, suffix14Core1453⟩,
  ⟨31719856057797, suffix14Core1453⟩,
  ⟨31719856087515, suffix14Core1452⟩,
  ⟨31719856089499, suffix14Core1452⟩,
  ⟨31719856089561, suffix14Core1408⟩,
  ⟨31719856122321, suffix14Core1408⟩,
  ⟨32588899156919, suffix14Core1852⟩
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def suffix14Dictionary : Dictionary := inheritedBucket suffix14Members (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem suffix14Catalogue : _root_.OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalRank14.words.all suffix14Dictionary.has = true := by decide +kernel
end OMA.Erdos142.Omission

namespace OMA.Erdos142P23Suffix.FourTermInterval
/-- The oriented rank-14 case of the exact 23+17 physical interval bound. -/
theorem opposite23_at_fourteen {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 23) (suffix : count s 22 23 = 14) : count s 45 45 ≤ 17 := by
  obtain ⟨w, member, held⟩ := Erdos142Interval90.PhysicalRank14.all_words free left suffix
  have known := List.all_eq_true.mp _root_.OMA.Erdos142.Omission.suffix14Catalogue w member
  exact _root_.OMA.Erdos142.Omission.suffix14Dictionary.sound w known s free
    (fun j hj => (held j (List.mem_filter.mp hj).2).2)
end OMA.Erdos142P23Suffix.FourTermInterval
#print axioms OMA.Erdos142.Omission.hintedSound
#print axioms OMA.Erdos142.Omission.suffix14Catalogue
#print axioms OMA.Erdos142P23Suffix.FourTermInterval.opposite23_at_fourteen

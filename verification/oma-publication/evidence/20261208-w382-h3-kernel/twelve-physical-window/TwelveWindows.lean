import Lean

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



namespace Erdos142Interval90.TwelveWindow
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.ImplicitTwelve

/-- Four bits for the maximum size of a four-progression-free subset of each twelve-site mask. -/
def capacityBits : Nat := 0x8888878788778776888787768776766588888777877776768887877687767665878787878776767677767676766576658787877687767665777676657665655488778776887787768877877687767665777777667766766577767665766565548776877687767665777676657665655476767665766565546665655465545443888887778877877688877776877676658888777787777676887777668776766587878776877676657776766576656554878776767676656577767665766565548877877688778776887777668776766577777766776676657766665576656554877687768776766577767665766565547676766576656554666565546554544388878787877676768887877687767665888787768776766588878776877676658787878776767676777676767665766587877676767665657776766576656554877687767766766587768776766576657776766576656554777676657665655487768776766576657665766565546554767676657665655466656554655454438787767687767665878776768776766577777676766665657776766576656554767676767676656576766565766565547676656565655454666565546554544377767665776676657776766576656554766676656655655466656554655454437665766576656554666565546554544365656554655454435554544354434332878787768776877677767766766576658787877687767665777676657665655487878776877676657776766576656554878787768776766577767665766565548776877687768776776677667665766577767766766576657766665576656554877687767665766576657665655465547676766576656554666565546554544377777766776676657776666576656554777777667766766577666655766565547676766576656554666565546554544376767665766565546665655465545443776676657766766577666655766565546666665566556554665555446554544376657665766565546665655465545443656565546554544355545443544343328776877676657665777676657665655487768776766576657776766576656554767676767665766566656565655465547676766576656554666565546554544376657665766576657665766565546554766576656554655466656554655454437665766565546554655465545443544365656554655454435554544354434332767676657665655476766565766565547666766566556554666565546554544376656565766565546565545465545443656565546554544355545443544343326665655466556554666565546554544365556554554454435554544354434332655465546554544355545443544343325454544354434332444343324332322188778776877676658877776687767665777776667666656577767665766565548776877687767665777676657665655476767665766565546665655465545443887787768776766588777766877676657776766576656554776666557665655487768776877676657776766576656554767676657665655466656554655454438777766687767665877676658776766577776666766665657766665576656554767676657676656576656554766565547676656565655454666565546554544377667665776676657766665576656554666666556655655466555544655454437665766576656554666565546554544365656554655454435554544354434332777676767676656577767665766565547776766576656554777676657665655476767676767665657676656576656554767665656565545466656554655454437776766576656554777676657665655466656554655454436665655465545443766576657665655466656554655454436565655465545443555454435443433276766565766565547676656576656554666665656555545466656554655454436565656565655454656554546554544365655454545443435554544354434332666565546655655466656554655454436555655455445443555454435443433265546554655454435554544354434332545454435443433244434332433232218776766587767665776666557665655476767665766565546665655465545443877676658776766576656554766565547676766576656554666565546554544377667665766576657766665576656554666566556554655466555544655454437665766576656554666565546554544365656554655454435554544354434332766666557665655476656554766565546666665566556554665555446554544376656554766565546554544365545443656565546554544355545443544343326655655466556554665555446554544355555544554454435544443354434332655465546554544355545443544343325454544354434332444343324332322176657665766565546665655465545443766576656554655466656554655454437665656576656554656554546554544365656554655454435554544354434332666565546554655466656554655454436554655454435443555454435443433265546554655454435554544354434332545454435443433244434332433232216565655465545443656554546554544365556554554454435554544354434332655454546554544354544343544343325454544354434332444343324332322155545443554454435554544354434332544454434433433244434332433232215443544354434332444343324332322143434332433232213332322132212110

def capacity (word : Nat) : Nat := (capacityBits >>> (4*word)) % 16

def legal (word : Nat) : Bool :=
  (List.range 12).all fun a => (List.range 4).all fun d =>
    !(decide (0 < d ∧ a+3*d < 12) &&
      (word.testBit a && word.testBit (a+d) && word.testBit (a+2*d) && word.testBit (a+3*d)))

def checkRow (word : Nat) : Bool :=
  (!legal word || decide (count word.testBit 0 12 ≤ capacity word)) &&
    (List.range 12).all fun j => decide (capacity word ≤ capacity (word ||| 2^j))

private def checkPage (p : Nat) : Bool := (List.range 64).all fun j => checkRow (64*p+j)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page0 : checkPage 0 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page1 : checkPage 1 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page2 : checkPage 2 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page3 : checkPage 3 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page4 : checkPage 4 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page5 : checkPage 5 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page6 : checkPage 6 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page7 : checkPage 7 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page8 : checkPage 8 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page9 : checkPage 9 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page10 : checkPage 10 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page11 : checkPage 11 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page12 : checkPage 12 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page13 : checkPage 13 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page14 : checkPage 14 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page15 : checkPage 15 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page16 : checkPage 16 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page17 : checkPage 17 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page18 : checkPage 18 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page19 : checkPage 19 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page20 : checkPage 20 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page21 : checkPage 21 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page22 : checkPage 22 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page23 : checkPage 23 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page24 : checkPage 24 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page25 : checkPage 25 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page26 : checkPage 26 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page27 : checkPage 27 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page28 : checkPage 28 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page29 : checkPage 29 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page30 : checkPage 30 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page31 : checkPage 31 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page32 : checkPage 32 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page33 : checkPage 33 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page34 : checkPage 34 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page35 : checkPage 35 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page36 : checkPage 36 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page37 : checkPage 37 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page38 : checkPage 38 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page39 : checkPage 39 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page40 : checkPage 40 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page41 : checkPage 41 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page42 : checkPage 42 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page43 : checkPage 43 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page44 : checkPage 44 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page45 : checkPage 45 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page46 : checkPage 46 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page47 : checkPage 47 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page48 : checkPage 48 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page49 : checkPage 49 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page50 : checkPage 50 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page51 : checkPage 51 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page52 : checkPage 52 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page53 : checkPage 53 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page54 : checkPage 54 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page55 : checkPage 55 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page56 : checkPage 56 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page57 : checkPage 57 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page58 : checkPage 58 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page59 : checkPage 59 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page60 : checkPage 60 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page61 : checkPage 61 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page62 : checkPage 62 = true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem page63 : checkPage 63 = true := by decide +kernel

set_option maxRecDepth 131072 in
private theorem checkedPage (p : Nat) (bound : p < 64) : checkPage p = true := by
  have member := List.mem_range.mpr bound
  change p ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact page0
  · exact page1
  · exact page2
  · exact page3
  · exact page4
  · exact page5
  · exact page6
  · exact page7
  · exact page8
  · exact page9
  · exact page10
  · exact page11
  · exact page12
  · exact page13
  · exact page14
  · exact page15
  · exact page16
  · exact page17
  · exact page18
  · exact page19
  · exact page20
  · exact page21
  · exact page22
  · exact page23
  · exact page24
  · exact page25
  · exact page26
  · exact page27
  · exact page28
  · exact page29
  · exact page30
  · exact page31
  · exact page32
  · exact page33
  · exact page34
  · exact page35
  · exact page36
  · exact page37
  · exact page38
  · exact page39
  · exact page40
  · exact page41
  · exact page42
  · exact page43
  · exact page44
  · exact page45
  · exact page46
  · exact page47
  · exact page48
  · exact page49
  · exact page50
  · exact page51
  · exact page52
  · exact page53
  · exact page54
  · exact page55
  · exact page56
  · exact page57
  · exact page58
  · exact page59
  · exact page60
  · exact page61
  · exact page62
  · exact page63

private theorem checked (word : Nat) (h : word < 4096) : checkRow word = true := by
  have part := checkedPage (word/64) (by omega)
  have row := List.all_eq_true.mp (show (List.range 64).all (fun j => checkRow (64*(word/64)+j)) = true from part)
    (word%64) (List.mem_range.mpr (Nat.mod_lt word (by decide : 0<64)))
  simpa only [show 64*(word/64)+word%64=word by omega] using row

private theorem full_upper (word : Nat) (h : word < 4096) (ok : legal word = true) :
    count word.testBit 0 12 ≤ capacity word := by
  have hr := checked word h
  unfold checkRow at hr
  simp only [Bool.and_eq_true] at hr
  simpa [ok] using hr.1

private theorem add_site (word j : Nat) (h : word < 4096) (i : j < 12) :
    capacity word ≤ capacity (word ||| 2^j) := by
  have hr := checked word h
  unfold checkRow at hr
  simp only [Bool.and_eq_true] at hr
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hr.2 j (List.mem_range.mpr i))

private def fill (available occupied : Nat) : Nat → Nat
  | 0 => occupied
  | i+1 => if available.testBit i then fill available occupied i ||| 2^i
           else fill available occupied i

private theorem fill_small (b m : Nat) (hm : m < 2^12) (n : Nat) (hn : n ≤ 12) :
    fill b m n < 2^12 := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    have previous := ih (by omega)
    cases h : b.testBit n with
    | false => simpa [fill, h] using previous
    | true =>
      simpa [fill, h] using Nat.or_lt_two_pow previous
        (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) (show n < 12 by omega))

private theorem fill_bits (b m n j : Nat) : (fill b m n).testBit j =
    if j<n then (m.testBit j || b.testBit j) else m.testBit j := by
  induction n with
  | zero => simp [fill]
  | succ n ih =>
    by_cases same : j=n
    · subst j
      cases h : b.testBit n <;> simp [fill, h, ih, Nat.testBit_two_pow]
    · have cut : j<n+1 ↔ j<n := by omega
      cases h : b.testBit n <;> simp [fill, h, ih, Nat.testBit_two_pow, Ne.symm same, cut]

private theorem fill_increases (b m : Nat) (hm : m < 4096) (n : Nat) (hn : n ≤ 12) :
    capacity m ≤ capacity (fill b m n) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have old := ih (by omega)
    cases h : b.testBit n with
    | false => simpa [fill,h] using old
    | true =>
      have step := add_site (fill b m n) n (fill_small b m hm n (by omega)) (by omega)
      simpa [fill,h] using Nat.le_trans old step

theorem capacity_mono (m b : Nat) (hm : m < 4096) (hb : b < 4096)
    (supported : ∀ j, j < 12 → m.testBit j = true → b.testBit j = true) :
    capacity m ≤ capacity b := by
  have equality : fill b m 12 = b := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [fill_bits]
    by_cases inside : j < 12
    · simp only [inside, ↓reduceIte]
      cases h : m.testBit j with
      | false => simp
      | true => simp [supported j inside h]
    · have p : 2^12 ≤ 2^j := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      simp [inside, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm p),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb p)]
  rw [← equality]
  exact fill_increases b m hm 12 (by decide)

private theorem mask_small (s : Nat → Bool) (a n : Nat) : mask s a n < 2^n := by
  induction n generalizing a with
  | zero => simp [mask]
  | succ n ih =>
    have old := ih (a+1)
    cases e : s a <;> simp [mask, e, Nat.pow_succ] <;> omega

private def clipped (s : Nat → Bool) (start width j : Nat) : Bool :=
  decide (j < width) && s (start+j)

private theorem local_free {s : Nat → Bool} (free : Free s 90) (start width : Nat)
    (area : start+width ≤ 90) :
    Free (clipped s start width) 12 := by
  intro a d hd _ h0 h1 h2 h3
  simp only [clipped,Bool.and_eq_true,decide_eq_true_eq] at h0 h1 h2 h3
  apply free (start+a) d hd (by omega) h0.2
  · simpa only [Nat.add_assoc] using h1.2
  · simpa only [Nat.add_assoc] using h2.2
  · simpa only [Nat.add_assoc] using h3.2

private theorem mask_legal {f : Nat → Bool} (free : Free f 12) :
    legal (mask f 0 12) = true := by
  unfold legal
  apply List.all_eq_true.mpr
  intro a _
  apply List.all_eq_true.mpr
  intro d _
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
  rcases hit with ⟨⟨dp, bound⟩, ⟨⟨⟨a0,a1⟩,a2⟩,a3⟩⟩
  apply free a d dp bound
  · simpa only [mask_testBit f 0 12 a (by omega), Nat.zero_add] using a0
  · simpa only [mask_testBit f 0 12 (a+d) (by omega), Nat.zero_add] using a1
  · simpa only [mask_testBit f 0 12 (a+2*d) (by omega), Nat.zero_add] using a2
  · simpa only [mask_testBit f 0 12 (a+3*d) bound, Nat.zero_add] using a3

private theorem count_congr {f g : Nat → Bool} (a n : Nat)
    (same : ∀ j, a ≤ j → j < a+n → f j = g j) : count f a n = count g a n :=
  Nat.le_antisymm (count_mono a n (fun i lo hi v => (same i lo hi).symm.trans v))
    (count_mono a n (fun i lo hi v => (same i lo hi).trans v))

private theorem zero_count (a n : Nat) : count (fun _ => false) a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [count,ih]

private theorem clipped_count (s : Nat → Bool) (start width : Nat) (hw : width ≤ 12) :
    count (clipped s start width) 0 12 = count s start width := by
  have first : count (clipped s start width) 0 width =
      count (fun j => s (start+j)) 0 width :=
    count_congr 0 width (fun j _ hj => by simp [clipped, show j<width by omega])
  have last : count (clipped s start width) width (12-width) = 0 := by
    rw [← zero_count width (12-width)]
    apply count_congr
    intro j lo _
    simp [clipped, show ¬j<width by omega]
  have eq := count_append (clipped s start width) 0 width (12-width)
  rw [show width+(12-width)=12 by omega] at eq
  simpa [first,last,count_translate] using eq

def windowWord (board start width : Nat) : Nat := (board >>> start) % 2^width

theorem window_upper {s : Nat → Bool} (free : Free s 90) {board : Nat}
    (supported : Supports s board) (start width : Nat) (width_le : width ≤ 12)
    (area : start+width ≤ 90) : count s start width ≤ capacity (windowWord board start width) := by
  let f := clipped s start width
  let m := mask f 0 12
  have ms : m < 4096 := mask_small f 0 12
  have bs : windowWord board start width < 4096 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos width))
      (Nat.pow_le_pow_right Nat.zero_lt_two width_le)
  have ok : legal m = true := mask_legal (local_free free start width area)
  have fits : ∀ j, j<12 → m.testBit j = true → (windowWord board start width).testBit j = true := by
    intro j inside on
    have chosen : f j = true := by simpa only [m,mask_testBit f 0 12 j inside,Nat.zero_add] using on
    have v : j<width ∧ s (start+j)=true := by simpa only [f,clipped,Bool.and_eq_true,decide_eq_true_eq] using chosen
    simp only [windowWord,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨v.1,supported (start+j) (by omega) v.2⟩
  have eq : count m.testBit 0 12 = count f 0 12 :=
    count_congr 0 12 (fun j _ hj => by simpa [m] using mask_testBit f 0 12 j (by omega))
  have upper := Nat.le_trans (full_upper m ms ok) (capacity_mono m _ ms bs fits)
  rw [eq,clipped_count s start width width_le] at upper
  exact upper

/-- Split any residual of at most 24 unassigned sites at its middle twelve-site boundary. -/
def twoWindows (board start width : Nat) : Nat :=
  let first := min width 12
  capacity (windowWord board start first) + capacity (windowWord board (start+first) (width-first))

theorem twoWindows_upper {s : Nat → Bool} (free : Free s 90) {board : Nat}
    (supported : Supports s board) (start width : Nat) (width_le : width ≤ 24)
    (area : start+width ≤ 90) : count s start width ≤ twoWindows board start width := by
  let mid := min width 12
  have hmid : mid ≤ 12 := Nat.min_le_right _ _
  have hend : width-mid ≤ 12 := by dsimp [mid]; omega
  have e : mid+(width-mid)=width := by dsimp [mid]; omega
  have first := window_upper free supported start mid hmid (by omega)
  have last := window_upper free supported (start+mid) (width-mid) hend (by omega)
  have split := count_append s start mid (width-mid)
  rw [e] at split
  rw [split]
  exact Nat.add_le_add first last

end Erdos142Interval90.TwelveWindow

namespace Erdos142Interval90.WindowSelector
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
    decide (min (bound caps (n+1)) (TwelveWindow.twoWindows board start (n+1)) < k+1) ||
      (choose start accept n (k+1) word board &&
        (!(board.testBit site) || choose start accept n k next (nextBoard next)))

theorem choose_sound {s : Nat → Bool} {start : Nat} (free : Free s 90)
    (accept : Nat → Bool) {P : Prop}
    (finish : ∀ word, Known s word → accept word = true → P)
    (n k word board : Nat) (area : start+n ≤ 90) (narrow : n ≤ 24) (held : Known s word)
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
      have supportCount := TwelveWindow.twoWindows_upper free possible start (n+1) narrow area
      have enough : k+1 ≤ min (bound caps (n+1)) (TwelveWindow.twoWindows board start (n+1)) := by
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
          exact ih (k+1) word board (by omega) (by omega) held possible (by omega) without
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
          exact ih k next (nextBoard next) (by omega) (by omega) known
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
    23 k 0 (nextBoard 0) (by decide) (by decide) empty
    (Erdos142Interval90.DirectionalAvailability.supports free empty true 14) size checked
  intro tail held finishTail
  exact choose_sound (start := 0) free test finish 22 (23-k) tail (nextBoard tail)
    (by decide) (by decide) held (Erdos142Interval90.DirectionalAvailability.supports free held true 14)
    front finishTail

end Erdos142Interval90.WindowSelector

end OMA.Erdos142P23Suffix

namespace OMA.Erdos142P23Suffix.Erdos142Interval90.WindowRank14
open _root_.OMA.Erdos142P23Suffix.FourTermInterval
open _root_.OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalDecision
open _root_.OMA.Erdos142P23Suffix.Erdos142Interval90.WindowSelector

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

#print axioms enumeration
#print axioms all_words
end OMA.Erdos142P23Suffix.Erdos142Interval90.WindowRank14

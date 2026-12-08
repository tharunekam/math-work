import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

/-! A 23-point half with maximal 23-site end block of size at least 14 has
one of 62 oriented physical boards. The matching certificates give the opposite-half bound. -/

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

private def hintsAlphabet : HintAlphabet := ⟨⟨[0,3,1,1,1,1,0,1,5,1,1,1,2], #[0,1,67,66,68,69,2,7,5,6,8,9,10,12,11,13,14,15]⟩,
  ⟨[0,0,0,0,1,6,25,58,130,127,94,73,52,53,48,28], #[165,66,335,336,607,1911,2000,74,79,173,244,245,333,334,424,425,426,512,513,514,515,606,1733,1734,1820,1823,1909,1910,1998,1999,2086,2087,65,67,80,86,153,154,155,163,164,167,172,243,246,247,248,254,332,337,338,339,346,422,423,427,430,511,517,519,520,521,604,605,608,695,1213,1214,1288,1304,1378,1556,1727,1729,1817,1818,1822,1895,1907,1908,1912,1980,1990,1996,1997,2070,2085,2172,2260,2435,64,68,69,70,73,75,78,82,152,156,157,158,159,160,161,162,166,168,169,170,242,249,250,253,255,256,260,331,340,342,343,347,421,428,429,431,432,433,434,510,516,518,601,602,603,693,694,782,1022,1034,1123,1124,1212,1282,1287,1289,1297,1301,1302,1303,1376,1377,1385,1391,1456,1462,1463,1465,1546,1547,1551,1554,1563,1632,1634,1638,1642,1643,1644,1645,1717,1721,1722,1726,1728,1732,1810,1811,1816,1819,1821,1894,1896,1904,1906,1981,1982,1985,1987,1988,1991,1992,1994,2072,2074,2079,2080,2084,2160,2161,2162,2167,2168,2169,2170,2171,2173,2174,2250,2251,2257,2258,2259,2261,2340,2345,2347,2348,2433,2434,63,71,72,76,77,81,83,84,85,151,171,241,251,252,257,258,259,330,341,344,345,419,420,509,599,600,688,689,690,691,692,778,781,842,853,868,1033,1106,1110,1111,1119,1122,1194,1198,1199,1200,1207,1209,1283,1286,1295,1296,1298,1369,1370,1374,1375,1390,1455,1461,1464,1466,1467,1473,1474,1475,1545,1552,1553,1555,1564,1630,1631,1633,1635,1636,1637,1640,1641,1718,1719,1720,1724,1725,1731,1805,1808,1809,1812,1814,1815,1891,1892,1893,1897,1898,1899,1901,1902,1903,1905,1983,1986,1989,1993,1995,2071,2073,2075,2078,2081,2082,2083,2163,2166,2252,2255,2256,2341,2342,2344,2346,2430,2432,2520,2521,2522,62,150,240,310,329,418,507,508,576,597,598,687,754,755,779,780,840,843,844,854,869,933,940,942,943,956,1018,1021,1029,1031,1032,1103,1104,1105,1107,1108,1109,1118,1121,1192,1205,1206,1208,1210,1211,1278,1281,1284,1285,1299,1300,1365,1368,1371,1372,1373,1382,1383,1384,1386,1387,1388,1389,1454,1460,1476,1477,1542,1544,1550,1562,1565,1627,1647,1652,1715,1716,1723,1736,1738,1806,1807,1813,1825,1900,1984,2076,2077,2164,2165,2253,2254,2343,2431,61,239,309,328,575,577,596,663,664,665,666,674,686,752,753,760,761,762,763,764,777,841,852,867,924,926,927,931,932,1015,1017,1019,1020,1028,1030,1039,1041,1042,1102,1117,1120,1195,1196,1204,1277,1279,1280,1293,1364,1366,1380,1451,1453,1457,1458,1470,1471,1472,1541,1543,1549,1559,1561,1639,1649,1650,1651,1730,1737,1803,1804,1824,1913,149,221,237,238,308,395,396,416,417,506,672,673,751,776,836,838,839,848,851,865,866,925,928,930,937,941,944,1012,1027,1099,1114,1115,1116,1130,1190,1193,1197,1216,1217,1292,1294,1363,1459,1469,1478,1548,1557,1560,1628,1629,1648,1826,43,60,132,220,307,326,413,483,485,488,494,573,583,595,661,684,685,750,758,759,770,773,835,837,847,849,850,929,939,954,1013,1016,1025,1026,1040,1043,1101,1112,1113,1127,1128,1129,1188,1191,1290,1367,1379,1452,1540,1558,1646,1735,1739,148,219,236,327,397,399,414,415,484,486,487,501,502,503,505,574,580,591,592,593,594,671,678,682,683,748,749,769,774,857,858,860,864,935,936,951,955,1011,1014,1035,1038,1100,1126,1187,1203,1381,1468,1539,56,57,59,131,140,234,314,325,398,493,504,572,670,772,859,861,862,863,934,938,949,950,952,1037,1201,1215,1276,1291]⟩⟩
private def allAPKeys : List Nat := [43,131,483,219,307,835,396,747,2341,395,2253,2261,2522,132,220,309,2165,2173,2340,2434,748,2000,2252,484,572,660,1912,2077,2085,2087,2174,2346,2348,2521,308,661,1997,1999,2086,2164,2251,2258,2260,2431,2435,2520,397,485,573,1989,2161,2343,2347,2432,2433,221,487,574,1909,1911,1998,2073,2076,2163,2170,2172,2250,2345,310,398,399,486,1011,1821,1823,1901,1910,1985,2082,2084,2255,2259,2344,2430,1813,1988,2075,2162,2167,2171,2256,2257,923,1539,1725,1733,1822,1900,1987,1994,1996,2074,2079,2169,2342,1099,1637,1645,1734,1812,1897,1899,1906,1908,1986,1991,2083,2168,2254,924,1187,1633,1724,1803,1809,1811,1818,1891,1898,1980,1981,1995,2080,2081,2160,2166,1451,1627,1715,1721,1730,1820,1903,1992,1993,2071,2072,2078,836,837,1188,1363,1452,1545,1549,1732,1807,1892,1893,1894,1904,1905,1907,1983,2070,1012,1285,1461,1636,1642,1644,1723,1810,1815,1817,1819,1895,1982,1990,663,749,750,753,1017,1100,1101,1365,1372,1373,1457,1459,1546,1548,1556,1635,1716,1719,1722,1731,1804,1805,1806,1816,1984,577,925,1197,1364,1460,1540,1547,1554,1628,1634,1643,1720,1727,1729,1896,1902,575,662,665,927,1013,1014,1191,1276,1278,1281,1284,1369,1371,1458,1629,1631,1639,1717,1718,1728,1808,576,751,838,929,1105,1109,1193,1277,1453,1466,1541,1551,1555,1632,1641,1814,666,839,841,843,926,930,1189,1196,1283,1370,1378,1455,1463,1542,1543,1630,1640,1726,488,840,933,1021,1103,1104,1190,1279,1366,1367,1454,1467,1544,1552,1553,1638,664,1015,1020,1102,1107,1108,1194,1195,1282,1464,1465,1550,752,755,842,844,931,932,1018,1019,1106,1368,1375,1376,1377,1456,754,1016,1111,1192,1280,1287,1289,928,1199,1462,1198,1288,1374,1200,1286,1110,1022,86,1652,1913,85,1478,1824,1739,1826,1563,1564,1565,1825,1477,173,1389,1476,1735,1738,1388,1651,1736,84,223,1300,1557,1650,1737,1474,1475,1646,172,1391,1304,1387,1647,1648,1649,1299,1562,260,1211,1469,1561,83,1302,1303,1385,1386,1390,1468,1558,1560,1559,1296,1298,1472,171,1122,1210,1290,1381,1470,1473,845,1213,1214,1301,1471,259,1297,1379,1383,82,402,579,667,1124,1207,1209,1212,1380,1382,1384,170,1121,1208,1293,757,1023,1033,1294,347,668,1029,1120,1201,1205,1295,314,491,492,1112,1118,1291,1292,81,258,403,1032,1123,580,944,1119,346,493,1114,1117,1203,1204,1206,169,934,935,941,1031,1113,1116,943,1030,1034,80,434,762,940,942,1026,1115,257,853,854,936,938,1025,846,847,937,1028,168,850,851,1027,345,759,849,79,671,758,848,852,584,673,674,763,764,256,670,760,939,433,583,344,761,167,494,672,78,521,255,520,432,166,343,608,77,254,431,519,165,342,430,607,1216,518,76,253,695,1041,1215,164,955,1130,1217,47,48,341,429,1043,606,694,782,1129,1042,252,340,693,869,1125,1127,75,781,954,1035,1128,52,517,605,780,952,953,1126,163,865,868,956,251,692,1040,74,428,951,1036,1038,516,603,864,867,339,604,1039,162,863,1037,250,765,779,949,866,73,427,690,691,774,775,338,515,777,861,945,514,778,860,862,140,426,513,602,685,766,771,950,161,249,425,773,859,72,160,337,689,772,776,857,600,601,684,688,856,858,336,248,424,512,687,143,768,71,595,682,142,159,681,683,767,769,423,501,599,686,770,230,247,70,158,232,589,593,679,335,510,594,596,597,598,511,591,680,69,246,507,678,55,234,415,504,334,590,592,333,420,422,502,505,508,68,144,413,509,157,245,411,503,145,325,332,412,414,421,156,500,233,323,419,506,67,243,244,324,418,235,330,417,155,237,240,331,56,57,154,329,66,328,153,242,326,327,416,146,147,241,58,60,65,148,63,150,152,236,239,59,62,149,151,61,64,238]
private def checkedHints (e : Entry) (ok : hintedAccepted hintsAlphabet allAPKeys e = true) : ProvedWord := useHints hintsAlphabet allAPKeys e ok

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
private def suffix14Core1024 : ProvedWord := checkedHints ⟨29903985267559, 9, 0x20069b0b33522b0e26698058e0007c8ac2c2d75d6abcef5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1308 : ProvedWord := checkedHints ⟨31259315884903, 10, 0x194c5660a40526052f49a3572d0001e93547585faaced8e875⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1289 : ProvedWord := checkedHints ⟨31227103630183, 9, 0x1b484fbf1369bbb5db758065406b38001fa2b254756775743abf5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1215 : ProvedWord := checkedHints ⟨30357909810413, 9, 0x100cc071b12c2a2d8b5499aa4b0b0bc9610001ec2fce2605eedfdec75⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core530 : ProvedWord := checkedHints ⟨25179493254971, 7, 0x40269a9a90458d8f63512052c1c49183d8dc90cf8001f63513cd5daef5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1356 : ProvedWord := checkedHints ⟨31295286236007, 9, 0x40caa2375d606b546a08d7b991b0ca80d670003f4564a3565d3e43abf5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core967 : ProvedWord := checkedHints ⟨29501488639207, 8, 0x201d98ba9f51e57ab2fb31b005767aa6ec7981764e8000f2eb3d7c69f526bf1⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1094 : ProvedWord := checkedHints ⟨30178594739047, 9, 0x1315158c1dbbf75342f6cacd361666a4561c4cc20003d8706b0a8d5976ba935⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core969 : ProvedWord := checkedHints ⟨29501488639431, 8, 0x12266ddf0594b51e4facd5516cbf1d58aabe9f2f9768001f2d4fafc49ab2eb35⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core985 : ProvedWord := checkedHints ⟨29508580369771, 8, 0x246639d56d9d5bb59e5c7739bd39d8cdf77ad3184634530a96c70003cc6b0e6f6127ca35⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1917 : ProvedWord := checkedHints ⟨32676252788903, 7, 0x7eaeb25d872bd5c73a8665eff02eb497a36532fdd68d6bf780c2b8e0007b0a7694de1de9d⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core891 : ProvedWord := checkedHints ⟨29096262980455, 10, 0x2031610772c21d75aa3591bd6c1798c2c1b8914f0b01b1f0680007e0dc4b0a3565daea7c935⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core316 : ProvedWord := checkedHints ⟨21382770152295, 8, 0xe280a4d4a759266b93228a585e260c974742ed839a647cefc5214571c000f14f2706e243aeb5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core199 : ProvedWord := checkedHints ⟨15902123447143, 9, 0x1069e46a0d3b95446c3ac02aa3cb761d6a8d646ecac9f308a249008407847b0a3565d3e6ba935⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1297 : ProvedWord := checkedHints ⟨31252873433959, 9, 0x89de13bcdd6b909f61bbbeb21b0052c1d9b5930d939f49b0d606b38001e93547585675fa875b1d⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core515 : ProvedWord := checkedHints ⟨25179253335403, 8, 0x833f0058d1ab09ee5da8cdd9606cca7edb766f8d5b1b1b3767d4fd0a2b8e357730001e354524976b6d4f9⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core892 : ProvedWord := checkedHints ⟨29096263509355, 10, 0x201330fa35aebabddad8aec0f2e3b90ea42a3519b39db1006118d14c2a5b1c000f31ac30946b5d4853e579⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1516 : ProvedWord := checkedHints ⟨31776322573159, 9, 0x108ae86a8d6d769bb89b6eb027e46a8dbb991b3e7299b3dc957158d584efa329bf8520000f86ac28d4050ebbcbf5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1517 : ProvedWord := checkedHints ⟨31776323102059, 9, 0x806973f5016da802c61ab6d5fa80bdcbb519b007eb2bebb5c1ba16c4126290615c71abb98000f1aac202bf576b6d4f9⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1357 : ProvedWord := checkedHints ⟨31295286764843, 11, 0x212f4ffef9c98ce885ee5790eaed466cf98001d4855e5daa8bc1b49f828b4be018571c000f6125d6eabc90aed43adb539d⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core413 : ProvedWord := checkedHints ⟨24698216998251, 10, 0x807971dc8752157946a33673b35b23541b11b0eb024d834577b5bb2c014b070068e38a428ae38001e2924bb5b6abc90b5d4f9⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core984 : ProvedWord := checkedHints ⟨29508579840871, 9, 0xcb1d6f8309ed30f728d646cf99adea92755ce5511b00a1617a75a756d52cb4be8922be733b0e0d806c761c20003d871342a35aea4d779⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1184 : ProvedWord := checkedHints ⟨30333213561703, 10, 0xa3446f8abf957f1735d606f6b62bb6a82b9eed88d814542c2f4eb4eacd3145b8b6c76161601e658e29c20003d8685c4a35aea4d5eaef5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core1078 : ProvedWord := checkedHints ⟨30170273239911, 9, 0x38ab6c1be0d46970b00b1f1229891890ffec8bbcc051115c0167d8ec2c2e25a7e97328bf76a0b60e2980110b68e2e0054f03d87138343aeb5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core310 : ProvedWord := checkedHints ⟨20777984039483, 9, 0x823b3ef8534299167e7665fce14d0b89b9d83359345322e85dc9aa62e1671179367591f8680dab8e31c490134e0509cf8a5fe978a71309014a7779⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core200 : ProvedWord := checkedHints ⟨15902123976043, 11, 0x4005e7db5e7dd5ea8bc1bb6b27ff854575f6d8a80cb0ff5541a9575a8aeecb5d7cebedbe0b9c8d466ce7606094f8c714de40438001fc2c2ed4f901daea42af309⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core412 : ProvedWord := checkedHints ⟨24698216469351, 11, 0x20d773eca32c7cc5569db2ec01928d6b911baebb2c04b5e9bcb703cb75dfa2946bdcc8d836704cec939305afbb2617b6567561c5d83d2f62994df4fea638a02e7649b2f34e2e62aa232e31600152f2a78a5fe97b251a9f21d75a935⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core303 : ProvedWord := checkedHints ⟨19184283767655, 10, 0x10614376237ddbaeb1a81b348b99439379b49856bf341a82be0456facfc9c1ac2e8b0c97470ceba3b37454d47cfa7f60cbe045963f33f26458648a99cf9c7d8e1f59cf952167d8fc982da5f0dcea67c90759d1c7e8e112015a88f9a7f2585c1b1d75a875⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core514 : ProvedWord := checkedHints ⟨25179252806503, 11, 0x87d1d5b5da6ee26dbadfaeca13ef858c67df11a8d7b991b3e76381935c84fb11b0e34e6b5f400a9e00f17c35b1a75b65675671b37c38bb0786b4bd8a6005c165c00e738e356316dce44d45d1ce3c351f300054f8678d580110b68e2e0054f03e1ad8d64a350ebbc935⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core335 : ProvedWord := checkedHints ⟨22499730084711, 11, 0x1006ffc1d626a3530a26c9569db2ef57668d8bd5c9d511b0ddd7594be034564c2f6cad1aceace9456852d6863e6500e49d0c7b8fa2d2f759a2b99afcd42e3cc57fec5f2bfe2672bfe2ae22b742beb381d325ca844a1c48fcd5f4f8ce7480867049002a5e54f5a78920269c0a139f14bfd2f13f7d1592b3add43aeb5⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core320 : ProvedWord := checkedHints ⟨21499538545211, 14, 0x272e9ef816fdad7347d589853c9a1713b5bbcff6f0edd549b8eb01174574b7f6fdbceeca77ed61c4faf99fec6eea6c66e46d1761692919f9f612dfe5d53fff6f0ea1f62bbdad812f419eaefef677c3b03ce313ecf8a7a7b090a21a4e9ec2627b89001ae9e88b09267d33ee9ec2627a63d1eec1852df742ea40c8738a3e483a491c714864ba3a176c1cd323e77e29fdf4a4195497cc2239c63dc7002216d1c5c00a9e078a7938984ff6fef4faef375405⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core323 : ProvedWord := checkedHints ⟨21563963050537, 14, 0x128646ff4f8caa17f5a0a1713bced6ff6f0e94ee8da4dc75802ba8ba5bfbceedfb667f653b25f38f0cf577f603be1d875543edc77b5b15dccf2cbe7723372368bb03ce313ecf8a7a7b090a21a4e9ec2627b89001ae9e88b09267d33ee9ec2627a63d1eeca942667b116c2f240347c97efa2903eac1cd296d0b1c53c9a160c8738a3e483a491c714864ba3a176c1cd323e77e29fdf4a4195497cc2239c63dc7002216d1c5c00a9e078a79309c4ff6ef27d7f7b75405⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core305 : ProvedWord := checkedHints ⟨19575393196603, 15, 0x3b3c01898185a14eaff694ef0ea4ddcee3ac97d5dc1d4e7f677f73bb073f9b3ffda4bda1467abbfbd9dfef64cfbfb73bbbab7ed94ec06bb2f849ff033d76d0a0576d0b13d616a4000339d684d0e7033ab5a15850a20eb4a224ff756b42b0b13de9e8f7673d85769393a7ebb4eb4eae738c2d8534bf51d9ba22f2273f9203a3ac700d28726e6758fc96155a96fb0323e5fe8e19d6c7e49d599ec45be713991314ceabe9d686354571f92006d3d57d3adaed3ab01a4e7d62e195125df3014868e71fa3c16d2f86e7533e483ace8e3f47fdf4a2ca8da24a7149aceb0be901b2fe9709a00b3006a5eb4f88f9a7f255ab0b42ff6fb5e1d01779⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def suffix14Core300 : ProvedWord := checkedHints ⟨18613320522299, 14, 0x2fdd33e99f18da02dd5e776fdbf6b01ba9d6d95ab5c742b56bfa07f666f3301ace23e96fb82bb3ead5e6ccf7f9d1d0d262c857d67c9b42b753aa93773b03da7cdd1e8b63afdf667b2df7859aa66ed1764d916049aa3e4d8159b83518ce1b9ca5bd96e22d0a07f55accd81d238e11cc97d63b3743a8193733ac7c9aad4b7dc8b2933df0c9a75a25ccf7c3269d6d76d959d581d40cf95047333fb1c59e67bc9b00023ba5a4a14b128c0e7f29004e8b2fb17c88d20c25a702dc6a000c1d8ae1ce00073b15fa39c728b2a368929c526b3ac2fa406cbfa5c26802cc01a97ad3e23e69e7a723e01744bd2e0000a5f11f34ffdf71155ad0add40529d19d⟩ (by decide +kernel)

set_option maxRecDepth 131072 in
private def allFourteenMembers : List WordMember := [
  ⟨15902123447143, suffix14Core199⟩,
  ⟨15902123976043, suffix14Core200⟩,
  ⟨18613320522299, suffix14Core300⟩,
  ⟨19184283767655, suffix14Core303⟩,
  ⟨19575393196603, suffix14Core305⟩,
  ⟨20777984039483, suffix14Core310⟩,
  ⟨21382770152295, suffix14Core316⟩,
  ⟨21499538545211, suffix14Core320⟩,
  ⟨21563963054651, suffix14Core323⟩,
  ⟨22499730084711, suffix14Core335⟩,
  ⟨24698216469351, suffix14Core412⟩,
  ⟨24698216998251, suffix14Core413⟩,
  ⟨25179252806503, suffix14Core514⟩,
  ⟨25179253335403, suffix14Core515⟩,
  ⟨25179493254971, suffix14Core530⟩,
  ⟨29096262980455, suffix14Core891⟩,
  ⟨29096263509355, suffix14Core892⟩,
  ⟨29501488639207, suffix14Core967⟩,
  ⟨29501488639213, suffix14Core968⟩,
  ⟨29501488639339, suffix14Core963⟩,
  ⟨29501488639431, suffix14Core969⟩,
  ⟨29501488639435, suffix14Core963⟩,
  ⟨29501488639437, suffix14Core970⟩,
  ⟨29501488639438, suffix14Core964⟩,
  ⟨29508579840871, suffix14Core984⟩,
  ⟨29508580369771, suffix14Core985⟩,
  ⟨29903985267559, suffix14Core1024⟩,
  ⟨30170273239911, suffix14Core1078⟩,
  ⟨30178594739047, suffix14Core1094⟩,
  ⟨30284808480569, suffix14Core1126⟩,
  ⟨30284808484073, suffix14Core1127⟩,
  ⟨30284808484409, suffix14Core1126⟩,
  ⟨30284808484465, suffix14Core1127⟩,
  ⟨30284808484577, suffix14Core1127⟩,
  ⟨30333213561703, suffix14Core1184⟩,
  ⟨30357909810413, suffix14Core1215⟩,
  ⟨31227103630183, suffix14Core1289⟩,
  ⟨31252873433959, suffix14Core1297⟩,
  ⟨31259315884903, suffix14Core1308⟩,
  ⟨31295286236007, suffix14Core1356⟩,
  ⟨31295286764907, suffix14Core1357⟩,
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
  ⟨31776322573159, suffix14Core1516⟩,
  ⟨31776323102059, suffix14Core1517⟩,
  ⟨32588899156919, suffix14Core1852⟩,
  ⟨32676252858551, suffix14Core1917⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def allFourteen : Dictionary := inheritedBucket allFourteenMembers (by decide +kernel)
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

namespace OMA.Erdos142P23Suffix
namespace FourTermInterval

/-- Reflect the first 45 sites. The padded selection stays progression-free
on the entire interval, so the original left-word classifier applies. -/
def halfMirror (s : Nat → Bool) (i : Nat) : Bool :=
  if i < 45 then s (44-i) else false

theorem halfMirror_free {s : Nat → Bool} (free : Free s 90) : Free (halfMirror s) 90 := by
  intro a d positive room h0 h1 h2 h3
  have pull (j : Nat) (chosen : halfMirror s j = true) : j < 45 ∧ s (44-j) = true := by
    by_cases inside : j < 45
    · exact ⟨inside, by simpa only [halfMirror, if_pos inside] using chosen⟩
    · simp [halfMirror, inside] at chosen
  have endInside := (pull _ h3).1
  have e0 : 44-(a+3*d)+3*d = 44-a := by omega
  have e1 : 44-(a+3*d)+2*d = 44-(a+d) := by omega
  have e2 : 44-(a+3*d)+d = 44-(a+2*d) := by omega
  exact free (44-(a+3*d)) d positive (by omega) (pull _ h3).2
    (by simpa only [e2] using (pull _ h2).2)
    (by simpa only [e1] using (pull _ h1).2)
    (by simpa only [e0] using (pull _ h0).2)

theorem halfMirror_count (s : Nat → Bool) (i n : Nat) (within : i+n ≤ 45) :
    count (halfMirror s) i n = count s (45-i-n) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have rest := ih (i+1) (by omega)
    have base : 45-(i+1)-n = 45-i-(n+1) := by omega
    have last : 45-i-(n+1)+n = 44-i := by omega
    have append : count s (45-i-(n+1)) (n+1) =
        count s (45-i-(n+1)) n + (if s (44-i) then 1 else 0) := by
      rw [count_append, last]
      simp only [count, Nat.add_zero]
    have current : halfMirror s i = s (44-i) := by
      simp only [halfMirror, if_pos (show i < 45 by omega)]
    rw [count, rest, base, append, current]
    exact Nat.add_comm _ _

/-- The two 23-site end intervals cover the whole 45-site support. -/
theorem otherEnd_has_twelve {s : Nat → Bool} (left : count s 0 45 = 23)
    (low : ¬ 12 ≤ count s 22 23) : 12 ≤ count s 0 23 := by
  have whole := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + count s 22 23 at whole
  have first := count_append s 0 22 1
  change count s 0 23 = count s 0 22 + count s 22 1 at first
  omega

theorem rank_orientation {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23) :
    12 ≤ count s 22 23 ∨
      (Free (halfMirror s) 90 ∧ count (halfMirror s) 0 45 = 23 ∧
        12 ≤ count (halfMirror s) 22 23) := by
  by_cases high : 12 ≤ count s 22 23
  · exact Or.inl high
  · right
    have full : count (halfMirror s) 0 45 = count s 0 45 := halfMirror_count s 0 45 (by decide)
    have tail : count (halfMirror s) 22 23 = count s 0 23 := halfMirror_count s 22 23 (by decide)
    refine ⟨halfMirror_free free, full.trans left, ?_⟩
    rw [tail]
    exact otherEnd_has_twelve left high

end FourTermInterval

namespace Erdos142Interval90.WholeRight23
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.PhysicalDecision

def reverseWord (w : Nat) : Nat := mask (fun j => w.testBit (44-j)) 0 45

theorem reflected_sites {s : Nat → Bool} {w : Nat} (held : Known (halfMirror s) w) :
    ∀ j ∈ _root_.OMA.Erdos142.Omission.leftSites (reverseWord w), s j = true := by
  intro j member
  have part := List.mem_filter.mp member
  have inside : j < 45 := List.mem_range.mp part.1
  have bit : w.testBit (44-j) = true := by
    have physical := mask_testBit (fun k => w.testBit (44-k)) 0 45 j inside
    calc
      w.testBit (44-j) = (reverseWord w).testBit j := by
        simpa only [reverseWord, Nat.zero_add] using physical.symm
      _ = true := part.2
  have same : 44-(44-j) = j := by omega
  have other : 44-j < 45 := by omega
  simpa only [halfMirror, if_pos other, same] using (held (44-j) bit).2

end Erdos142Interval90.WholeRight23


namespace Erdos142Interval90.WholeRight23
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem bothInCatalogue : Erdos142Interval90.PhysicalRank14.words.all (fun w =>
  _root_.OMA.Erdos142.Omission.allFourteen.has w && _root_.OMA.Erdos142.Omission.allFourteen.has (reverseWord w)) = true := by decide +kernel
end Erdos142Interval90.WholeRight23
namespace FourTermInterval
/-- Both orientations of all 31 exact rank-fourteen words satisfy the right bound. -/
theorem opposite23_at_either_fourteen {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 23) (suffix : count s 22 23 = 14 ∨ count (halfMirror s) 22 23 = 14) : count s 45 45 ≤ 17 := by
  rcases suffix with direct | mirrored
  · obtain ⟨w, member, held⟩ := Erdos142Interval90.PhysicalRank14.all_words free left direct
    have both := List.all_eq_true.mp Erdos142Interval90.WholeRight23.bothInCatalogue w member
    have accepted := (_root_.OMA.Erdos142.Omission.andParts both).1
    exact _root_.OMA.Erdos142.Omission.allFourteen.sound w accepted s free
      (fun j hj => (held j (List.mem_filter.mp hj).2).2)
  · have mirrorLeft : count (halfMirror s) 0 45 = 23 := by
      simpa using (halfMirror_count s 0 45 (by decide)).trans left
    obtain ⟨w, member, held⟩ := Erdos142Interval90.PhysicalRank14.all_words (halfMirror_free free) mirrorLeft mirrored
    have both := List.all_eq_true.mp Erdos142Interval90.WholeRight23.bothInCatalogue w member
    have accepted := (_root_.OMA.Erdos142.Omission.andParts both).2
    exact _root_.OMA.Erdos142.Omission.allFourteen.sound (Erdos142Interval90.WholeRight23.reverseWord w) accepted s free
      (Erdos142Interval90.WholeRight23.reflected_sites held)
end FourTermInterval
end OMA.Erdos142P23Suffix

namespace OMA.Erdos142P23Suffix.FourTermInterval
/-- The oriented rank-14 case of the exact 23+17 physical interval bound. -/
theorem opposite23_at_fourteen {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 23) (suffix : count s 22 23 = 14) : count s 45 45 ≤ 17 := by
  obtain ⟨w, member, held⟩ := Erdos142Interval90.PhysicalRank14.all_words free left suffix
  have known := List.all_eq_true.mp _root_.OMA.Erdos142.Omission.suffix14Catalogue w member
  exact _root_.OMA.Erdos142.Omission.suffix14Dictionary.sound w known s free
    (fun j hj => (held j (List.mem_filter.mp hj).2).2)
end OMA.Erdos142P23Suffix.FourTermInterval

namespace OMA.Erdos142P23Suffix.FourTermInterval

/-- The two end blocks of width 23 in the first 45 sites share exactly site 22. -/
theorem end_block_sum (s : Nat → Bool) :
    count s 0 23 + count s 22 23 = count s 0 45 + count s 22 1 := by
  have first := count_append s 0 22 1
  have all := count_append s 0 22 23
  change count s 0 23 = count s 0 22 + count s 22 1 at first
  change count s 0 45 = count s 0 22 + count s 22 23 at all
  omega

def endRank (s : Nat → Bool) : Nat := max (count s 0 23) (count s 22 23)

theorem endRank_bounds {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23) :
    12 ≤ endRank s ∧ endRank s ≤ 14 := by
  have upperA := Capped.bound_sound ForwardCap44.all free 0 23 (by decide)
  have upperB := Capped.bound_sound ForwardCap44.all free 22 23 (by decide)
  change count s 0 23 ≤ 14 at upperA
  change count s 22 23 ≤ 14 at upperB
  have sum := end_block_sum s
  have coverA := Nat.le_max_left (count s 0 23) (count s 22 23)
  have coverB := Nat.le_max_right (count s 0 23) (count s 22 23)
  unfold endRank
  exact ⟨by omega, Nat.max_le.mpr ⟨upperA,upperB⟩⟩

/-- The previously checked 62-board proof closes the entire maximal-rank-14 class. -/
theorem opposite23_at_max_fourteen {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 23) (rank : endRank s = 14) : count s 45 45 ≤ 17 := by
  apply opposite23_at_either_fourteen free left
  unfold endRank at rank
  rcases Nat.le_total (count s 0 23) (count s 22 23) with ab | ba
  · exact Or.inl ((Nat.max_eq_right ab).symm.trans rank)
  · have mirror := halfMirror_count s 22 23 (by decide)
    change count (halfMirror s) 22 23 = count s 0 23 at mirror
    exact Or.inr (mirror.trans ((Nat.max_eq_left ba).symm.trans rank))

def EndRankStatement (k : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → count s 0 45 = 23 → endRank s = k → count s 45 45 ≤ 17

theorem opposite23_iff_two_remaining :
    (∀ s : Nat → Bool, Free s 90 → count s 0 45 = 23 → count s 45 45 ≤ 17) ↔
        EndRankStatement 12 ∧ EndRankStatement 13 := by
  constructor
  · intro complete
    exact ⟨fun s f h _ => complete s f h, fun s f h _ => complete s f h⟩
  · rintro ⟨twelve,thirteen⟩ s free left
    obtain ⟨lo,hi⟩ := endRank_bounds free left
    by_cases r12 : endRank s = 12
    · exact twelve s free left r12
    by_cases r13 : endRank s = 13
    · exact thirteen s free left r13
    exact opposite23_at_max_fourteen free left (by omega)

end OMA.Erdos142P23Suffix.FourTermInterval

namespace OMA.Erdos142P23Suffix.FourAP90

def selected (T : Finset ℕ) (i : ℕ) : Bool := decide (i+1 ∈ T)

theorem window_count (T : Finset ℕ) (i n : ℕ) :
    FourTermInterval.count (selected T) i n =
      (T.filter fun x => i < x ∧ x ≤ i+n).card := by
  induction n generalizing i with
  | zero =>
    rw [FourTermInterval.count]
    symm
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hw := (Finset.mem_filter.mp hx).2
    omega
  | succ n ih =>
    let R := T.filter fun x => i+1 < x ∧ x ≤ (i+1)+n
    have nextcount : FourTermInterval.count (selected T) (i+1) n = R.card := ih (i+1)
    have fresh : i+1 ∉ R := by simp [R]
    rw [FourTermInterval.count, nextcount]
    by_cases member : i+1 ∈ T
    · have decomp : (T.filter fun x => i < x ∧ x ≤ i+(n+1)) = insert (i+1) R := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, R]
        constructor
        · rintro ⟨hx, hlo, hhi⟩
          by_cases eq : x = i+1
          · exact Or.inl eq
          · exact Or.inr ⟨hx, by omega, by omega⟩
        · rintro (rfl | ⟨hx, hlo, hhi⟩)
          · exact ⟨member, by omega, by omega⟩
          · exact ⟨hx, by omega, by omega⟩
      rw [decomp, Finset.card_insert_of_notMem fresh]
      simp [selected, member, Nat.add_comm]
    · have decomp : (T.filter fun x => i < x ∧ x ≤ i+(n+1)) = R := by
        ext x
        simp only [Finset.mem_filter, R]
        constructor
        · rintro ⟨hx, hlo, hhi⟩
          have ne : x ≠ i+1 := fun e => member (e ▸ hx)
          exact ⟨hx, by omega, by omega⟩
        · rintro ⟨hx, hlo, hhi⟩
          exact ⟨hx, by omega, by omega⟩
      rw [decomp]
      simp [selected, member]

theorem half_counts {T : Finset ℕ} (inside : T ⊆ Finset.Icc 1 90) :
    FourTermInterval.count (selected T) 0 45 = (T.filter (fun i => i ≤ 45)).card ∧
    FourTermInterval.count (selected T) 45 45 = (T.filter (fun i => ¬ i ≤ 45)).card := by
  constructor <;> rw [window_count] <;> apply congrArg Finset.card <;> ext j
  all_goals
    simp only [Finset.mem_filter]
    constructor <;> intro h
    · exact ⟨h.1, by omega⟩
    · have bounds := Finset.mem_Icc.mp (inside h.1)
      exact ⟨h.1, by omega, by omega⟩
end OMA.Erdos142P23Suffix.FourAP90

open OMA.Erdos142P23Suffix.FourTermInterval OMA.Erdos142P23Suffix.FourAP90 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2_H3_R1.H3 := by
  intro W inside noFour leftSize high
  let s := selected W
  have free : Free s 90 := by
    intro a d positive within h0 h1 h2 h3
    simp only [s, selected, decide_eq_true_eq] at h0 h1 h2 h3
    apply noFour (a+1) d positive
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl | rfl | rfl | rfl
    · simpa using h0
    · convert h1 using 1 <;> omega
    · convert h2 using 1 <;> omega
    · convert h3 using 1 <;> omega
  obtain ⟨leftHalf, rightHalf⟩ := half_counts inside
  have left : count s 0 45 = 23 := leftHalf.trans leftSize
  have first : count s 0 23 = (W.filter (fun i => i ≤ 23)).card := by
    rw [show count s 0 23 = _ from window_count W 0 23]
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj, hlo, hhi⟩
      exact ⟨hj, by omega⟩
    · rintro ⟨hj, hhi⟩
      have bound := Finset.mem_Icc.mp (inside hj)
      exact ⟨hj, by omega, by omega⟩
  have last : count s 22 23 = (W.filter (fun i => 23 ≤ i ∧ i ≤ 45)).card := by
    rw [show count s 22 23 = _ from window_count W 22 23]
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hj, hlo, hhi⟩ <;> exact ⟨hj, by omega, by omega⟩
  have atLeast : 14 ≤ endRank s := by
    unfold endRank
    rw [first,last]
    exact high
  have rank : endRank s = 14 := Nat.le_antisymm (endRank_bounds free left).2 atLeast
  exact rightHalf ▸ opposite23_at_max_fourteen free left rank

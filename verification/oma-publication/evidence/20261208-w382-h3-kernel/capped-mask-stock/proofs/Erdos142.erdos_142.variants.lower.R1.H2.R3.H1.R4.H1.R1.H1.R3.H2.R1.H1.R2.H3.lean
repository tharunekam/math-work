import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

/-! The registered W382 left-half enumeration reduces the 23-point case to 2,892 physical AP-omission certificates. Each certificate is checked in the Lean kernel. -/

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

end Erdos142Interval90.LeftTwentyThree

end OMA.Erdos142P23Suffix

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


/-- A finite board represented by its occupied bit positions. -/
def listedMask : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| listedMask xs

private theorem truth_eq {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem listedMask_bit (xs : List Nat) (j : Nat) : (listedMask xs).testBit j = xs.contains j := by
  apply truth_eq
  rw [List.contains_iff_mem]
  induction xs with
  | nil => simp [listedMask]
  | cons x xs ih =>
    simp only [listedMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem listedMask_view (xs : List Nat) : (listedMask xs).testBit = xs.contains :=
  funext (listedMask_bit xs)

def eraseMask (u removed : Nat) : Nat := u ^^^ (u &&& removed)

theorem eraseMask_listed (u row : List Nat) :
    eraseMask (listedMask u) (listedMask row) = listedMask (rest u row) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have restBit : (rest u row).contains j = (u.contains j && !(row.contains j)) := by
    apply truth_eq
    simp only [rest, List.contains_iff_mem, List.mem_filter, Bool.and_eq_true]
  simp only [eraseMask,Nat.testBit_xor,Nat.testBit_and,listedMask_bit,restBit]
  cases u.contains j <;> cases row.contains j <;> rfl

def visibleMask (lookup : RowDB) (u held key : Nat) : Option (List Nat) := do
  let row ← lookup key
  if row.all u.testBit then some (row.filter fun j => !(held.testBit j)) else none

theorem visibleMask_eq (lookup : RowDB) (u held : List Nat) (key : Nat) :
    visibleMask lookup (listedMask u) (listedMask held) key = visible lookup u held key := by
  cases found : lookup key with
  | none => simp [visibleMask,visible,found]
  | some row => simp [visibleMask,visible,found,listedMask_view,listedMask_bit,rest]

def visibleRowsMask (lookup : RowDB) (u held : Nat) : List Nat → Option (List (List Nat))
  | [] => some []
  | key::keys => do
    let first ← visibleMask lookup u held key
    let other ← visibleRowsMask lookup u held keys
    some (first::other)

theorem visibleRowsMask_eq (lookup : RowDB) (u held keys : List Nat) :
    visibleRowsMask lookup (listedMask u) (listedMask held) keys = visibleRows lookup u held keys := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    cases first : visible lookup u held key <;> cases more : visibleRows lookup u held keys <;>
      simp [visibleRowsMask,visibleRows,visibleMask_eq,first,more,ih]

def packedMask : Nat → List (List Nat) → Bool
  | _, [] => true
  | u, row::rows => row.all u.testBit && packedMask (eraseMask u (listedMask row)) rows

theorem packedMask_eq (u : List Nat) (rows : List (List Nat)) :
    packedMask (listedMask u) rows = packed u rows := by
  induction rows generalizing u with
  | nil => rfl
  | cons row rows ih => simp only [packedMask,packed,listedMask_view,eraseMask_listed,ih]

def childrenMask (next : Nat → Nat → Nat → Tree → Bool) (u want : Nat) :
    Nat → List Nat → List Tree → Bool
  | _, [], [] => true
  | earlier, x::xs, child::children =>
    next (eraseMask u (listedMask [x])) earlier want child &&
      childrenMask next u want (2^x ||| earlier) xs children
  | _, _, _ => false

theorem childrenMask_eq (next : Nat → Nat → Nat → Tree → Bool)
    (old : List Nat → List Nat → Nat → Tree → Bool)
    (agrees : ∀ (u earlier : List Nat) (want : Nat) (t : Tree),
      next (listedMask u) (listedMask earlier) want t = old u earlier want t)
    (u : List Nat) (want : Nat) (earlier row : List Nat) (trees : List Tree) :
    childrenMask next (listedMask u) want (listedMask earlier) row trees =
      checkChildren old u want earlier row trees := by
  induction row generalizing earlier trees with
  | nil => cases trees <;> rfl
  | cons x xs ih =>
    cases trees with
    | nil => rfl
    | cons t ts =>
      simp only [childrenMask,checkChildren,eraseMask_listed,agrees]
      exact congrArg (fun result => old (rest u [x]) earlier want t && result) (ih (x::earlier) ts)

def verifyMask (lookup : RowDB) : Nat → Nat → Nat → Nat → Tree → Bool
  | 0, _, _, _, _ => false
  | _+1, _, _, 0, _ => true
  | _+1, _, _, _+1, .enough => false
  | _+1, u, held, n+1, .matching keys =>
    match visibleRowsMask lookup u held keys with
    | none => false
    | some rows => decide (n+1 ≤ rows.length) && packedMask u rows
  | _+1, u, held, _+1, .completed key =>
    match visibleMask lookup u held key with
    | some [] => true
    | _ => false
  | fuel+1, u, held, n+1, .branch key children =>
    match visibleMask lookup u held key with
    | none => false
    | some row => childrenMask (verifyMask lookup fuel) u n held row children

/-- Every Boolean verdict of the bitset verifier agrees with the original list verifier. -/
theorem verifyMask_eq (lookup : RowDB) (fuel : Nat) (u held : List Nat) (want : Nat) (t : Tree) :
    verifyMask lookup fuel (listedMask u) (listedMask held) want t = verify lookup fuel u held want t := by
  induction fuel generalizing u held want t with
  | zero => rfl
  | succ fuel ih =>
    cases want with
    | zero => rfl
    | succ n =>
      cases t with
      | enough => rfl
      | completed key => simp only [verifyMask,verify,visibleMask_eq]
      | matching keys =>
        simp only [verifyMask,verify,visibleRowsMask_eq]
        cases visibleRows lookup u held keys <;> simp [packedMask_eq]
      | branch key children =>
        simp only [verifyMask,verify,visibleMask_eq]
        cases v : visible lookup u held key with
        | none => rfl
        | some row => exact childrenMask_eq (verifyMask lookup fuel) (verify lookup fuel) ih u n held row children

def maskAccepted (book : HintAlphabet) (keys : List Nat) (e : Entry) : Bool :=
  match hintedTree book keys e with
  | none => false
  | some tree =>
    let sites := wordAvailable e.word
    verifyMask (wordRow e.word) e.depth (listedMask sites) 0 (sites.length - 17) tree

theorem maskAccepted_eq (book : HintAlphabet) (keys : List Nat) (e : Entry) :
    maskAccepted book keys e = hintedAccepted book keys e := by
  cases ok : hintedTree book keys e with
  | none => simp [maskAccepted,hintedAccepted,ok]
  | some t =>
    simp only [maskAccepted,hintedAccepted,ok]
    exact verifyMask_eq (wordRow e.word) e.depth (wordAvailable e.word) [] _ t

theorem maskAccepted_sound (book : HintAlphabet) (keys : List Nat) (e : Entry)
    (ok : maskAccepted book keys e = true) : Statement e.word :=
  hintedSound book keys e (by rw [← maskAccepted_eq]; exact ok)

def checkedMaskHints (book : HintAlphabet) (keys : List Nat) (e : Entry)
    (accepted : maskAccepted book keys e = true) : ProvedWord :=
  ⟨e.word, maskAccepted_sound book keys e accepted⟩

def chosenBounds (refs : List (List ProvedWord × Nat)) : Dictionary :=
  sharedBounds (refs.filterMap fun pair => pair.1[pair.2]?)

private def hintsAlphabet : HintAlphabet := ⟨⟨[0,3,1,1,1,1,0,1,5,1,1,1,2], #[0,1,67,66,68,69,2,7,5,6,8,9,10,12,11,13,14,15]⟩,
  ⟨[0,0,0,0,1,6,25,58,130,127,94,73,52,53,48,28], #[165,66,335,336,607,1911,2000,74,79,173,244,245,333,334,424,425,426,512,513,514,515,606,1733,1734,1820,1823,1909,1910,1998,1999,2086,2087,65,67,80,86,153,154,155,163,164,167,172,243,246,247,248,254,332,337,338,339,346,422,423,427,430,511,517,519,520,521,604,605,608,695,1213,1214,1288,1304,1378,1556,1727,1729,1817,1818,1822,1895,1907,1908,1912,1980,1990,1996,1997,2070,2085,2172,2260,2435,64,68,69,70,73,75,78,82,152,156,157,158,159,160,161,162,166,168,169,170,242,249,250,253,255,256,260,331,340,342,343,347,421,428,429,431,432,433,434,510,516,518,601,602,603,693,694,782,1022,1034,1123,1124,1212,1282,1287,1289,1297,1301,1302,1303,1376,1377,1385,1391,1456,1462,1463,1465,1546,1547,1551,1554,1563,1632,1634,1638,1642,1643,1644,1645,1717,1721,1722,1726,1728,1732,1810,1811,1816,1819,1821,1894,1896,1904,1906,1981,1982,1985,1987,1988,1991,1992,1994,2072,2074,2079,2080,2084,2160,2161,2162,2167,2168,2169,2170,2171,2173,2174,2250,2251,2257,2258,2259,2261,2340,2345,2347,2348,2433,2434,63,71,72,76,77,81,83,84,85,151,171,241,251,252,257,258,259,330,341,344,345,419,420,509,599,600,688,689,690,691,692,778,781,842,853,868,1033,1106,1110,1111,1119,1122,1194,1198,1199,1200,1207,1209,1283,1286,1295,1296,1298,1369,1370,1374,1375,1390,1455,1461,1464,1466,1467,1473,1474,1475,1545,1552,1553,1555,1564,1630,1631,1633,1635,1636,1637,1640,1641,1718,1719,1720,1724,1725,1731,1805,1808,1809,1812,1814,1815,1891,1892,1893,1897,1898,1899,1901,1902,1903,1905,1983,1986,1989,1993,1995,2071,2073,2075,2078,2081,2082,2083,2163,2166,2252,2255,2256,2341,2342,2344,2346,2430,2432,2520,2521,2522,62,150,240,310,329,418,507,508,576,597,598,687,754,755,779,780,840,843,844,854,869,933,940,942,943,956,1018,1021,1029,1031,1032,1103,1104,1105,1107,1108,1109,1118,1121,1192,1205,1206,1208,1210,1211,1278,1281,1284,1285,1299,1300,1365,1368,1371,1372,1373,1382,1383,1384,1386,1387,1388,1389,1454,1460,1476,1477,1542,1544,1550,1562,1565,1627,1647,1652,1715,1716,1723,1736,1738,1806,1807,1813,1825,1900,1984,2076,2077,2164,2165,2253,2254,2343,2431,61,239,309,328,575,577,596,663,664,665,666,674,686,752,753,760,761,762,763,764,777,841,852,867,924,926,927,931,932,1015,1017,1019,1020,1028,1030,1039,1041,1042,1102,1117,1120,1195,1196,1204,1277,1279,1280,1293,1364,1366,1380,1451,1453,1457,1458,1470,1471,1472,1541,1543,1549,1559,1561,1639,1649,1650,1651,1730,1737,1803,1804,1824,1913,149,221,237,238,308,395,396,416,417,506,672,673,751,776,836,838,839,848,851,865,866,925,928,930,937,941,944,1012,1027,1099,1114,1115,1116,1130,1190,1193,1197,1216,1217,1292,1294,1363,1459,1469,1478,1548,1557,1560,1628,1629,1648,1826,43,60,132,220,307,326,413,483,485,488,494,573,583,595,661,684,685,750,758,759,770,773,835,837,847,849,850,929,939,954,1013,1016,1025,1026,1040,1043,1101,1112,1113,1127,1128,1129,1188,1191,1290,1367,1379,1452,1540,1558,1646,1735,1739,148,219,236,327,397,399,414,415,484,486,487,501,502,503,505,574,580,591,592,593,594,671,678,682,683,748,749,769,774,857,858,860,864,935,936,951,955,1011,1014,1035,1038,1100,1126,1187,1203,1381,1468,1539,56,57,59,131,140,234,314,325,398,493,504,572,670,772,859,861,862,863,934,938,949,950,952,1037,1201,1215,1276,1291]⟩⟩
private def allAPKeys : List Nat := [43,131,483,219,307,835,396,747,2341,395,2253,2261,2522,132,220,309,2165,2173,2340,2434,748,2000,2252,484,572,660,1912,2077,2085,2087,2174,2346,2348,2521,308,661,1997,1999,2086,2164,2251,2258,2260,2431,2435,2520,397,485,573,1989,2161,2343,2347,2432,2433,221,487,574,1909,1911,1998,2073,2076,2163,2170,2172,2250,2345,310,398,399,486,1011,1821,1823,1901,1910,1985,2082,2084,2255,2259,2344,2430,1813,1988,2075,2162,2167,2171,2256,2257,923,1539,1725,1733,1822,1900,1987,1994,1996,2074,2079,2169,2342,1099,1637,1645,1734,1812,1897,1899,1906,1908,1986,1991,2083,2168,2254,924,1187,1633,1724,1803,1809,1811,1818,1891,1898,1980,1981,1995,2080,2081,2160,2166,1451,1627,1715,1721,1730,1820,1903,1992,1993,2071,2072,2078,836,837,1188,1363,1452,1545,1549,1732,1807,1892,1893,1894,1904,1905,1907,1983,2070,1012,1285,1461,1636,1642,1644,1723,1810,1815,1817,1819,1895,1982,1990,663,749,750,753,1017,1100,1101,1365,1372,1373,1457,1459,1546,1548,1556,1635,1716,1719,1722,1731,1804,1805,1806,1816,1984,577,925,1197,1364,1460,1540,1547,1554,1628,1634,1643,1720,1727,1729,1896,1902,575,662,665,927,1013,1014,1191,1276,1278,1281,1284,1369,1371,1458,1629,1631,1639,1717,1718,1728,1808,576,751,838,929,1105,1109,1193,1277,1453,1466,1541,1551,1555,1632,1641,1814,666,839,841,843,926,930,1189,1196,1283,1370,1378,1455,1463,1542,1543,1630,1640,1726,488,840,933,1021,1103,1104,1190,1279,1366,1367,1454,1467,1544,1552,1553,1638,664,1015,1020,1102,1107,1108,1194,1195,1282,1464,1465,1550,752,755,842,844,931,932,1018,1019,1106,1368,1375,1376,1377,1456,754,1016,1111,1192,1280,1287,1289,928,1199,1462,1198,1288,1374,1200,1286,1110,1022,86,1652,1913,85,1478,1824,1739,1826,1563,1564,1565,1825,1477,173,1389,1476,1735,1738,1388,1651,1736,84,223,1300,1557,1650,1737,1474,1475,1646,172,1391,1304,1387,1647,1648,1649,1299,1562,260,1211,1469,1561,83,1302,1303,1385,1386,1390,1468,1558,1560,1559,1296,1298,1472,171,1122,1210,1290,1381,1470,1473,845,1213,1214,1301,1471,259,1297,1379,1383,82,402,579,667,1124,1207,1209,1212,1380,1382,1384,170,1121,1208,1293,757,1023,1033,1294,347,668,1029,1120,1201,1205,1295,314,491,492,1112,1118,1291,1292,81,258,403,1032,1123,580,944,1119,346,493,1114,1117,1203,1204,1206,169,934,935,941,1031,1113,1116,943,1030,1034,80,434,762,940,942,1026,1115,257,853,854,936,938,1025,846,847,937,1028,168,850,851,1027,345,759,849,79,671,758,848,852,584,673,674,763,764,256,670,760,939,433,583,344,761,167,494,672,78,521,255,520,432,166,343,608,77,254,431,519,165,342,430,607,1216,518,76,253,695,1041,1215,164,955,1130,1217,47,48,341,429,1043,606,694,782,1129,1042,252,340,693,869,1125,1127,75,781,954,1035,1128,52,517,605,780,952,953,1126,163,865,868,956,251,692,1040,74,428,951,1036,1038,516,603,864,867,339,604,1039,162,863,1037,250,765,779,949,866,73,427,690,691,774,775,338,515,777,861,945,514,778,860,862,140,426,513,602,685,766,771,950,161,249,425,773,859,72,160,337,689,772,776,857,600,601,684,688,856,858,336,248,424,512,687,143,768,71,595,682,142,159,681,683,767,769,423,501,599,686,770,230,247,70,158,232,589,593,679,335,510,594,596,597,598,511,591,680,69,246,507,678,55,234,415,504,334,590,592,333,420,422,502,505,508,68,144,413,509,157,245,411,503,145,325,332,412,414,421,156,500,233,323,419,506,67,243,244,324,418,235,330,417,155,237,240,331,56,57,154,329,66,328,153,242,326,327,416,146,147,241,58,60,65,148,63,150,152,236,239,59,62,149,151,61,64,238]
private def checkedHints (e : Entry) (ok : maskAccepted hintsAlphabet allAPKeys e = true) : ProvedWord := checkedMaskHints hintsAlphabet allAPKeys e ok
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank0 : List ProvedWord := [
  checkedHints ⟨6226927551415, 11, 0x2bd537c650aee36e2fbbab5eb651edf79f2ce36ed54c2df2954577c36b56ade02ce288d38419284b81e6c1c63f5533e17405bf0970493e7125bf96e65be96ff5637753602dd74c52028b752dd854ddccdfd5801f4e94d4406571fb38b35a908a91fb4a2490432a32fd33dd20f99d2e426b8c4ce798062d45722b8b3ec76493223385be9d0c7b8e7c6aa67409f44c7fa9802aa9a703aaacbe23d69ec9616f9de57929d⟩ (by decide +kernel),
  checkedHints ⟨6226927553431, 11, 0x164bcfef58db8beeead7afdac058b47d92c2fd51d300c945d616f94abc36b566cc8fcc3cbeaddc9b33aceb62e0f5425c00638125be96e65bb0bf563768bb016eba6290145ba96ec2a6ee66feaca4cd49f18eabd30b3ec764e4d93223385be9d0c7b8e7c6aa67409f44c7fa9802aa9a703aaacbe23d69ec9616f9de57929d⟩ (by decide +kernel),
  checkedHints ⟨6226927553435, 12, 0x232bdbb27d57efd593e7378be517726a5543ef86d6afa7067431892dd85b6bf5466e3768bb153002ce079cb1d8564fd5e9b81602ddc9b058d89701a78f9470d4c647faa8b752dd8599bfab2933527c63aaf4c2cfb1d939364c88ce16fa7431ee39f1aa99d027d131fea600aaa69c0eaab2f88f5a7b2585be6daef2bcfb5⟩ (by decide +kernel),
  checkedHints ⟨6226927553437, 11, 0x8b14ddf45e10af9c9a9550fbe1b5ab0cb834b4a2ecd25bb2585faa3368bb016eba6290145ba96ec2a6ee66feaca4cd49f18eabd30b3ec764e4d93223385be9d0c7b8e7c6aa67409f44c7fa9802aa9a703aaacbe23d69ec9616f9de57929d⟩ (by decide +kernel),
  checkedHints ⟨6376521391195, 16, 0x20c5cc99adceb3e97300326e76c6b0b834ca9dff6cbb9ab69d96d80bbcc2d2f62766b51763367cf799bddbdd5db1d6c6fb2b9b6af613c477b89e6ff80bfc7cee4057b5184fdee679e6ff6d6bb557d59dcd6dc6e8ba6963fad157f44fe81fd99ed0fd8e6f37d2accbcd04d08b6bfad9b5aaa985b1aa359313aebeee7602ce6f157f737d51b0c942604ab1e6af2f97ec6d5fdcdf40feccf687ed8b8636160a2dc928d66e8254a834a8d002e6751ac9fcf15f46b67d9385c58d2884733b254688b6373ac4ee0dc177b7c1ba9f28b42b44b822fcc71cfcc596f6373ad5fd51b5ce62c1c6020af397267dedcb559c034b54e5c99f3a932039c0becfd8dded8444c80e738e0006d3fb37d8dceb57f40feccf687ec61bf280f2e8f3200adec6b0aaffd991634458498062b873800054f03ec6b0aa3697bdedb55a99856a802e3d8d6154b4a97e5a9054859ec68b74458056842c5f0fcdd1ce3d16bc810a638165bfe5ec6b0ac90a5d3ed48548e384b4c7f63d8d6488b0325d1c6280440c7b8f63401e5d1ce39449201080f08fb1ac961546e7589db6b1d5daed5b1d⟩ (by decide +kernel),
  checkedHints ⟨6384529464493, 13, 0x68b95d8faa069a8bb66caa7bfc81af386a80d6eec9c1b4d6a7bbc925d7eefad06cdac29a71f00d2398f9eae7665e0524ef353d69bd171d703316009a21ee0dc5ec0d13d24d4f6c3b0038cf4e31519039ae8ec904a0d5065a6486a2aff0718a144034839fa39c764c0b5beec6c5a163cbeb1b4c1c5b07f9e9a500fa7abfd38b2151ffa763f44b8997d58cec7e82d57fbe0cbcb631397163f33b2706ca2d7451f5a863b527d434b173a6290c763f5c7a3201256971a4a9116018f71f07f9e9f52252a973555948970b3d440a9f2ffa5e8b0114c682b9338445d20515f638b3b1fa1599b370392e89bea12ec6796712404338139c54f5a7b1fa00442640465ca222219e29781ee3dd9302924c776ad3581d⟩ (by decide +kernel),
  checkedHints ⟨7476033018971, 13, 0x40014d2f547b35a3367cd177bce3ffe0c1abdae3735b59de2ac731622c6fb9fdb9db6b17fd81f6a3d9639535d4084733d8dc48a405ceb836858cca298d9884cf1b59ec6e2592ebeee7606c702d6377b74bd854b25d3ed1d0bba7ec6b273a88b09300c570e70000a9e07d8da5ef7b71d6cfca707df38638a600f2e8e71ca249008407847d8d64e75c480b6d7875daed5⟩ (by decide +kernel),
  checkedHints ⟨7484041092269, 10, 0x27d6a4b0eea7b8eb735e6e66040858d6784d26f9c498eb4de8b03da84df249a9ed8763543b515fc1ac924a6ed46fead9b8c7ea539d8964d8dd2606959a649c58d28135ccec9c4e0d825cd49c6369e3f500afd4859f63b24022063dc72892402101e11ec9c4c24937c98ed35⟩ (by decide +kernel),
  checkedHints ⟨7498385009047, 12, 0x2dda3a02b8dba4c68492fd36d8959a5fe6ed0b0e81a8b3ba3d16895617147030703f2ea5b92612e565accda6ec8570d82c184473803c5e2984f0de6d65f7c3ddf6c4685342c84f0d9b6f8b2c812a343c8d296d0b1c526349342c3935229dd4898000e738fb1cb343a902960e31418a717c06ba39c71498d016aea18ed4800145722bec71481b1700b2e05c718e5124804203c23c52634930972b2d5baef5⟩ (by decide +kernel),
  checkedHints ⟨7498385009051, 13, 0x3bd367c97ffb57a53723d8afb38b7cfd0943ecdb6cdea2c95c29e6ed0b54c25585c51c921d01839254b7a464800e7e8f45b351106c6b2dff2e4914c25caeaf77acb599b363395faddf6fa7cb5fc5e8afb91eca6c00a6853cdb0943ec2eb2fbe1efe777db021287df0d9b6f8b2c812a343c8d296d0b1c526349342c3935229dd4898000e738fb1cb343a902960e31418a717c06ba39c71498d016aea18ed4800145722bec71481b1700b2e05c718e5124804203c23c52634930972b0bb2d77ab75⟩ (by decide +kernel),
  checkedHints ⟨7498385009053, 13, 0x45096ff244b6e8ae9f2df5cc7426dbff17b23d94df2ec57d9b4128dba1f3f42607497ea1f66db02dbdf9743fefaecd76256697f9bb42c3a06a2cee8f45a25585c51c0c1c0fcba96e4984c0eb95f9d99b4dd8f180cc29acdadd2da02dbb8a747d791d5c5b7714c24c6b95bed35dfaec029a14f36c250facbef87bbedfcec21287df0d9b6f8b2c812a343c8d296d0b1c526349342c3935229dd4898000e738fb1cb343a902960e31418a717c06ba39c71498d016aea18ed4800145722bec71481b1700b2e05c718e5124804203c23c52634930972b2d6075baef5⟩ (by decide +kernel),
  checkedHints ⟨7573191984871, 8, 0x4c1a3ef032f8a7080369ec935e8d5d0ee3ad9f94e0fbe70c714cf8d54ce813e898ff530055534e0755597c47ad3d93fd4f9⟩ (by decide +kernel),
  checkedHints ⟨7589298112231, 6, 0x4f3475b3f29c1f7ce18e299f1aa99d027d131fea600aaa69c0eaab2f88f5a7b24f9⟩ (by decide +kernel),
  checkedHints ⟨7745110915255, 12, 0x87b5096edd0d8466b6ed27351e5a9fd1f60584d3b3e1dea8e250e6f8058cadc3bbeb7784f27f9bedcdefaeefac3eebeec0b3ee84af588f7e379bd850d036aa7c9345f3da1b57faedb3ed802c7a4b76e86cfbb0118f37f12e00b2fa7c670d3c97f12bc60d2f1519fe2c4c8e2ba56eb1f99c937dbfcc0b02b38c67a4ff20001c1f3515caa35f7fe692d56fb6ddbc91c6669c7a490b3724fa7cbf4971efcf5db67db05a962e195125caae8fc9d260e98928b4d9aa9973167d73167fe92e8d9fcea99fd2e3e6a2dd9a1ec197d69c26441602a7b16f78be69e49fe686c27da955⟩ (by decide +kernel),
  checkedHints ⟨7805240457399, 12, 0x7a7cfbbe065ff430a93adecbfe9f75aad0d919adbb49cd4796a7f47d816134ecf877aa389439be01632b70eefadde13c9bedfe57afaeefacfbc6557ddb5ed0f702c0beef2f7f9ea60a4f2f6d7b095eb11efc6c39a0d2e094165d9b99e93cdb4367dd808c79bf89700597d3e33869e4bf895e306978a8cff16264715d2b758fcce49beda1ee058351b3f494176dd1354567350e6fe33d27f9e6d2ea16878e4976dbe4fb7c0d884a6a2b806d3cd7dff9a4f36b55bedb541661939bfb1c93920339d9f88f24b8f5db67db05a962e195125caae8fc9d260e98928b4d9aa9973167d73167fe92e8d9fcea99fd2e3e6a2dd9a1ec197d69c26441602a7b16f78be69e49fe686c27da955⟩ (by decide +kernel),
  checkedHints ⟨7812756650167, 12, 0x1cae081797be3623d92a946b7a92d5612ddba1b85119bf9b6ed27c9969b5ba0756ee3da1eddb7d3eceaed6f733da62e3733e8fb02cd6f032618e34e3228b099ae38d24a64aae3e0f598ba844beb78f6bab7cadc3bbc27f924df6e6f6faccaafbb43dc27f3dd9f009aa1b6bda4f2f60511efc6f37b00463cdfc4b802cbe9f19c34f25fc4af1834bc5467f8b13238ae95bac7e6724df6d0f702c35faa5fcf368125db6179bf924f36b55bedb76f2402d7d3811ced49d4cd04d11ce31dc7a49032af4b810572cc2ce49009a052f24b8f7e7aedb05a962e195125caae8fc9d260e98928b4d9aa9973167d73167fe92e8d9fcea99fd2e3e6a2dd9a1ec197d69c26441602a7b16f78be69e49fe686c27da955⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank1 : List ProvedWord := [
  checkedHints ⟨7813696174263, 14, 0x8e3d02df6c4dfebeec0b02eafaff0de1dbeec2797aedb006ee83fde9dbeef0ed0f702c8e71dfe5efef753bf8f4fbe38ee3dfc1edf6c3657dde9de5edf5e1d8486fabd7ed74a0d6f53bfd3a7dd6ab436ddb3a7e93fd5c33dfdef876119adbb49cd4796a7f47d816134ecf877aa389439be01632b70eefadde13c93eda9de9dbedf5d95590a23ba1b719efaafd19255eaaddbe3edc77c36b574a3ea24dd6df6c33abad24b76d2467725f24dd6a4f467bc3bfdec0118f37f12e00b2fa7c670d3c97f12bc60d2f1519fe2c4c8e2ba56eb1f99c937db43dc0b00331f69279b4092edb0bcc7da49e6d6ab7db6ede4816a58b86544972aba39f6f27498499a9066ae3b8f444965fa96c7082e00f71efcf5db60e98928b4d9aa9973167d73167fe92e8d9fcea99fd2e3e6a2dd9a1ec197d69c26441602a7b16f78be69e7da49a1b09a9de9dbeb9bd⟩ (by decide +kernel),
  checkedHints ⟨7820739679975, 11, 0x20f2feda1d0328afbf6da4d62aeaef5ad97607bd51b6eed3778bbe52c6292480369e0bd66db1ee1ac99119c2df4e863dc7039725c0a67079d97ce3f472892402101e11fc964d0eff6f7693569d⟩ (by decide +kernel),
  checkedHints ⟨7940998698055, 11, 0x81f99974f7bddaddda8da6ef1760005dabac93ded0e86efd777d715ac7c44f6db8c7a2bd15f67bd963e22a9952c7c85154cadb6eaef0b80013999f94bc737b36d8f70d64c88ce16fa7431ee39f1aa99d027d131fea600aaa69c0eaab2f88f5a7b26875974a6f76935⟩ (by decide +kernel),
  checkedHints ⟨7945802024491, 7, 0x1a509f0058e4951702c3a8ccd062ff47e4e933737a7f3a79397c06cbfa5c005a7002a7bc5f34f24c2485⟩ (by decide +kernel),
  checkedHints ⟨7951070167991, 10, 0xaf7a5f04ab036bcdc77c361968ab07de35869812d26008cfeba49e9b81665756614db74010e5b8a693ebb29046638e29a4c0d8b8059702e38c72892402101e11e292488d84c2ead501d⟩ (by decide +kernel),
  checkedHints ⟨7951070170007, 11, 0x2049067bc3bd9dd4ec47095606dc77c36bcc96e5efc2767bbab5eb0cb45583ef1ac34c0969300467f5d24f4dc0b32bab30a6dba00872dc5349f5d9482331c714d2606c5c02cb8171c639449201080f08f1492446c26177daad501d⟩ (by decide +kernel),
  checkedHints ⟨7951136897255, 9, 0x2001de2dbbc278755b6577ebbbeb09dfe8524f49233de1dd4ed57ea69f3576855aadab6d5af8b00d1c12808d235cceb1c9322c220299d62e131a99c62c0d1c7e8e6e6f4fe74f272f80d97f4b800b4e0054f78be69e4984b8dfde955⟩ (by decide +kernel),
  checkedHints ⟨7951136897479, 11, 0x80016dde45e1d56abd6577ebb11bbeb94e0f0dfe1ed792e5eadaf737ecf84ffaafa25fb8abef855aadab6d5adc6e5364a25511f4b185bf24dd6a103c927a49bad19ef0ec34c09411a58e49e9b91611014ceb17098d4ce316068e3f473737a7f3a79397c06cbfa5c005a7002a7bc5f34f24c26a77277da955⟩ (by decide +kernel),
  checkedHints ⟨7951137126583, 11, 0x4a3fda3efaeefaca7c0260058e49a9dbed5aa55645c0ba3fc0049fded0deaa05f6a9da4f554abc36b5675012aa76fab5529ee8feefb69d012927a556eb41aaa7caa85589332bad49e8cf6a7600d1edba250e6f8058cadc3bbd27d777d60c58631d1ce3d266e6f4fe74f272f80d97f4b800b4e0054f78be69e492abfbda1bd3b09⟩ (by decide +kernel),
  checkedHints ⟨8025788832859, 12, 0x1aed7b7cbbc41741700d5b58eb8914ef6bb519b45d9f3dee0aedceb06157b706acedc6c0136c7004dc57c4bafbdede6fba5ecdaae90a2e8e09447d87d57554766ae7592cddc2fce420022b71cbeb381b4097248d1cceb1ee745389ceb83600e6a8f79ac2ca44571f9a2a5e9f22b7d6764e25d7ddcece9ecf9b1e97bded8089b62e01339c6e907b4457d8e2cec9ceac2fa40a6b8a1f1b69c07cd2978e6fa5ef7b71d6cfca707df38638a67c6aa67409f44c7fa9802aa9a703aaacbe23d69ec9ceb898eb6d5daed5⟩ (by decide +kernel),
  checkedHints ⟨8033796906157, 9, 0x3030624c75a6f45c75821043d84e2f7da05f89e98ec29383702c12e6a4224d1e9338c6d3c7ea015fa90b3ec724b25a41198e3b2693008818f71ca249008407847b24938984b0ed35⟩ (by decide +kernel),
  checkedHints ⟨8033927698151, 9, 0x29086f89d1958aad3b65deb6c05b717d88f653b0021c01a21f3b59b40e80052fced66d05ec3593223385be9d0c7b8e7c6aa67409f44c7fa9802aa9a703aaacbe23d69ec921be3485⟩ (by decide +kernel),
  checkedHints ⟨8147039753959, 8, 0x21492a8aa657577adb291320da1a387380027333f2978e6fe4b36c3593223385be9d0c7b8e072e4b814ce0f3b2f9c7e8e5124804203c23f92c9a1d65d⟩ (by decide +kernel),
  checkedHints ⟨8147039785655, 10, 0x2192d6d39eb7769bb6ebfabd6e290951958ababbd6d9b9dc5a47ca20c60339e39ee3c3593223385be9d0c7b8ecdb92c2d32f9912641b43470e738e072e4b814ce0f3b2f9c7e8f0d4389e6fa7418d4c967e23d69e5124804203c23e1af259307d7de935⟩ (by decide +kernel),
  checkedHints ⟨8147238983367, 13, 0x125b85b717d88f653be5f6bd6059d6d68f59b7575933641a3dc4eaea36dcfbd1dcb6e86d7bab3e0c613862fe263aff50785ddf8ebfd592657577adb65df283aab88bdde9fc4c568d211d2e76260389777f59c63dc7bcdcca1d5002cf74eadd7cc0547e4c6e80747d64eabaa068fd1ff34e4e25930d526ee304cbcb719f60073818d6d3f931bacdac3dd0ee1ac00018f2ce94d440307623484bae3f4774c2f7b62000c7b8f83966b523e6d89d57d496f8b3f968bde2ee9318bba1ecd9be065bec716756e8458025b1da39c6369e3f500afd4859f63f26375921971255ef005892e5aae3da5c690c694be94e340c618e5101d2e6745ddd2f965ce4c5de8e718f71f07039725e4b6f092fb48a67c9074644991970739c7e8e05de9a7000ae0796e65b9449201080f08f8dde4b2713fd63ad36a4ef8d⟩ (by decide +kernel),
  checkedHints ⟨8147239012039, 13, 0x10a6d96e16dc5f623d94ef97daf58248d1eb36eaeb261fd63766c8347b89d5d19d46db9f7a3b96dd0d87f78637f58ea657577adbb4d73ccda33ed87ba1d822fd49bb9d990bbbe94e47cbed49a9d8be5dd263c5be5dd24cd9d4580cb7d2dc59d5bad236325be3494449796875549712431a39c63a495af2e92e21c092dccb7d2df131d7fad36c6ece56c8ccbad18964ff5a6d49bb9df29693b73c062c3f7e324caeaee9b7adb1a45c764dea72fbd5ed697e99c00e7031ada7f254fd66d61ee87627616fd440e8e25c59ad48458025b1da39c6369e3f500afd4859f63f25924c88ce16fa7431ee381cb92e053383cecbe71fa39449201080f08fe4b2713fd59763a8cea4ef8d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank2 : List ProvedWord := [
  checkedHints ⟨8147239015623, 13, 0x20b48bd0c2e45eeae8b6e2fb11ef97daf581fde18d1d7faa4e995d5deb6c630cda33ed87ba1dc3587492f8c8dba3db9f72dba1b2132b77133931a5ba2fdb9d990bbbe94e47cbed49a9d8be5dd263c5be5dd24cd9d4580cb7d2dc59d5bad236325be3494449796875549712431a39c63a495af2e92e21c092dccb7d2df131d5277fad36c6eca1ed5d64c035f587b287b47b89d5d46db9f72dba1b71f813862fff51931d4caeaef5b6cbbe500d200031ee3de6e65ba80a8fc90073347fcd0359f938964c35b9ddc60039c0c6b69fc966d61ee8770d627616fd440e8e25c59ad48458025b1da39c6369e3f500afd4859f63f25924c88ce16fa7431ee381cb92e053383cecbe71fa39449201080f08fe4b2713fd63ad36a4e8cef8d⟩ (by decide +kernel),
  checkedHints ⟨8147239016071, 14, 0x40e572fb4db33ea6edbbb6eb51bfab25b85b717d88f653be5f6bd62490bb47acdac987f58dda75b2313aba33a8db73ef4772dba1b00637f58ea657577adb0630cdb1d467db0f743b86b045fa93773b321777d29c8f97da9353b17cbba4c78b7cbba499b3a8b0196fa5b8b3ab75a46c64b7c6928892f2d0eaa92e248634738c7492b5e5d25c438125b996fa5be263aff5a6d8ddf28d919975a312c986b4da93773b064e3ed0ec631b9d8966d3d37f564995d5deb6ee3001ce0635b4fe4b36b0f743b86b13b0b7ea2074712e2cd6a422c012d8ed1ce31b4f1fa8057ea42cfb1f92c92644670b7d3a18f71c0e5c970299c1e765f38fd1ca249008407847f259389feb4db1d4675277c6935⟩ (by decide +kernel),
  checkedHints ⟨8153134807223, 10, 0x1001a9f768fecb9035426939d6869b5faeefad080e670399c932bd802c724e75a1b22e05e8f8d8da3d06a4afb47a4afb47a0d5aad1fdad4035533834839fa3caf60c58631d1ce3e75a4cece08e80094be23f69f2bd9b9bd3f9d3c9cbe0365fd2e002d380153de2f9a7e7524d0d84955⟩ (by decide +kernel),
  checkedHints ⟨8169088375981, 9, 0x9284f8136e25a6f45c7580099938926dc1b91702c28a2bf83dbee97449f6a6a41f56c7a4b249b726c69046638ec9beed2600440c7b8f83d0a249008407847936b24938984d35⟩ (by decide +kernel),
  checkedHints ⟨8169219167975, 8, 0x102e82c318aa886b24cac5569deb6c18c34e16102f73b59326832531d043cfa9f026390f9da1c9537d383a6008678a5f9da0bd66d2644670b7d3a18f71cf8d54ce813e898ff530055534e0755597c47ad3d9243485⟩ (by decide +kernel),
  checkedHints ⟨9582948058039, 13, 0x2036ae59be1ad78407606f0fb7ab5e7c375bfab7f6743146962ee4068593affeebe5717f0aaa77f4c942ed0a13497ac2123a17405006c6b2375360534c38d7841a770c2ecefe859d0ba034b8405d5d61a142692f46b7676abb6c942ce394ad323fffdcfe734d9a8552ac2ebbd5deb5e3598903e4568d20318d2c8ea16f37328264211f872f536136798398e3e8ce23e851624b9163738870a29c7f59c72f42c8d6169bd167971e5dc323ee96d4d84d9521a462c30b1a546484d749d54670281962afc872cda15290589c59a90e6b0766e9a5320b3e494098b15f5cb8d209d51f74b800e972cb99d0d282d1cf71c63e0f42f0c8d04c03d3996ad4298164d9cd1c38b2f7792dfcb7e1a9b91b3250943933d38f2169e9c12a33854e7e738190164e7f99324195273ce5c99c30b91fe4b85558ce6c98b615f99d63f082a6ea692817485bee9784ab9c175316e5d4015e6390e6499a38a530b3ff1bd2e0001c0052f88f9a7f0d0a135840585d01d06d⟩ (by decide +kernel),
  checkedHints ⟨11941525597415, 9, 0x155fcabfb0b28d2e7a766db3eb0af99f12b85bcb1d84894551b26bc2c4d2c46a8a923571f0734a2e7352099ae398d5140190173992e19531f2679cbee7cc8dc5f4ecdfbc91314cfe9882ee67c2bac700028ae457d8e5124804203c23cc6a8ac37cbd5⟩ (by decide +kernel),
  checkedHints ⟨11941525597421, 8, 0x70ba5d4966f8b86918d51462e16269623545491ab8f839a51739a904cd71cc6a8afc803d3a3219258e096e9f2f80d0d1cc6a8b49803202e7325c32a63e4cf397dcf991b8be9d9bf79226299fd3105dccf85758e000515c8afb1ca24900840784798d515f961⟩ (by decide +kernel),
  checkedHints ⟨11941544259011, 11, 0x418b83f373741310d233a8df8ad69b6975517d378361f18b9115dbbe9d9f59b6c0f1f58efc546ad707c626b36d0ec86e37f8a56344637f7c0f3be2a36c6c5575dad6c2ba0b6756354688b31b290617747a2d7909454fa19cfcc702cb7fcbd8d89b3a54946475125a3e0073f4738e6e6f4fe74f272f80d97f4b800b4e0054f78be69f63546fc6c74bab8eb35⟩ (by decide +kernel),
  checkedHints ⟨12158448920813, 13, 0x40e6f1ddf25fa2bb43efa77858fce66ed16f260c5c8ced362970b74b2e119d85b5fde6e8b416732f8b7418b8e3b0b45a6d5480a8ed345ba0a9bf2e25125f54df9769ac2f26053ea7bd99d4dddaed8780669be0983aaf24b991e8aed0fbe9d8726c4a529295888d3c9a6b52c2f330e78b7c19360ed3792cdd34a64812f2602d6c769ba90716163ec7d140058faced363c8272f79963e8ac2d24526666a4530aafcd0ba859f452cde4c0f36652635d431da6b5375acf8054859f63e8a29a4e660fcec1c6281662efcd0e2eb2f9c7d1453c986c64a863e650362e0165c0b8e31da682c6d67d165124804203c23da68a692c2c0ac3a7d7f98ed⟩ (by decide +kernel),
  checkedHints ⟨12203286968503, 13, 0x4d1c23dfe77dbaba37c3aad2447a5cf0db8ed6ae87a6fefc1ff7d7c42cb7fd346daf5ab57ac47bf6b3089ab2ba05e1a4f4fbf18f2cae86be923f4984f0ff3add66aea3ab8848b9cb747d000e6758f02e8b00656e457968058d95b8777f8c2793c27db957d7635472746d0f6edb3edb8f60d4b376365a3f02966d260cae96aa8b0e768dba5190cca06b3de68001b1d63d47d1bc2070e65a244d15956f81b1f59f86f3773167c021ee901a90a552167d8fc3a3605e4ff236693f094012a321951acfc923a1aa929cff33f2746f0d0f702db3fa7c2ae5a88ade93abee480e3f260673b3f11f49d1aedb3ed8085892f490021f92394ace0ab832a967c6706690afacfc9e10b4d92e8fc3c9bc767d5243e754c708900ad447cd3f8693a37f984fc6faf8de9d⟩ (by decide +kernel),
  checkedHints ⟨12340727920823, 11, 0x4c9797cb9215c52bdf6eb3549eabc37d3b0e6cfd2456a9195ff3277f44c1b527f873aeb741ced1f657b3e40f3d07fe9ec31ff8e7584f0e55f5d8b40733b3740d35470399f26bcf657b22ea20399c12a3200b1f26f0e7591702daa294b4c2f3d95ec1a90a238e59a41663ed4854b63b0d273ae4df2539f0299c28839fa3caf79d61d326ea462c0d50d74738fc2f3d00c28e7b8f2bdcc830ae3f0e7579010f2bd83340054f03c000fcebc2c349f8c26faad5⟩ (by decide +kernel),
  checkedHints ⟨12342797908151, 15, 0x1e5f7d7f97daf7d17a5bfb5eb11efc6c6239eafe2b87fe4edbbe92f2302ffc095fd93792e3a16db8fbe2ba6bb15613ad6b5b83edb3785d1df940e8feb5bdfe926dfe7cbb940e8efbc5ffaae1fef86c576e3b295a3e86b74058c0756f93793028b5cabc26bbf5ddf59a4977d2b98be00733e8d04a8c812ef08b591702cccd85dc227f667b3df61750497a485e7043f24728617726f3421a359f93937845ae8d992ea438bba3969b25d1f26f09efbe4c19525196e742578b9bef451f000af31c8799ec9a044bb307d0479525066c5f84a54898e43bd38b5031351fda88afb1e67b0f3805a70009a0a9fb4f8678448056a23e69e2d726f0d24976121d7a771afb5⟩ (by decide +kernel),
  checkedHints ⟨12342799999415, 12, 0x40e7e387aaad6e1fef86c577d3b0edade13e07b44ffde18172a9aefd760748cd4f8b363e233b0d245af4dc0b6a830b082be4385d443ccf7929482a6b8f33d9efb263d97c0038f71f0708e869022c031ee3e0fc916bc375217b039a647ceff84f7df2607180af33dd1499f0192e0015e638b5000369f0cf99ec00f4d950a5e078b5e1a4b0c243aeb571d⟩ (by decide +kernel),
  checkedHints ⟨12449560133937, 9, 0x33dc07e68173d40665c72f49c4e8b8ebd4c0f9ba38555b1e93c389874c9ba918b035435d1ce3f0bc767d5243e754c708900ad447cd3f8693f19ed0ed⟩ (by decide +kernel),
  checkedHints ⟨12453838390331, 11, 0xc6f36bf957082b54984a95d6b2160396e8fb1d44bfc2047584e55fdfb0dd9aec5ce00b9ea0332e397a4adfec0ba2e3ae37d1bec975207478decb4d92e8fe3bc3c981c602bc6f6f1d9f5490f9d531fc74000da7c33e37b08900ad447cd3fc778693099ed36babd⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank3 : List ProvedWord := [
  checkedHints ⟨12453855102823, 9, 0x807e68173d40665c72f49c4e8b8ebd4c0f9ba38555b1e93c389874c9ba918b035435d1ce3f0bc767d5243e754c708900ad447cd3f8693f19ed0ed⟩ (by decide +kernel),
  checkedHints ⟨12453855102830, 10, 0x136daef85af5272acaec46c3b639a8bb2df0e818d31f24a9973596ff979ed4dddaec3f340b9ea0332e397a4e8b8eb0e99375231606a86ba39c7e178ecfaa487cea98e112015a88f9a7f0d267b74fd36abbd⟩ (by decide +kernel),
  checkedHints ⟨12453855106862, 10, 0x26dd17c3bf0f9a7f475caa2361db1cc70a3f2d797e8b401bf2fd96f499ed4dde2ec3f340b9ea0332e397a4e8b8eb0e99375231606a86ba39c7e178ecfaa487cea98e112015a88f9a7f0d267b74fd36abbd⟩ (by decide +kernel),
  checkedHints ⟨12453855106870, 11, 0x746e2034fde1caa2366bb0edfc8213527e33db3369bbc5d81f9a05cf5019971cbd2713a2e3af5303e6e8e1556c7a4f0e261d326ea462c0d50d74738fc2f1d9f5490f9d531c22402b511f34fe1a4fc67b74fd36afbd⟩ (by decide +kernel),
  checkedHints ⟨12453855106874, 10, 0x262f0597097ce1a4cf6ccde2ec3f340b9ea0332e397a4e8b8eb0e99375231606a86ba39c7e178ecfaa487cea98e112015a88f9a7f0d267b74fd36afbd⟩ (by decide +kernel),
  checkedHints ⟨12542301705959, 6, 0x5aa0ba8874a423a1a408b00c7b8f83f0d1499f0192e0015e63801e9b2a14bc0fe161⟩ (by decide +kernel),
  checkedHints ⟨12544415635175, 8, 0x119f7d366f9d570fb15db5417510e948474348116018f71f07e1a2933e0325c002bcc7003d365429781fc2c20db7bd⟩ (by decide +kernel),
  checkedHints ⟨12581804947213, 11, 0x2a233be1b2cca4bbcae39a1b3714dced553931598974535575ba52fe00ba97edb7402ca2f24f9caa1bbf5d973dcad2d91f43922919d9cecf9f26e7261914a187e179b9940b682bfc9615451492eee76748a2a5f2cd6a4a9297c0336c7167022552167d8f228a4c6da4095d839a50030aeb1c52a2c0c974718a072e4b814ce0f3b2f9c7e8e290362e0165c0b8e31ca2490084078478a79322b0b3db5543ab0d⟩ (by decide +kernel),
  checkedHints ⟨12588609733559, 6, 0x1d4c0f9ba38555b1e93c389874c9ba918b035435d1ce3f0bc767d5243e754c708900ad447cd3f8693f1⟩ (by decide +kernel),
  checkedHints ⟨12589663101877, 12, 0x4a7befeff6600acc51df9814e30165d83bf302a969b1c2be92cbfd4949fde6e82b47e5e9302b0e8eccdb75c9fe0ecc6be806d3cc6c0a8da53df0f6ddbbed832588a99a901ea9845bf85718e634f7d88d02358398d7e64fe9a51093a1671280b37500515f63ac73698b8594c70163a3398d3df792a95162130b1f638f209cbde658e635f993fac27170c53df7c98b55c4021c018e94d466374f9b10888a844ae38c76a4192b359d6758ce7434944089d2e674058b2e2e7614738c7b8e635f91685aa93473df749f261f19e41c5c92da508b22514c823a6d4d4cf749662a5098b2e0d9c02cf45722bec7c6b1adce6cd0495253ce5a703ce002a781e11e635f9618174749ae35⟩ (by decide +kernel),
  checkedHints ⟨12590711018043, 7, 0x384330b7d4aeb58416359e1373bd16f51c322de3b3ea921f3aa638515c70003c53c3098ebabd⟩ (by decide +kernel),
  checkedHints ⟨12590849502487, 13, 0x8011d43b7badf6a8b84e0580775cab7da2366bb36b08b8018afa3dc16a4a6600cfdf47a8db89e6d6eddf6fa4152d8f4999ecc6f26c03080af71c08ba638c506ac20af816e3486aa670082e73ec570e7e8fc21d326ea462c0d50d74738fc3dd4105e2e6fbd147c002bcc733f5e3b3ea921f3aa63f75a200967c67000acd297ed3ccfd08900ad447cd3fbaf0d27132d63a876b35⟩ (by decide +kernel),
  checkedHints ⟨12692913232035, 10, 0x8001684fc7dbbd5435af2f88b1dd00cab86934288bd54b9f1f7c360e607374f825464d370ff342e0580d4eb073e179c43f26e9bce0af8717747d165311633aa8fa2f2787f91179296ccbecd68bc90fa7cbfa2f27e7aedb3ed87599bf3862f5349bc767cd8c10998b764b814d4573c702bcc7e4ed45a6c9747d16930ab8f3b2a96701accc857d6708900ad447cd3f45e4f0ff3f184ad5⟩ (by decide +kernel),
  checkedHints ⟨12700367562930, 9, 0x1623e5c5d2d7c60599b26b046aa3d0b01da059f63c0a22f8b828963b0d0b04cd71ca249008407847b0c0bf1be7da9f5⟩ (by decide +kernel),
  checkedHints ⟨12752975669427, 13, 0x9f211eff3f902f972e3be1be9df2f3edf5eb11efc6edb8abf159c7d83ed6b66d0951c2cdda160d9dc9ba43328b1b9379a1c5dd1c8b19d547e4e8de1817f9d6a22c292bf7cb6ee18ab0983ed6b6528d1bc343dc0ba16d9fd3e1572d4456f49d5f724071f930339d9f88fa4e8d76d9f6c042c497a48010fc91ca567055c1954b3e338334857d67e4f085a6c9747e1e4de3b3ea921f3aa638448056a23e69fc349d1bfcc275afc7daad5⟩ (by decide +kernel),
  checkedHints ⟨12752980912311, 9, 0x87cb8ba5af8c0b3364d608d547a1603b40b3ec781445f170512c761a16099ae39449201080f08f61817e37cfb571d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank4 : List ProvedWord := [
  checkedHints ⟨12753042774199, 12, 0x9f6d5be635d57f9840dd54452e5c77c3614a11f4011693a378687ba1702cda06cee4dd2199458dc9bcd0e2ee8e458ceaa3f2746f0ff222db3fa7c2ae5a88ade93abee480e3f260673b3f11f49d1aedb3ed8085892f490021f92394ace0ab832a967c6706690afacfc9e10b4d92e8fc3c9bc767d5243e754c708900ad447cd3f8693a37f9f8c256afb5⟩ (by decide +kernel),
  checkedHints ⟨12753042782390, 15, 0x30349fead47c3affd4288a5c88f6f7f7c36e3be9dd9ff7cabbd9d447b8bb99bbe7a7ec3ee3eee5ec243ee3eee5ed0b83d5eb11efc6f9a02a39a61160fecefb95ec29423e8022d2746f0e75a1ee85c0b22e0292266a63ad8ee3d83fb3bee57b3681b3b93748665163726f3438bba391633aa8fc9d1bc3fce751160115beafa7db20b81aa59c8bb59ff9d1b00038c73f39bf69e7db3b3823a00252f88fda7ff307f677dcaf6d9fd3e1572d4456f49d5f724071f930339d9f88fa4e8d76d9f6c042c497a48010fc91ca567055c1954b3e338334857d67e4f085a6c9747e1e4de3b3ea921f3aa638448056a23e69fc349d1bfce75f8c27dac76ad5⟩ (by decide +kernel),
  checkedHints ⟨12753044865463, 10, 0x8069b5aad55ebd3742e058d5e0f7ed7a23df8d830ad5f0dbd58441c5dd1c8b19d547e4f088b99034ae38615c7e4f0e49e40438001fc34961f8eb571d5eb09⟩ (by decide +kernel),
  checkedHints ⟨12760558966967, 11, 0x131aeaa103755114b9f1f6e3be1b0d370d0f742e0581f3dd1aedb71ec1b3b937485e6e8b0e2ee8e458ceaa3f2746f0ff222ca56afba2c038f499d4cd04d11ce31f93a34357dd1792026814be93a37e7aedbccc055c0954b3e33c35acfc9d16169b25d1f879378ecfaa487cea98e112015a88f9a7f0d2746ff3f184ad5⟩ (by decide +kernel),
  checkedHints ⟨12765865814199, 11, 0x835760f447b5eb7ed9f2e3fabbed2a46aa7d8705a16957af85bbebca3ff1e3fdebf8b7c5ba0051fd7bf152d0fcbc5c2dd11692002b7e3fa21275f97c17e2c3029359cd0b1d77d823551f05116ed1cd0b1d8705f170512c7615df7e342c768018e51ea4ed00457167f5e80ed02cfb1f05117c981335c7c14389e6fa7418d4c967e23d69e5124804203c23f0561f8c0b7cf8d71d⟩ (by decide +kernel),
  checkedHints ⟨12766063922035, 11, 0x875cbe83fd0a24656409519a9f18693c3afdb43df4dc0ba5008a35aabbb9eff7b01ab437d6190d6bdffa42941bedaf797b83d6ae0b37c437d618d5dcbde18499394fefdaf7e21bee0f71b48b366ba462c8941a5f4fb26a73a0cc5924be2cf51f87aff622e659218a0c800e738fc27db0e99375231606a86ba39c7e153fa034e125218571c30ae39f6f0805c754c779010e7da105c01e00079f6f0b0d27e2fdbc3b09⟩ (by decide +kernel),
  checkedHints ⟨12769031914423, 9, 0x10df5671a63c7ca4d38ee7f96d03aae24b95abe1be6e8efcdfa9510262947ea3f0c75a1a22f131ea2dfbc32901498ea5dbcdb2dbfcf32f81acfc2d369361d326ea462c0d50d74738fc2f1d9f5490f9d531c22402b511f34fe1a4c75a1bf171d⟩ (by decide +kernel),
  checkedHints ⟨12769033749431, 10, 0x7e4b6ffcbaa82fb71dad5f0d86745bd09dd4a881314a3f51f8705a1a22f13e2e03aa8ce05032c55f90e94bce8ff540744c721d87058e8b30171c6384ec13a030a39c63dc7c14002eecde13b12404d3814273e297fa5f82b0f0d0df8bd5⟩ (by decide +kernel),
  checkedHints ⟨12769035190967, 7, 0xdd405cb8ef86c0362e0165c0b8e31ca2490084078478a4055abf1⟩ (by decide +kernel),
  checkedHints ⟨12769035191015, 9, 0x1ba864c0a7d7f69bd84eca4195497cc2239c63dc70362e0165c0b8e31ddb400885b4717002a781e5124804203c23ddb4538280bf1⟩ (by decide +kernel),
  checkedHints ⟨12769058928986, 12, 0x806f3c2d3d99bc5dc4de9fbe1f13e4be2cde3e084bcd00bddce467c4b0b4f7a6e136292f7c0c4b0a4f5a7be1d82fba5b136a05edd26260d7b87f4ce80671aa6a0cbe4ce19d6c71676df78445875519c0a0658abf21d2904e80c28e718f71f85b7d8c5ba906888d7be3d79d1fea80e898e4382f41a3443e6e8e6bd00099c19c20b803cd7a24809a70284e7c52ff4bfc7bf0b0e2477acd7798ed⟩ (by decide +kernel),
  checkedHints ⟨13431239017397, 12, 0x4930f84ee609bfc21bb0eb11b6e61382748ee14ab0360dbe1b69c8d4cb5a0ece98ed34268c5ea70ad37c0c936734769ac992d91b0cca019b07d15862cbf35a6c01ae4be498b6554ce316068e3f47d1592137851a2a86900d310f235290d634bf9941335c7d16a6f0b260634c9704221c72bc8212959c4c721da6c8d284e7f45a9b91b0b658feb3b4d800716da7c33f4509bc2c2495e4aaeb5⟩ (by decide +kernel),
  checkedHints ⟨13449423594421, 13, 0x213a47e56f857d921754cd649968cde1a408b22fd91f74b59ffea2e22de5f99ba2b278426e27dd4d9cefa70b512f717d05a20964bc039526cc2d45846a8ba7ce3cc799a4ba317a910a23efeb234993f9ba2d26c1a2000c7c1cd2b37607492e8e74a5c165c71ee3e0fd34b2ebbbe7101ae9a15a6c8038fd1cf68038fd1fa6d168750f945b0a8c59a116f9c7e8e0b55a5c16be35338c5aa116f9c7e8fd3666b249778446aeefe0b5314bbf3457c021f19c974692b30e525d9154b7d2b85bc3134c1754e602bcc721d26a526952df9aa26e62dcca5e177eb1d86cf816a5be46602e38c7c1cd2829a2be577b7382cb819ce31ee3f4d25de10644be00d797c8799bad017521015c8799a39526c11a84af48548872248531c5bbf9454d49519bc822c3a5e12d478f80c972ea00af31c8799a4bb058e699ad6799ba2d26f0b01e6030aeb1ecb7fa82be0b4015bd96fd3432899f0099e72e1e6f8d85758e007a6ca852f03fa6ccd25de1649267a8cee35⟩ (by decide +kernel),
  checkedHints ⟨13650570708711, 8, 0x225430ff58dd84d8006d3d26b368d5d0ec1cc15fcca05c7d15930a6b59f459449201080f08f49ac3fd4f9⟩ (by decide +kernel),
  checkedHints ⟨13658775099047, 7, 0x454ccbd91bdabb4c01730835aa3dcc830ae3f0bc80870003f8587db4a6d55⟩ (by decide +kernel),
  checkedHints ⟨13837188661687, 12, 0xe33654ac704937f33faf57d6bafabf72bffc0083f54fe8aedf29bf743df6f60e9a47dcabea61a14fccc3555caccda6ee26d6461642a14cb58b1ede97e4b963c8fa0183e968557d525bb0d0bc35361094631c998412a3339c64868ec27501e658ec249e1325d4864b070068e3b0f0cc830ae3f0bc80870003f85849342d5506dbe7f985d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank5 : List ProvedWord := [
  checkedHints ⟨14079514313315, 10, 0x203613dfa153bb3ab9adb8d804b47c82edb506dd1693607ce97eda8b6dd581a5a5de0e1a15841b646c26ae106da164c830ae3f0bc80870003f858606db53e41740559d⟩ (by decide +kernel),
  checkedHints ⟨14168654890811, 9, 0x429f9856b707de3581b45bdd2d8dd8163529c9050d9f38e09d00c7b8f634b7a97fa0cba9c8b9be050d9f38f1ba3163a07392a18fa5a099ae3c6ed8dc141a0032dec6a5fec6ec8bb25d4989a88e396f401e5d1ce3e0af22888728800da7c33cb7a5124804203c23f05b1a3358485⟩ (by decide +kernel),
  checkedHints ⟨14176292587323, 10, 0x40034b7b6aed617d8cdc8dd55805b018fa3469442399d8737d76b836013d9add95b8d8266b8f4bd800054f03f7b65124804203c23f3ab0bb5b6a7cef5⟩ (by decide +kernel),
  checkedHints ⟨14184211433275, 8, 0x6cb005de34b7b6aed646c66cc063e8d1a5108e6761c1b04cd71ca249008407847b0db576a7cef5⟩ (by decide +kernel),
  checkedHints ⟨14184681522035, 11, 0x2311d581bc3ec1b62bb7ab60bbbf13800bbd6d74b79a2aa3cb7a1586f90eaa3a8d646c00be4daa8ea35c1ba16b3ecaf836609ed959d5a358099ae39449201080f08f6151d59d0eb7cdb53e579⟩ (by decide +kernel),
  checkedHints ⟨14208530929211, 9, 0x10d2db6a47d8537ee46f6ac00ccbf0ae69edfe706e45bd5f451f292b4857e1a5f69364c830ae3f0bc80870003f8585e767b6dad55⟩ (by decide +kernel),
  checkedHints ⟨14208530929267, 9, 0x10d2db6a47d8537ee46f6ac00ccbf0ae69edfe706e45bd5f451f292b4857e1a5f6936ad4c830ae3f0bc80870003f8585e767b6dad55⟩ (by decide +kernel),
  checkedHints ⟨14212345528883, 12, 0x832927d5ff1d6e6ead4dc8def33e6195c92313015b8777f8fefd810973c7416e88b062e84be1610a5bf9fa35097de047fea52dfc77e2dcdd599bfab2a415f7ed1162664a48f87772badaf69cb764dd5f8fefd9b5805d431da92d301b1c59ca95d42cfe3ac97ed11625c636936eeac24d094cbf71c1335c7f3f4022063dc7f1d84c058098e438001b4f867f9fa5124804203c23fc7592fdbf16e6f919d⟩ (by decide +kernel),
  checkedHints ⟨14212362576797, 7, 0x20b517295786d798a5c9d4cde17e6840596fc3336f1d9f5490f9d531c22402b511f34fe189a49e9d⟩ (by decide +kernel),
  checkedHints ⟨14402310224055, 13, 0x1965af2a7dfcbef03fbc47f8f97daf7fceaca7dff898fb83ed6b61e6e9f7e30f37f3add04242d1f5630e77c787877f9cabad57afaeefaea1d3e899ab7f980cf8e5ec1f7e36bd5eb11efc6c67c5b71278fc0bfbd71f4254252dbbf7a654357f127f7bc3f131f707dad6c944a23a3f98146b6eb672d1fa276e87fe375b43e0badf88d68cf7876d51c9a1ecfb6e3dbb6fb3074d4b37654b84b37931aa1ceba519000363ac7a8fc3b98b3e010f7480d4852a90b3ec7e181493fc84b471f930339d9f88f24d0f6edb3ed8c98be025531c12a32b206499be9c0c670163f33927841ab2a2aba3f0f26f1d9f5490f9d531c22402b511f34fe124c0bfcfc7f7bad7da955⟩ (by decide +kernel),
  checkedHints ⟨14404449319095, 14, 0x405ade4def7fbdf0ec297e25bfad435aeb76dba63337adbb75297ef3826307778178793ad72a8b581ebafdfaecd777d623f01c37bd24ccf6253cb6c895f9254c9fcfe1abfa47493c3fbd71f40e1e4cf7d809540b2bf4e191d24def4ca98fb83ed6b65bffd49b3afe49375a52024dd68cf6f7b81eff7b3331a349287f61abef4a3a24e8d81667b49012746c0b1f31c9d5f40b37c602932a5ef1792746a1fd71ebb6f0fd9f6c1cc5d7e6fc0a317a9e936634f9ac34fe44eccd2e8fccecdd2a52948d367e786fc92e3480688afdb3d338c867e6f9f180e738fd1e05e13df7c99998d1bc333d8b5c8ec5a0569d2e00e97d1a95b094d68d2800f4face3979a8afe358c54f9a506a9042447f99e63e8d4652492d855bf85b3300c82ade2b742beb3801c97c67006a58f9b3e338b495d458d2f160f3615d63f33e8de193fa398adf08bb844feccf723b2ea7ce24b855c19980aface3962bca7d0b225365510ab832a967c67bcd062adf168002ade2b742beb3f08b5012e02bccf62d64d0225d983e823ca9283362fc252a44c721de9e47420b803e67b16b33aa2d9d6e62cffd30d7a5c003d9d9f867c47cd3e4778746c0a49fe78775a955⟩ (by decide +kernel),
  checkedHints ⟨14411965511863, 13, 0x268c68d911ab62fe8d24eb581e9a361a2feb581eeb740f37534bf4b381cda3f03da5fb6dde4ffbdc3c70995000b68dd1f44ba8b001dde05d1bc353bad493955d7ecd777d76de8bfa3159dc5b86eb42f370dd697568d19ec0a49d6b03df0eef7b46adba12e53044ba3ebf7c34571f562cc50024c4995fa82f4db634f8f1b7344bf0292745e132ba3235ebf22df2a0b3f6dbc3a2925e4095d6dbd49094fc012745b6de171f40d178413216e129f793bcee682db757ea558dd97f840f5fb9c36db02e8a4932aa54c7d934324ae0239d9a71ec0a49d1a012746c0b0d1a0149814bc93a35c7a87f7e7aedbc3f60e62ebf37e0518bd4f48ccdf9ab2d159ba34b592630071fa3fe680497098d4ce3219052039ce3f47d1605e1e4c5a0569d2e00e97d1a95b094d68d2800f4face3979a8afe358c54f9a506a9042447f99e63e8d464ca821a8afa15f59f45801c97c67006a58f9b3e338b495d458d2f160f3615d63f33e8de10ab82ae04aa59f19ef347315be2d0115ba15f59f459340897660fa08f2a4a0cd8bf094a9131c877a733aa2d9d6e62cffd30d7a5c003d9d9f867c47cd3f8746c0a49fe75ad4e955⟩ (by decide +kernel),
  checkedHints ⟨14411999163451, 11, 0x24afe32db6ccafab7885e119b39dd4dd55a8d9063fc2c2d4463e0c24fa95e171f41040b9cdb355b7a30248ffc23cb57ea8b169b370f2779dfdf52fb0a498154a995d6b092297ef3585e66ccc4911f54595218a059cd1ff379300167cca226a159fd8f79a0125c12a02b9e714b32ecfa15c72ec292605d1612452f895b0945a54a530924f3bf04a8cf48fa86551d9bab2349c5f24b0bc2a2c7aba90092e131a99c64320a40739c7e8fc3c98010f7487d673e54859f63f0bc767d5243e754c708900ad447cd3f858524c0b3da42ed5⟩ (by decide +kernel),
  checkedHints ⟨14548667683687, 12, 0x83f793e314754ab87d836e06f72a5be00c58b7ca3e6502db1e8ffe681acfc964bf5d169361d480647e6ed1680993c9b5de2eda4095d839a5173d968943273bf030728fd3593c90234b1f93d36072e4b814ce0f3b2f9c7e8e5124804203c23f9322b0bf58eabce4e875⟩ (by decide +kernel),
  checkedHints ⟨14548668732007, 10, 0x823595dfaec3777d75d60255c3ee06c1b62359941301ace4964e8b49b246ea403360f9261e1e4f081335c7e164c0163f0bc80870003f86456124c755e51a875⟩ (by decide +kernel),
  checkedHints ⟨14716263221050, 9, 0xa5539f5ef04cee969cb259239796f27e90edeb23e527a9f9692dffa70d4c5ddfcb799d618dd948739330c7618e70340d4e5c00014be23e4fdf9e90ec013a74bec5c62ac5f1cea4b99d0b9d851cf71c639f1aa99d027d131fea600aaa69c0eaab2f88f5a7b0ccea0ead5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank6 : List ProvedWord := [
  checkedHints ⟨14742029272807, 9, 0x201fd63aa36cb6f4774360163baff549b1a8968000b4e6fda7800139bf69f23acdb43b00b8fdd5930c6a3301f23b2892402101e11fdd587fac7549d⟩ (by decide +kernel),
  checkedHints ⟨14744180508475, 10, 0x81dd52ae1f687d836c5771d042603cb732df4b753fdc2fb8dd8cdc34126e854fcc791d00369f23b17f77b74bde75e14a6fdf586127a44be4b4315fa386351980ffdf68fd91d80274e97d8b8c558be39d49733a173b0a39ee38c73e35533a04fa263fd4c01554d381d5565f11eb4f61eebc2a0ead5⟩ (by decide +kernel),
  checkedHints ⟨14744181016379, 11, 0x21c603fda1dc7410980f2dccb7d2dd4754ff70bec66e3762489cd23aa7ec34126e854fcc791d51d5ce14fd00369f23aa3b17f40fddede75e740b9ecb44a1939df818394751deeac30169deae892d0c5753f424f4897c96862bf4751d7a80a6cfa9fa18d46603d477f7d91df4b4be1e980a22a78a5ea7ea8ecf8d54ce813e898ff530055534e0755597c47ad3e877bab278541d⟩ (by decide +kernel),
  checkedHints ⟨14747872846171, 9, 0x319a6a0130ed2339aeb25076ab7d3783612bc49c9d19b8dd8cec620d76bb4ecc6ba49caf2afa155eb63486294892c30cab2bb325d4803471f85e40438001fc24935d64e4ea0eb35⟩ (by decide +kernel),
  checkedHints ⟨14750551971559, 9, 0x2b58d5f032ab5bd5deb6c290171d9b5930000a9e078d59449201080f08fa1d618ea42875⟩ (by decide +kernel),
  checkedHints ⟨14750552098407, 8, 0x1420a405c766d64c0002a781e3565124804203c23e875863a875⟩ (by decide +kernel),
  checkedHints ⟨14750618556135, 9, 0x9e70655fd52ae1f60dbc200369e9359b46ae87739c03982be31f328266b8fa28535acfa2ca249008407847a4d61feb03485⟩ (by decide +kernel),
  checkedHints ⟨14750618682983, 8, 0x8255c3ec1b703784006d3d26b368d5d0ee738073057c63e6504cd71f450a6b59f459449201080f08f49ac3fd579⟩ (by decide +kernel),
  checkedHints ⟨14750622961211, 10, 0x10fb80ea8691b525b996ec243b1bb45d8031d860000a5f11ff3d3ed90ec013a74bec5c62ac5f1cea4b99d0b9d851cf71c639f1aa99d027d131fea600aaa69c0eaab2f88f5a7b0ccea0ead5b1d⟩ (by decide +kernel),
  checkedHints ⟨14750744319719, 9, 0x200666d67febeda42e8b49b01ad51efdb66136600da7e76b36d0ec1335c72892402101e11ec3fd485fded35⟩ (by decide +kernel),
  checkedHints ⟨14891869378739, 9, 0x21d9adb5c7d31f707dbb40cdda16d56a622c67551f849302ff2b5a22cb6ee102db68532a63ed6b64ac9334498143e9f2f92685f9ebb6cfb78584671ae18160d595155d1f879378ecfaa487cea98e112015a88f9a7f092685fe60fbf1⟩ (by decide +kernel),
  checkedHints ⟨14896169527479, 9, 0x8ad254131a92febd012ab8febd52d0d4cb4e04269cbcb4ed1f970adf8fece6c68019e5a01e3a4bf2e15be0ac3c981335c7c14389e6fa7418d4c967e23d69e5124804203c23f0561be7c6ad5⟩ (by decide +kernel),
  checkedHints ⟨14900411270071, 10, 0x1068b5ecb6c1c68b594bec36bdc6df7ff6fdb02bb557e96eaed5ed53fee6b6e3605db2dbd1d99187fa960d9f69003471d9382f08662960ac98f2021f050000fc178584934372756aaf5⟩ (by decide +kernel),
  checkedHints ⟨14951998920883, 11, 0x106adfe7cbeb5eaf588f7e3612be263ee0fb5ad80cdda16d56a622c67551f849302ff222f0b08ce35c343dc0b0968e3f260673b3f11e4976d9f6c1ab2a2aba3f0f26f1d9f5490f9d531c22402b511f34fe124ff342fc75afb5⟩ (by decide +kernel),
  checkedHints ⟨14952001022135, 9, 0x2ad18c49f109190b698493c302f25320c2b8fc2f2021c000fe16124d0bad56afb5⟩ (by decide +kernel),
  checkedHints ⟨14952004167863, 9, 0x82560f9199637e5d85bbb99b02c05c735eb0c9684be1338114b4c7de2f35eb368266b8e5124804203c23d8777b7cf8de9d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank7 : List ProvedWord := [
  checkedHints ⟨14952066037942, 12, 0x43ee11eccde2eef9e9fb06adfe7cbeb5eaf588f7e3612be263ee0fb5ad80cdda16d56a622c67551f849302ff222f0b08ce35c343dc0b0968e3f260673b3f11e4976d9f6c1ab2a2aba3f0f26f1d9f5490f9d531c22402b511f34fe124ff342fc75afb58ed⟩ (by decide +kernel),
  checkedHints ⟨14952068121015, 9, 0x119379ff5af447bf1b004b98493d3702f25320c2b8fc2f2021c000fe16124d0bad57aad5⟩ (by decide +kernel),
  checkedHints ⟨14963787217234, 10, 0x44ecc3c3b69ec791e604a8d0a60058e9d5931d4927d477bd36007b315f11785eaf0eb0e8dc75816731f697c624f0b260d04911664ba90068e3f0bc80870003f84929d585eaf0ecf6b35⟩ (by decide +kernel),
  checkedHints ⟨14968057004983, 8, 0x2017694f72db3230ff52c1b3ed20068e3b2705e10cc52c15931e4043e0a0001f82f0b092686ad5⟩ (by decide +kernel),
  checkedHints ⟨14968110295223, 7, 0x82560f9199637e5d8666c1335c72892402101e11ec37cf8de9d⟩ (by decide +kernel),
  checkedHints ⟨14968121888199, 11, 0xb571e9b0569bd1b0160f22484ea8be9b8160000b3d47e1c1445b0bc93e770a5fd84ec633d5d4861566e195ecfd338c5a5a38fd1f8705969e3b3ea921f3aa63e0a0448056a23e69f82f0927e2cd69afb5⟩ (by decide +kernel),
  checkedHints ⟨14993288611643, 9, 0x81543168f81a5bd8d51d46b1bb19b01b329fac2f50161854fdceda1d972ea40a1b3e71c628266b8f63401e5d1ce39449201080f08fb1ac2a3b93a83bfbd⟩ (by decide +kernel),
  checkedHints ⟨14996770018094, 11, 0x335e8be5b41566b603da35e8d47c695b74b1a9d55a88d955a6600088f4ea0285501ee6b6ad65d579ac2d9a2130c618f994e91173d3804381ace397614eba2f3aa90002cfb1ec6b0b0b2e5d4814367ce38c504cd71ec6803cba39c72892402101e11f635853a80a8d5b9d9d⟩ (by decide +kernel),
  checkedHints ⟨14996770018102, 12, 0x15cbc42c0cd76146acfab66b01f03dff19f4483ab93abd5a5fa6bb2ab0baaf3585b3442618c31f329d222e7a700870359c72ec29d5eab73b3a037459eff0cf9adf25ea8f703daaec00882aa7511b03407b9ad80da35809d4d762365579d54800167d8f6358585972ea40a1b3e71c628266b8f63401e5d1ce39449201080f08fb1ac29d5b97aaad767405⟩ (by decide +kernel),
  checkedHints ⟨14996770018106, 12, 0x215600220aa9d6a688d0140fa03dab5cd6c06cab697a2f9d5c58d4ea83a6bb11b2ab034bb59d17ee8b18c6c95ba2f784be696e9d6c680a3375365d579ac2d9a2130c618f994e91173d3804381ace397614eba2f3aa90002cfb1ec6b0b0b2e5d4814367ce38c504cd71ec6803cba39c72892402101e11f635853a80a83adcecea35⟩ (by decide +kernel),
  checkedHints ⟨15015984764551, 8, 0x18df8000a9fc2dbeffae6418571f85e40438001fc2c2437c6cd5⟩ (by decide +kernel),
  checkedHints ⟨15017115650411, 9, 0x36580d2e0afea4a3fc34d4177277858dda2ec108a5ad32784175675d7dc75e0f93be2e69905c6b8fc2f2021c000fe164f0ab3a0bb4d779⟩ (by decide +kernel),
  checkedHints ⟨15085147044023, 8, 0x1b90175547fe726c4581843278e0570339d9f88fe13edbc767d5243e754c708900ad447cd3f87f9f8f8d⟩ (by decide +kernel),
  checkedHints ⟨15088317530855, 11, 0x404ffb8be555c7aedb187c555f7ea4dc7580b13a0cd7538f779eed61ec45b0bcadf509203fd66d64cc9a8ff7fa955a9b19de11e6e9f4d7e9cfe5595df76c0b960e948d46bd64c9aa6d8bfed4e5c3da9cbbb692d00cd139bf69e18d017d9f03ddb4d7acda00a9327431ee380440c7b8eeda00442da38b80153c0f2892402101e11eedac9fea55779f8d35⟩ (by decide +kernel),
  checkedHints ⟨15128579819323, 9, 0x5f30345bd4bfdc973e701e5bd8d61c1537ee376524eac6b0c3a0cd6341b31c7064c6d3ec6c9fbf3df5fd90ec0b1a94e48286cf9c704e8063dc7b1a5bd2e5d4814367ce38c504cd71ec6e0a45d92ea4c4d4471cb7a00f2e8e71f057914443944006d3e19e5bd2892402101e11f82d8d6199d41d⟩ (by decide +kernel),
  checkedHints ⟨15130339777931, 10, 0x10c2dcdda160191e8b4aef1f97e4c0b93addddf36eb00abef8d609ed0b35b71b76b39634095b387a814dcceb1f93a7fb81614b3a0e7002a7f261ac6ae87611035005bac5c00b4bd33e49f231f37380e738fd1cdcde9fce9e4e5f01b2fe9700169c00a9ef17cd3f9243685c9d8ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank8 : List ProvedWord := [
  checkedHints ⟨15130754619111, 10, 0x40b8057c268ae8d5d0ee1affac12a4abb5457787dc0df9701144b7f0756f044065bf96fa5bc6ec26c1d3125169b35532e62cfae62cffd25d1b3f9d533fa5c7cd45bb343d832fad384c882c054f62def17cd3f6a83690d05d⟩ (by decide +kernel),
  checkedHints ⟨15138110315757, 8, 0x100a473e30f0fceff2d37f5064ba90c960e00d1c761e1990615c7e179010e0007f0b09266767ad35⟩ (by decide +kernel),
  checkedHints ⟨15146383969742, 6, 0x1238b2fbc767d5243e754c708900ad447cd3f87e76f9⟩ (by decide +kernel),
  checkedHints ⟨15146396441773, 9, 0x181d8af8778093955d7ecdad06c62d1feabe7bfcc08b8e3a9fdb1b7a97325225ccd70b1fbb51c6e184c149814bf858fdf9ebc767d5243e754c708900ad447cd3f87f924c0e94d⟩ (by decide +kernel),
  checkedHints ⟨15146754196339, 9, 0x1227367050ac28d547646d07614994751ad0b8178368d53f7fd31d704f4ead1ac04cd71ca249008407847b0a8eacedf36d4f9⟩ (by decide +kernel),
  checkedHints ⟨15146820978491, 8, 0x5db3ef6c3b15323591b19b41dae6c063e8d1a5108e6761c1b04cd71ca249008407847b0db576a7cef5⟩ (by decide +kernel),
  checkedHints ⟨15148544298439, 10, 0x4119ddfd9e643dfc5e92fba9ec49045b3b4d282f6ea52fec6614d7a4361c71f00e667ce3b376640e7cd28c5992d1f38ec9f882505ccc9e16169439be3525634ff09a5046498c2c7e164fc4932beaef4f962f497dd4f65360d5366cedc3fa0bd094c59b7489d54633352767a3e00b3ec764f090d6161d349a50d3273b51319da6bd05e96d752348a647f070068e3b278664171ae3f0bc80870003f85924921bf15deb35⟩ (by decide +kernel),
  checkedHints ⟨15148926002491, 11, 0x464c44f7a7a73d92fb5ded87607d446f985cedb6a0bd8eaabd90d811be16d8eb6d7bbb8df79bd830ba7f7a2e3ac05fd4c5f1b332519ca167c34b1bd8240cbfb1f6365473398d64f0e0d917675d2152d8e152d8f1bde131b9905c6b8fc31bd8f107e92bc884a567131c87002216d1c5c00a9e07f0b2585b6b3da0baa3afbd⟩ (by decide +kernel),
  checkedHints ⟨15148926002539, 9, 0x106502f63aaaf6437a36cf830ba2e3ac05e16ca167c34bc9993c38367182a5b1f84c6e64171ae3f0bc80870003f8592c2db59ed05d51d⟩ (by decide +kernel),
  checkedHints ⟨15162935543527, 9, 0x100cdfd57ae8b49bce3cdf05b6ead7afd361006d3d9b46ae876099ae39449201080f08f61feb03417405⟩ (by decide +kernel),
  checkedHints ⟨15162939821627, 10, 0x8743098fb216b5b83ef5b60d497194797ec6b0e0a9bf71bb45d80d98e38326369f637e7bebfb3ed90ec0b1a94e48286cf9c704e8063dc7b1a5bd2e5d4814367ce38c504cd71ec6e0a45d92ea4c4d4471cb7a00f2e8e71f057914443944006d3e19e5bd2892402101e11f82d8d6199d41db1d⟩ (by decide +kernel),
  checkedHints ⟨15170603587303, 6, 0x126418571f8637b1e20fd25791094ace26390e00442da38b80153c0fe16105d⟩ (by decide +kernel),
  checkedHints ⟨15174280318407, 13, 0x86efe92fba9ecf3f8f1d11f5a6c05816653fa09459185858c615d63f9fa6d1a676df1df89269aaef7a6e0580858292c6ccb927842fe80d4e3dd5f476df1da9eb4ddcec0580e77c487a3b730b8bd25f753daef603470bfb01a3f8e802ce17f6d50547f1d53faedb00167e10bfb000167a8fc3e3ae3d116c2cb4db173819fc4a5c93ac20641c79cb833812a4a017316d8b959c0739c768e4b58944e8190a638e0ce5b40d40739c768fe3aedb00482d19964862f520cc91fb4b8c5a6353398922df0cc71fa3861566e195ecfd338c5a5a38fd1fc77854fe8c84be32c221fcfdbc767d5243e754c7f1d76d8613257ce08be62a878c52e2dd69c09a4aab3a42dc023ad4b802a5e54fda7c33ca2ca8da24a7149aceb0be901b2fe9709a00b3006a5eb4f88f9a7f8ef0927e25369ab35⟩ (by decide +kernel),
  checkedHints ⟨15178470682987, 9, 0x401923bdbaba2e3ac05b3ffa37d7567182a5b1c2a5b1e37bc2637320b8d71f8637b79010f67ec00885b4717002a781fc2c961737a3bd9ed⟩ (by decide +kernel),
  checkedHints ⟨15178475003053, 9, 0x1028ff6a7a137bcd17625d5bfecf8c81a471d935beec6dead8cd9d35147e19905c6b8fc3f3d1e20fd25791094ace26390e00442da38b80153c0fe164925876faed5⟩ (by decide +kernel),
  checkedHints ⟨15178476686791, 9, 0x879b77f409353de9b81600f3f7d05a219218a43dea438b15f0cc8ffd7ee8192c1fc7462c0d1c70068e3f8eb0d4f7840a494f670615c7fbfde17eef9fc45bd3ef2021fc7487a0001b4f8678001fe3b53de16124b35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank9 : List ProvedWord := [
  checkedHints ⟨15178596224462, 5, 0x23c767d5243e754c708900ad447cd3f86f9⟩ (by decide +kernel),
  checkedHints ⟨15178608696493, 9, 0x10249b5c0ed06ec7348324d1fe7bfcc08b8e3a9fdb1b012e02b897252753341344738c7e1000ae04d0297f0fcf5e3b3ea921f3aa638448056a23e69fc3fc924a6df5⟩ (by decide +kernel),
  checkedHints ⟨15178608807367, 8, 0x58b33758f82579353c7cd37c6a7a49e9b8162481890f7633f7447ff7c4f912627b8bda9ec02cdba4ecf47c2330b3ec7e1616319eaea430ab370caf67e99c62d2d1c7e8fc2f1d9f5490f9d531c22402b511f34fe124fc4a6b35⟩ (by decide +kernel),
  checkedHints ⟨15178990773347, 10, 0x13cf45f007aada8755b5e10158564ed5ef306174fef45c7580bfa98be36664a33942cf869637b048197f63ec6ca8e6731ac9e1c1b22eceba42a5b1c2a5b1e37bc2637320b8d71f8637b1e20fd25791094ace26390e00442da38b80153c0fe164b0b6d67b4f905d⟩ (by decide +kernel),
  checkedHints ⟨15178990773563, 11, 0x6d3a7f7c64c02c6fe9fdf89ef4f4e7b61ddb57579bd830ba7f7a2e3ac05d65a9f0796c73ea19f0163f3398d64f4de0d917675d2152d8e152d8f1bde131b9905c6b8fc31bd8f107e92bc884a567131c87002216d1c5c00a9e07f0b2585b6b3da0bafbd⟩ (by decide +kernel),
  checkedHints ⟨15178990776683, 11, 0x401851dedd5d3fbd171d602c8df565a9f0796c73ea19f0163f3398d64f4de0d917675d2152d8e152d8f1bde131b9905c6b8fc31bd8f107e92bc884a567131c87002216d1c5c00a9e07f0b2585b6a0ba07d9ed⟩ (by decide +kernel),
  checkedHints ⟨15178990777395, 11, 0x243e039af2ff4f585015fba73d98ed87679e8be00f55b50eab6bc202b0ac9dabde60c2e9fde8b8eb017f5317c6ccc94672859f0d2c6f609032fec7d8d951cce63593c383645d9d74854b63854b63c6f784c6e64171ae3f0c6f63c41fa4af2212959c4c721c00885b4717002a781fc2c9616dacf69f20bafbd⟩ (by decide +kernel),
  checkedHints ⟨15178990777435, 13, 0x383b6dfb6f4fefa9569dcd5eaf642e3b067681fef2fd90d9660d2d01eab6a1d56d7840561593755b7ddab3e6002c985e16489fedd5d3fb8eb01641562fcafbc3e685343e00054fcdeb0b9db6d417bcbf6dbeeda7abeff837db6bdddc6fbcded022bf85a128d99928c8b0c7c34a09032fec7d8d951cce63593c383745bb3ae900059f63f098d825c9487d616fdc70b8d71feff7847883f495e44252b3898e4380110b68e2e0054f03f8592c2db5baa4367b779b1d⟩ (by decide +kernel),
  checkedHints ⟨15179025815271, 9, 0x1012ab8dc3ec1b6f57424ef803502ed6ab436f513463686368b686fb32290615c7d17860b3c80870003f8526b082ea4eacec0d⟩ (by decide +kernel),
  checkedHints ⟨15179025897019, 9, 0x816d427a9ddcd6dc6c212f0e0b06fa0e9a4686fa2db7560c323683b25ab6ba2d26c31330f0e0dcc830ae3f0bc80870003f8586da80a7c82ea35⟩ (by decide +kernel),
  checkedHints ⟨15179025897075, 10, 0x86d5b54eee6b6b3b71b084bc382c1be80e9a46c0d0df45b6eac06106d91b41d84b56d5eae8b49bbcc1899878706e6418571f85e40438001fc2c36d60680a7c82ea35⟩ (by decide +kernel),
  checkedHints ⟨15179191424743, 9, 0x44a8f370a6fd84dc8ded5d55098e11c7bf3d21dff3268112ecc1f411e549419b17e1295226390ef4e67545b3adcc59ffa61af4b8007b3b3f0cf88f9a7f0bced5505d⟩ (by decide +kernel),
  checkedHints ⟨15473041961326, 11, 0x419f5eef89ff797723d9bbfa17ac362c5695231649d2ee7e0767496f89148cfa8d77a8cd9cee1bbbf7c86d39887afdd4eb23d98ef976c49dbbf7f0fe8d5c3581550b3b2586f77ec0da992e155133dd747c02a3ec71676146a5d71300312ec92ea09987aad7dcbab2617a8d7edd4f80054f61f1e8d5c35e11f1aa99d027d131fea600aaa69c0eaab2f88f5a7b097561a9d77ad55⟩ (by decide +kernel),
  checkedHints ⟨15501821851831, 12, 0xf2f8cad6bd4dfdf1bd89b3ff1ec4d9fd6e90a3abb86dba1c5b86637c63b692edb9557afaeefac1abad7b7dd5ebf1b851286a93aceabbd5de167a8e49021249f8ff3c3ed666f176226beeff3e5f0527e36bd5ebf1b024d0f67db71eddb719813766e12cda4c641e720ec40098e43dd21f551544a1b5f54b39b2caa59da9599cf81a682b82576c7167a8fc249fe401a3825a4de40d44c74646cdc58d2839d83b3fcceb1f849343de48273b25d1f87f9a4c0ce767e23ddb67db78ecfaa487cea98e112015a88f9a7f0ff24984fc7dac76955⟩ (by decide +kernel),
  checkedHints ⟨15543611163575, 7, 0x3c3249987af9171af73b7fac1873ac7ac0b8ec99449201080f08f61e1486e35⟩ (by decide +kernel),
  checkedHints ⟨15577957271098, 7, 0x20025a4d3a1ab9b8aff09a50e2c2c7e16492725320b8d71f85e40438001fc2c924c2485⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank10 : List ProvedWord := [
  checkedHints ⟨15625513300334, 11, 0xc8f892ee5d4ea756c36035c1fd2d64c53f6b220fd34add4eb0212e754844386d7b45ddccb7c49756161d46a73b0057b8991ed877cbb0b5f817c15617a9d51aceac2634c6263f8f58498d4d1d1c5278f417ac3d8d594836a64b85544cf75d1f00a8fb1c59d3acf8d54ce813e898ff530055534e0755597c47ad3f12c25d58698ed55⟩ (by decide +kernel),
  checkedHints ⟨15627392348526, 13, 0x2076c4a358f7fe03ab897ee8af46ac5ffe0015ebf74e74057a43dd6a63d31db0ec1336efdaeac367560d6162b4a918b24e9773f03b3a4b7c48a467d69daea8d466eaac4ed33e276d6b954ea84fb11b0eb0ed80d29546bea1abe0a54cac5565deb5827415485ea7546b3ab036a64b85544cf75d1f00a8fb1c59d8587b4eb30a1a8a6c9b1678fb3fe3d7cc78f417a3567c6aa67409f44c7fa9802aa9a703aaacbe23d69f0d58712c35a76ba9ceef5⟩ (by decide +kernel),
  checkedHints ⟨15629725402039, 10, 0x2bd123a477554ab037c366a664875b7311b04678664862ccd1c709a2904a01c5858fc32345249062c317a96019f1a801a38ec909bc2613c80870003f858646926125557985d⟩ (by decide +kernel),
  checkedHints ⟨15641479359950, 9, 0x82a4aa87df0daf3005cdcdb47f77db78ecfaa487cea98e14571c000f14f0cb51eda6b7bde9d⟩ (by decide +kernel),
  checkedHints ⟨15646660038203, 6, 0x40eaa17295725320b8d71f85e40438001fc2c924c0d⟩ (by decide +kernel),
  checkedHints ⟨15646680941495, 8, 0x16df955f0a401b1f859255713faa6365511b9905c6b8fc2f2021c000fe164955f8e35⟩ (by decide +kernel),
  checkedHints ⟨15646936859575, 10, 0x106875f25f5be00d613cdb2dba1b00f37092446db987588d08dccf9a5046963b271249e9b0a4d4f48a95d206c7e124b2725320b8d71f85e40438001fc2c924e26125575acf5⟩ (by decide +kernel),
  checkedHints ⟨15646944987931, 7, 0x7a7297c3ad9f164c904a23733e69411a58ec924f4d96d752348a647f070068e3b278664171ae3f0bc80870003f85924984955⟩ (by decide +kernel),
  checkedHints ⟨15728781625063, 9, 0x80358682ce8bb06f00d9d797efed5627dd0d816bd71a6e4cb7d67426c26569ad7b035c6c8d16de5f6123b0fa13d3ab71bb4d95255c3ec1b6ed4c830ae3f0bc80870003f858646c0d59d05d49d⟩ (by decide +kernel),
  checkedHints ⟨15782032717223, 8, 0x4030b082be43a520a9ae38615c716bc207180aef2021c5a8001b4f8678001e2d78586fa935⟩ (by decide +kernel),
  checkedHints ⟨15782979638695, 12, 0x498a1765fe75ac76fc6ff36effeda9bb6eb51bc5d8166bad5ad9b724f446a1fee07bfdefdb6cd06dbdbf7ebbbeb36b7dfe193297d853301539f32b1545756b7ad729a3a58a0725cb999195031c4256fbfef9cfbb09729579ffb15d832566b3aceb19ce869288113a5cce80b165c5cec28e718f71e37b12404338139c54f5a7f3ffbc6b1adce6cd0495253ce5a703ce002a781e11fe3ac26da4288dbde935⟩ (by decide +kernel),
  checkedHints ⟨15825574587851, 9, 0x1036ab6bd552770ff6e5787d836c23929f3daccbf7566b73eda6c97602499a58fdd65ae0ddb58754caafea1fb16b3737a7f3a79397c06cbfa5c005a7002a7bc5f34feebf3acd69a9f5⟩ (by decide +kernel),
  checkedHints ⟨15831474504995, 8, 0x591cf7d9421211f2c2ca52a6569b601798bbb9cf59355679b08a249008407847b094d3e4858ed⟩ (by decide +kernel),
  checkedHints ⟨15831474506850, 6, 0x10c22892402101e11ec29d579⟩ (by decide +kernel),
  checkedHints ⟨15833478874931, 9, 0x36d82df76c63d39ef7ac624ab0362bb046842399d869b51ae0dff784214ab8d32b4db0304a7c638a65124804203c23d85c690b6d57961d⟩ (by decide +kernel),
  checkedHints ⟨15833605236075, 8, 0x112583597642c653b56d51a8cdd558084733b0e0de11449201080f08f61b6a8d4f9a6d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank11 : List ProvedWord := [
  checkedHints ⟨15833621882219, 6, 0x1034b4420cb7648cd8171d932892402101e11ec355485⟩ (by decide +kernel),
  checkedHints ⟨15841573803751, 8, 0x800796ec3aba436376b5c00153f5759b6877fd60266b8e5124804203c23d8757486ed5⟩ (by decide +kernel),
  checkedHints ⟨15849626867431, 9, 0x3fde00febb57f7a6556b74db0dac93dbad1ab09ba5f67ff5d68d6fb6c33fe21b1bb09b02c14265fb8f23b04cd71fba86351980f91d9449201080f08feeac24376afef485⟩ (by decide +kernel),
  checkedHints ⟨15859925937611, 10, 0x22dc2340c6cf98df1bd378376d69d1e6d7be8bd00b356d4a0bad7a8bd16de5f70d85be15369fd8f79b6c51f0ccc0ce05b58ce79b59d0af935a6c023a167d8e6366e6f4fe74f272f80d97f4b800b4e0054f78be69f934977c6b3506d⟩ (by decide +kernel),
  checkedHints ⟨15859928012519, 7, 0x10da0d2d2858be196ec3236099ae39449201080f08f61aaacbb7bd⟩ (by decide +kernel),
  checkedHints ⟨15865669770413, 7, 0x4325320b8d71f85e40438001fc2c924fd5a9d⟩ (by decide +kernel),
  checkedHints ⟨15865696945895, 7, 0x1c5f0598248a597b2361376d19187fa91a801a38ec9e1c279010e0007f0b0927fb4f9⟩ (by decide +kernel),
  checkedHints ⟨15865700091623, 6, 0x1647cfb1611449201080f08f613e485⟩ (by decide +kernel),
  checkedHints ⟨15880409649847, 12, 0x9b68de58c76606992dd76af6f7d761bb0eb6e694dd7e47ea549fb07ef6f6f3b7cf96f862ec2691f74b4c8057e4b494cdd692c243b1bba9b39bc00c6307b8ea5a122b0f7ffb3378bb4a9e341fa49fa43bedecce965c5f4a63a12b8063dc728ec98b18ea7e36458a497ef32e714ce0315fa39c70e2c0853972670ccb1ca249008407847c8b496179d6ebb54daeb5⟩ (by decide +kernel),
  checkedHints ⟨15881997528526, 10, 0x4540bcdcfbd1b25dd1fe04aa87df0d800f17f36d1fddf6de3b3ea921f3aa638515c70003c53c32d5791eda6b7bd⟩ (by decide +kernel),
  checkedHints ⟨15887175123895, 6, 0xb209bec5845124804203c23d84f985d⟩ (by decide +kernel),
  checkedHints ⟨15887181415351, 6, 0x165475522aad8ec9c4e3a0c1c532892402101e11ec9f8e35⟩ (by decide +kernel),
  checkedHints ⟨15888197985205, 9, 0x80c2d3ee66dbaf87f65f00a5d48d1e9304cd71ca249008407847b0bf3a3a1d49aeb5⟩ (by decide +kernel),
  checkedHints ⟨15891768674779, 8, 0x43230f82509267f777db35967f59fc2db83dd9eccfecc8c3fd48d400d1c764f0baf784f2021ecfd80110b68e2e0054f03f8584934bb09⟩ (by decide +kernel),
  checkedHints ⟨15891768675229, 8, 0x4c8c3e09424eefb23fb84c75f30e0ef3ac7acc8c3fd48d400d1c764f0baf784f2021ecfd80110b68e2e0054f03f858493c2b35⟩ (by decide +kernel),
  checkedHints ⟨15892246431463, 6, 0x409cec9747e1a4e6418571f85e40438001fc2c249f6d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank12 : List ProvedWord := [
  checkedHints ⟨15900016952039, 8, 0x24c636b6bb7eb0a401b1f85926d7139ce064e5536b9905c6b8fc2f2021c000fe164d75f8935⟩ (by decide +kernel),
  checkedHints ⟨15900177228843, 9, 0x4187b2be6548ffa42c00e7a2946b4da73baab0021edb531e9cf65360c54da8d545e0db0bdbe329c6995a6d9845124804203c23d85c690b6d5874f9⟩ (by decide +kernel),
  checkedHints ⟨15900185085755, 9, 0x1621fbd6d4c7a73d94d80c4bcd36a3551783709aa7c425e94ab8d32b4db620304a7c638a65124804203c23d85c6af242db561d⟩ (by decide +kernel),
  checkedHints ⟨15900193875307, 8, 0x394ecfa13c94a995a6dfcf21f04209a0bbb996ec3fc9cec02e3ff2c98001297c47ff32892402101e11f33ac355485⟩ (by decide +kernel),
  checkedHints ⟨15900194005355, 8, 0x5ebdcdf52cca3ea52a921e4c2a54cae11449201080f08f61a6d3e5c6d75⟩ (by decide +kernel),
  checkedHints ⟨15900200273719, 7, 0x592b3e217c4657c54a995a6d91d548aab63b24e7b899e68e830714ca249008407847b24a6fc485⟩ (by decide +kernel),
  checkedHints ⟨15900200273767, 7, 0x14345f84b27ffbc6554ad36f7306650359d9389d171d548aab63b27138e830714ca249008407847b27e34d485⟩ (by decide +kernel),
  checkedHints ⟨15902123447143, 9, 0x1069e46a0d3b95446c3ac02aa3cb761d6a8d646ecac9f308a249008407847b0a3565d3e6ba935⟩ (by decide +kernel),
  checkedHints ⟨15902123976043, 11, 0x4005e7db5e7dd5ea8bc1bb6b27ff854575f6d8a80cb0ff5541a9575a8aeecb5d7cebedbe0b9c8d466ce7606094f8c714de40438001fc2c2ed4f901daea42af309⟩ (by decide +kernel),
  checkedHints ⟨15902127376187, 12, 0x17ec03f515d46b5e817a32a235fac55c1a42f1ac07ec13d79f406eb03617aed6756c5c1be25576ee06c57673782da5158692b3d89b6ebd8c63469453004b39a92c32bea8b0b9752050d9f38e314093126a2e8e71c53e3d2906094f8c71aa29ee62892402101e11e3558693835faaf28d6baeb5⟩ (by decide +kernel),
  checkedHints ⟨15902131569467, 9, 0x871611a108e67610eb8d51aaf383765b1b31597b2fc55d6b0304a7c638a65124804203c23d851ae355e6badb5⟩ (by decide +kernel),
  checkedHints ⟨15902131569523, 10, 0x179f8011a108e676126a1d57946b8d706d7a625eb2bf1575ad97765acb018253e31c532892402101e11ec28d579aeb8d5fadb5⟩ (by decide +kernel),
  checkedHints ⟨15902131736941, 10, 0x11844bfad53bbd1773b11d965a2ab4ed9765671d500ccc93ab95446c3ac690171df964f6a10bba93da0f6ba39c768e5124804203c23df96146b5d75ad35⟩ (by decide +kernel),
  checkedHints ⟨15902131994989, 9, 0x80fd1958ab8d6cbbb2d0becaa2366d61d7699a405c77e59301a1a3d265124804203c23df96146b5d75ad35⟩ (by decide +kernel),
  checkedHints ⟨15902140335982, 9, 0xbc832aa0d9b587588d825515df1fb2ea6a5930422a38cd61c4c6cda5a05c791ac98065b8cd9449201080f08f91ac29d606876e35⟩ (by decide +kernel),
  checkedHints ⟨15902140340014, 10, 0x606f1f032aa0d9b587588d825515df1fb2ea6a5930422a38cd61c4c6cda5a05c791ac98065b8cd9449201080f08f91ac29d60687698ee35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank13 : List ProvedWord := [
  checkedHints ⟨15902253671735, 11, 0x99580538d51a9aed06c46cdaf9213d7bc1d20abf486aa29ff556dfbe15827b0bd76b46b6200613e5fa9957e965f6ceafcf9fb499295b7ffdefe6562ae358348a4bf56139dd55851696d326929bb89b31a34b858345364c012ce6a4a8b024c49a8ba39c72892402101e11f49c1ac2fd4f921586d75⟩ (by decide +kernel),
  checkedHints ⟨15902253675571, 12, 0x23cfacf7f57ec8b516332cf7ccaa35b66217a95faea6562ae0dc6b21795817ba17aed60d292d07eb496146a33e9ceeaaf06fd7f073cfd0bd09ea35e0e42c1d45a0555f9acb79158693bbdc5d81e3d95f567b86b31a34b858345364c058ea2f06c093126a2e8e71ca249008407847d264561ddebf576a7cd7569d⟩ (by decide +kernel),
  checkedHints ⟨15902257603947, 9, 0x1247e062aea42d5546aa2f06cf5fca551af73082352bb59427fb9f5fe2ab2ec061caa8362368d8c22892402101e11ec2ed4f9aea42db5⟩ (by decide +kernel),
  checkedHints ⟨15902257849703, 9, 0x12d78caa9610a269958aacbbc6b226c17b485ed95bb5879c2939dd55c26c22892402101e11ec26d4f961a4d485⟩ (by decide +kernel),
  checkedHints ⟨15902257865063, 9, 0x215ff8fa09ed95a35a1307cfa9507ca95f32b5d62ab2ec7cd954dac46d95845124804203c23d84f9aeb8d586935⟩ (by decide +kernel),
  checkedHints ⟨15902265460535, 10, 0x810f4e7b29b61d8a5cabee55377136fd65a618f8bee554a903aba8210a56ba8ae9958aa8380c129f18e299449201080f08f61aeabc90ac349aef5⟩ (by decide +kernel),
  checkedHints ⟨15902265460539, 10, 0x115ec3fbd65360c4bca3551783769863e2fb9552a8d607d4a55cad7503ceb2ca54576ba9958aab9b2be018253e31c532892402101e11ec2ed579aea42db561d⟩ (by decide +kernel),
  checkedHints ⟨15902265786715, 10, 0x6cb05d0a51accb196c1b155977ad605b53aa3375563db621d987eda972e56234211ccec28d706c0c129f18e299449201080f08f6146b6d5793e71ad75⟩ (by decide +kernel),
  checkedHints ⟨15902273794510, 8, 0x8416d6b9bd09b19b39decf99a5685b7bbbd9ef37b2ea6a42a5b1d84c6c1335c72892402101e11ec29d7c6b2ed55⟩ (by decide +kernel),
  checkedHints ⟨15902273794958, 9, 0x437a84dc8d8cd9ced5243cc7a775ac18e73d8715fb3dff851455d6b2ea6a42a5b1d84c6c1335c72892402101e11ec29d5a74a777ad55⟩ (by decide +kernel),
  checkedHints ⟨15902274250091, 7, 0x232652a45565d88980b8ec99449201080f08f61aab5d485⟩ (by decide +kernel),
  checkedHints ⟨15902274253166, 9, 0x4039e65d46badd0069d6498dcaa2375d6ca03b393ab2597466ce761155a760c2637898171d932892402101e11ec29d5976aab0d0ed⟩ (by decide +kernel),
  checkedHints ⟨15991448115383, 9, 0x11e5f95db6a5d0a1aa3e309fe493c33377cce2cf500b1c058e22f0927f9a17f5766d4c458ceaa3f0927f911792668927d3e5fa4fcf5db67db09cec9747e1a4de3b3ea921f3aa638448056a23e69fc249fe7e3098ed⟩ (by decide +kernel),
  checkedHints ⟨15991564737773, 8, 0x80c596a4aa5ca1f7c364c88ce16fa7431ee39f1aa99d027d131fea600aaa69c0eaab2f88f5a7b24db485e5d⟩ (by decide +kernel),
  checkedHints ⟨15999976188087, 8, 0x4c1f7c6226199bbe7d5c099ae3fae87b4f99cb7caa5124804203c23fd75849af8de9d⟩ (by decide +kernel),
  checkedHints ⟨16047286638775, 10, 0x1b5e79be416d5be2ddf8cf3fcd5ffb5e54a59f67e8997a88bfda4d78bb3e43487dde37a7bed18f457dff6c35311633aa8fc3fcaf51170580c2193c702b819cecfc47f09f6de3b3ea921f3aa638448056a23e69fc3fcf8df894d8ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank14 : List ProvedWord := [
  checkedHints ⟨16051510548658, 11, 0x131f80c6d5adfe6d5d6bdbeeaf5f8d9158daf8c24c7dc1f6b5b295094073af904a8c9c58058e02c7114937cf0d0f742c2538f5db67db1aa3e349fe666f176d5766d4c458ceaa3f0927f91179209cec9747e1fe6930339d9f88f76d9f6de3b3ea921f3aa638448056a23e69fc3fc927e37cc275afb5⟩ (by decide +kernel),
  checkedHints ⟨16051512649911, 10, 0x483fea4f2fad7abd7e3606d4260fb5ad815c35212c6e16124c2666c78c49a16139d92e8fc349cc830ae3f0bc80870003f85849309be75ab8efb5⟩ (by decide +kernel),
  checkedHints ⟨16051515795639, 8, 0x2030af5fb5fc6226199bbe7d5c099ae3fae87b4f99cb7caa5124804203c23fd75849af8de9d⟩ (by decide +kernel),
  checkedHints ⟨16051579748791, 10, 0x2074e851257ab95d6b3377cc0e5e983ee5edaf57ac11a24f4dd0b09cec9747e1a4e6418571f85e40438001fc2c24984b8ef8d85d8ed⟩ (by decide +kernel),
  checkedHints ⟨16064400697527, 10, 0x37bf80f5d4eb1b707abd6fdb32b867d841872adefdfaf28f80147f5ea96a4800adf8fe8849d7e5f0561f5dbe7d5dc981335c7c17d743da7cce5be55bdfb0e279be9d06353259f88f5a79449201080f08fc17d75849af8de9d⟩ (by decide +kernel),
  checkedHints ⟨16067568632759, 10, 0x11731720bedeaf86c286e7583085150d6152a65437ee9b7c305da2bf653dcb6c09c8b7d873ade7b3230ff52c1b3ed20068e3b2705e1e146a0cc52c178564cc2e2de84f70e758f2021f050000fc1787856124d0d85d71d⟩ (by decide +kernel),
  checkedHints ⟨16067593812314, 8, 0x7140491def4dc2600d589e164c325d4803471f85e40438001fc249c4b0f0eb35⟩ (by decide +kernel),
  checkedHints ⟨16067621922999, 9, 0x4c1f7cf94842cabf2ec33377ccceae384425099cfa5200b9717383bcb971a4c68018f71f0728e004d39c5d24039c057032b772dca249008407847e55d849af8de9d⟩ (by decide +kernel),
  checkedHints ⟨16067855396302, 7, 0x24bf16d3c767d5243e754c708900ad447cd3f8686f2e9f5⟩ (by decide +kernel),
  checkedHints ⟨16230239192891, 9, 0x129f822610cad256b707dd36f1af8cc7eb0c6698fdf9e90ec313511c72de818474738f82d8d809d00c7b8e5bd04cd71f057914443944006d3e19e5bd2892402101e11f82b0d2667485⟩ (by decide +kernel),
  checkedHints ⟨16230266246887, 10, 0x4037ffdeebf2e022896fe0eade0880cb7f2df4b791d21a53b1bb09b86d12ce86a41e5b1e8fd1a9ea79c97f070c6a3301f47efbff64760e98928b4d9aa9973167d73167fe92e8d9fcea99fd2e3e6a2dd9a1ec197d69c26441602a7b16f78be69fdd48694eed5⟩ (by decide +kernel),
  checkedHints ⟨16261910824679, 9, 0x1a1d9ffbe0006d3d7ab368d5d0ed90e6fb28c6d16dbabc22892402101e11ec2bd7fa9f3fbd⟩ (by decide +kernel),
  checkedHints ⟨16262478501607, 9, 0x2055587fae384d029ac3fb84d66da1d8d5ff5f9701144b7f0756f044065bf96fa5bc6ec26c1d3125169b35532e62cfae62cffd25d1b3f9d533fa5c7cd45bb343d832fad384c882c054f62def17cd3f6a90d05d⟩ (by decide +kernel),
  checkedHints ⟨16269635617563, 9, 0x20173d79f757bd36cd76d64d5bd71f31f38ebabb5eb71d060ec9bc80870003f84520355747b757b09⟩ (by decide +kernel),
  checkedHints ⟨16277986630829, 7, 0x10fa892a37f57929905c6b8fc2f2021c000fe164926f931d⟩ (by decide +kernel),
  checkedHints ⟨16278013806311, 8, 0x82dd83ebad66988bad49e8d68189b1b707b7dd7680beee0f71b45b4c8c3fd48d400d1c764f0e13c80870003f858493757db779⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank15 : List ProvedWord := [
  checkedHints ⟨16278016952039, 8, 0xe0f99575646c26cf998dc34805d6b2497a35ac45d6a4f408b1b707a0e7003c5f8db83d16dc22892402101e11ec3757db779⟩ (by decide +kernel),
  checkedHints ⟨16292328311579, 9, 0x100cda3b42edac990274031ee38615c789de179010f97f7f5067e8001f13bc2c3f3b0985d⟩ (by decide +kernel),
  checkedHints ⟨16292328311703, 8, 0x72fffcbee983330c1469f18437aa3eca7b9902a6b8e18571c5af0bc8087cbfb000369f0cf0003c5af0b0e8e935⟩ (by decide +kernel),
  checkedHints ⟨16292328311709, 8, 0x21a3bdbf7ebb6e619289d24ca5320c2b8fc313af2021f2fec0003e2778585f9f9d81d⟩ (by decide +kernel),
  checkedHints ⟨16292328317847, 9, 0x13f302f561d1d99b6eb4e8397a2db1bed7ae0a34f8c2a3eca7bbedcc81535c70c2b8e2d785e4043e5fd8001b4f8678001e2d78587477c6935⟩ (by decide +kernel),
  checkedHints ⟨16292328317851, 9, 0x801997ae8ed0bb6b0294c830ae3f0c4ebc8087cbfb0000f89de161f9df1b0985d⟩ (by decide +kernel),
  checkedHints ⟨16292328317853, 8, 0xf2ff9df32452990615c7e189d79010f97f60001f13bc2c2fcfceaf5⟩ (by decide +kernel),
  checkedHints ⟨16292328319383, 9, 0x12cb0ae67d8cbfd5bf3ec7f36d99b6eb02925244f2021cafeb094f601851cf71d47d82a6b8e18571c5adf683340054f03d47d8001b4f8678001e2d6fb58785ea935⟩ (by decide +kernel),
  checkedHints ⟨16292328319387, 9, 0x2019be7685db58d40054f6151f653ddf6e13148afe8b5cc830ae3f0c4ec2679010f13a0001f13bc2c3f3b0985d⟩ (by decide +kernel),
  checkedHints ⟨16292328319389, 8, 0x3921a800a9ec2a3eca7bbedc262915fd16b990615c7e189d84cf2021e2740003e2778587e75f9⟩ (by decide +kernel),
  checkedHints ⟨16292328319767, 8, 0x667ff2fc1469f18547d94f77db990655c5f030a39c63dc7e179010f97f74418ce0006d3e19e000799fbf0b0e8e935⟩ (by decide +kernel),
  checkedHints ⟨16292328319773, 9, 0x21f9d13ba3ba3623b3253204e8063dc70c2b8f13bc2f2021f2fefea0cfd0003e2778585f9f9d9ed⟩ (by decide +kernel),
  checkedHints ⟨16292334610839, 12, 0x1025fae5692cb7c2bfc7094d99f4db666dbac0aff185cf9b63f6616bc26dacbecc6ee57169fe14a80369ea3ec5a8f9f7095f68b5e12e5caf86c17279be05751f77db79097ee584438b5bc767d5243e754c72bfbcda7670474004a5f11fb4f51f61e700b4e00134153f69f0cf08900ad447cd3c5adf6f09b6fc4a6935⟩ (by decide +kernel),
  checkedHints ⟨16292334610843, 11, 0x253ff80d31a689d39eb95f9da1709ce5caff6705b62ee2fbe1a1f728b5fe04a6006cbca9fcdaa3eefb65278ecfaa487cea98f13a16600369f0cf16b08900ad447cd3e27787e74db4a6db585d⟩ (by decide +kernel),
  checkedHints ⟨16292334610845, 10, 0x6d30275c26da7bef87b24fb382db17717df0d0fb945aff025300365e54fe6d51f77db293c767d5243e754c789d0b3001b4f8678b58448056a23e69f13bc3f3a6dafc94d⟩ (by decide +kernel),
  checkedHints ⟨16293404282269, 12, 0x239639b667df0f72d65d0b2368052dc930981d72bf3b3369bb25b61709f72ae5b0a2dbbc3dae46757c38597ff727e07cef0d1492784d76dcc153a6a4c534290def36f0d84f0f7f3b25339551742c54c5f18cf5752052c1c01a38e29e178ecfaa487cea98e14571c000f14f0924db6132d6075baef5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank16 : List ProvedWord := [
  checkedHints ⟨16293404289301, 12, 0x2043d25f653723df2ec97f01cfc4bf4b936e9b6e8b01166ea59b74a962cf9c866ee4bb3126856ebc2e5597d98dc745d2c8da014b724c25cacb599b4ddc29ea72bc303088e70078bc526db09e6de1eefb6698e136d9d9c8c9c2e56858d41c2ec29f24972e56319eaea40a583803471c53c2f1d9f5490f9d531c28ae38001e29e1249b6c265ab75f8ef5⟩ (by decide +kernel),
  checkedHints ⟨16293404289435, 12, 0x61409710f44bba7b8bd25f723d94dc2851e5f96bad6ebbfadc2ec150a829a14f36c2786b75e1eefb7f3b015424b936df0d9b9b9bb42c56bf280a7861333676723270d0b18cf5752052c1c01a38e29e178ecfaa487cea98e14571c000f14f092612dd5cacb5d5eef5⟩ (by decide +kernel),
  checkedHints ⟨16293404290331, 12, 0x30bd0bcb5f21e92fb91eca6d77b6ca025c55cadde1e2947ebd6baeffc2ec00a68526dbcdb096ebc3ddf6fe761c26db37373765337572aa2e8580d7b740e17614f925ba9726db15afca029e199b18cf5752052c1c01a38e29e178ecfaa487cea98e14571c000f14f0925bab9584cb5d5eef5⟩ (by decide +kernel),
  checkedHints ⟨16293909701015, 9, 0x81b5426aabd599b4dd949b84e775563db038685992ea72400d1c761e10c129f18e29bc80870003f8584930972a7cb75⟩ (by decide +kernel),
  checkedHints ⟨16294079506892, 10, 0x82ac3f72df03ed7e72adf6faee5760fd1f68954b943ef86c0e13ede1ec93420c2239cfb40078bcfb453cdb7db2278ecfaa487cea98f07eb3414571cfb40003cfb453c32d5f936d81d⟩ (by decide +kernel),
  checkedHints ⟨16294079571310, 9, 0xcf705236db9f602e7b62a05c9e6f815efb6f1d9f5490f9d531f9b40c2239ee38515c7bed066800a9e078001f7da29e136da6bfbd⟩ (by decide +kernel),
  checkedHints ⟨16294345777555, 10, 0x100e2c95c3092785babd5a1ee85f5ff80e838585e7666d9a325d4864b070068e3b0f0cc830ae3f0bc80870003f858492f3add4db613abd⟩ (by decide +kernel),
  checkedHints ⟨16294476855757, 11, 0x1013304f647a55453617aebb55b56b61b15ffeef8257516895c0733ac7e6e83a628f7995314b07a4d5de3f2ea5bd0a9bbc5da576cfe16c4a08324a5f2674a4ea38b2113382534a063405ab2fc97a30af93323fc540fa7c673954fce71c8657223e95be15f99d6386dd4fcd2d9bce8c3e9fcebd2f59a67539367c928d307f3a72ffa5e69fa492173a1fd4d0ce6e649002a5e54f5a79c5f42b75e5d85dc9d⟩ (by decide +kernel),
  checkedHints ⟨16294476979595, 11, 0x41a73fef8013d9bfe9d6b9ff1a7cc6873ff4c70caeb5f709eb753ad85e94daadbb5ab5b744b7f9a1a8880635c752d0ee96dfd9f84b5deaa898e105acb7fcb8a50ffa00a79baa2c1d3147bcca98a583a96a481e3ecfa25e935778f3bf2f65b8a6856e717674963cd396db781a8d2877442eb6b6efac714e8fa01839a50e4c8d235cceb1c52dca8b002b2fc970b6f25372018ee5b8777aa63fd20af90ea63aa18b794d31fa45b74492c6a1c2d3756f95bb96e29001d2fb1716300597a4b8184473dc718e7c6aa67409f44c7fa9802aa9a703aaacbe23d69e296e6856eabbdc9d⟩ (by decide +kernel),
  checkedHints ⟨16294476986763, 10, 0x90be01ce09ecdff40b8d31c09eb7585e9d694daadab5b166ed8bd25f723d8afb29b2aa34a95d45b858aa92b9638a79ba0e98a3de654c52c1d4b5240f1f67d12f49abbc79df97b2dc5342e2ec1365133eb1e69630d41838c734a1d47164226704b55597ce90e75a5d1a00e2ba56f85758e29001d2fb1716300597a4b8184473dc718e7c6aa67409f44c7fa9802aa9a703aaacbe23d69e29a15baef5c9d⟩ (by decide +kernel),
  checkedHints ⟨16294477900183, 13, 0x108b06dde1b36dd16022cdd4b36e952c59f3901a6a8ecdd0c96c7ecc49a15baf0b9565f66371d174b2368052dc930972b2d666d37610996b0ece16a3e7dc257da49e184972e57c3705c53ff787b96b3b391901a380b1c93c37db42c0b4b33e0273e6fed3de2fe6de1eefb6319eaea430ab370caf67e99c62d2d1c7e8fc2f1d9f5490f9d531c22402b511f34fe124cb5849b6b75f8ef5⟩ (by decide +kernel),
  checkedHints ⟨16294477900185, 12, 0x2428db96bf8bd25f723d8afb29b72c4280088f84f36a1f5baf0f7f3bbed842e7cdcdcdda162b5f9428b63a24f0c2666cece464068e02c724f0d0b18cf575218559b8657b3f4ce316968e3f47e178ecfaa487cea98e112015a88f9a7f092612dd5cacb5debabd⟩ (by decide +kernel),
  checkedHints ⟨16294477966734, 12, 0x78707cef0d9a09ed56ddad5b6c3600534294dd84f36a1f787bf9ddf6ce22e50fb36df0d9cdc69f84a01a67a704a8c80a5d839a5590a72a52db2f9a505249e15165b4d11637c618ec58fcc438c5ea68babbc06c51f38fd1c28b401a38e9ba29e11d352552cd9f94fd3f097f274ffe6fcd31c87002cb82e64d44d5775fdc718e0001e9ba29e124c25cacb5c9de5d⟩ (by decide +kernel),
  checkedHints ⟨16294478024078, 12, 0xf0e0f9de1f0e09ed56ddad5b6c361b7057736c2667da6ec1d352629a1486f79b613c35baf0f7f3b0e28497287d9b6f86d65299baa8ba1625c0c602cb7e8f45a44898aef1f97b2dc929bb18cf5752052c1c01a38e29e178ecfaa487cea98e14571c000f14f0925bac25cacb5c9de5d⟩ (by decide +kernel),
  checkedHints ⟨16294478031239, 13, 0x55b88b06dde1b36dd16022cdd4b36e952c59f390cddc976624d0add785cacefdb2fb31b0386cb5e1812d892dd78684f6ab6adb61b4aa15cdbc3dccfbbedfcfc109f6e8ac317c24c24b936d8069bf2fcdda1625c0c602cb7e8f45a44898aef1f97b2dc930972b2d53763d5c37870583088e70078bc5309e1bcdbc3ddf6c055092e4db7c3676723270d0b18cf5752052c1c01a38e29e178ecfaa487cea98e14571c000f14f092612e565ab75c9df8ef5⟩ (by decide +kernel),
  checkedHints ⟨16294478031243, 12, 0x2c5ddfdf36e5afe2f647b25f65362bec06a39f1bafcef0d14c2d7e9cf23edd7e77860b182bbb9271a36892dd7e7427bc34eb6ab6adb1539684ccfb05414d0a79b61287d6ebc3dfceefb62a08497287d9b6f86c0053c3cdd3b3919385bad0b063425c2aef6d1e6fa5531c93f972592a2d0c6b63596e2924f08c67aba902960e00d1c714f0bc767d5243e754c70a2b8e00078a78492dd612e565ae4eef5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank17 : List ProvedWord := [
  checkedHints ⟨16294478031244, 12, 0x4e962f438b95fc5ef4f497dc8f62bef7ae5b012d892dd78684f6ab6adb61b8e36df05414d0a79b61287d6ebc3dfceefb67171424b943ecdb7c3601a6fcbf3768589703180b2dfa3d16912262bbc7e5ecb724c2537676723270d0b18cf5752052c1c01a38e29e178ecfaa487cea98e14571c000f14f092612dd5cacb5c9de5d⟩ (by decide +kernel),
  checkedHints ⟨16294478032142, 13, 0x40150afae5567db9f602f46e7b61d3d25f723daef62bef7aefb9cb7dbe13daadbb5ab6d86c00a685287de6d84b75e1efe777db34cb294cdd5caa8ba16ddf9f7fe7eb68e16ea5ca1f66db12e0630165bf47a2d2244c5778fcbd96e494dd8c67aba902960e00d1c714f0bc767d5243e754c70a2b8e00078a78492dd5cac265ae4ef2ed35⟩ (by decide +kernel),
  checkedHints ⟨16304085437299, 5, 0x26461fea5a400d1c764f0949e40438001fc2c249⟩ (by decide +kernel),
  checkedHints ⟨16304085535645, 7, 0x26461f04a1248fee130c8c3fd48d400d1c764f0e13c80870003f858493c2b35⟩ (by decide +kernel),
  checkedHints ⟨16306032404711, 8, 0x5d8a3e9d024800a9f29788b87eff98015208ae2cfb1cc6cdcde9fce9e4e5f01b2fe9700169c00a9ef17cd3c4579d36d⟩ (by decide +kernel),
  checkedHints ⟨16306269614446, 9, 0x16ca75f2897b4c3f8932f6a7585ebd6c061fe4c6f134e54be05c7fe59309ce002a78a5f87eca249008407847ff2c29d586d55⟩ (by decide +kernel),
  checkedHints ⟨16321124358803, 7, 0x435311633aa8fc222de3b3ea921f3aa638448056a23e69fc3f18494d⟩ (by decide +kernel),
  checkedHints ⟨16321325572381, 10, 0x2127245b97a7f0492fe5339f23f4ffbfe19f9f7c1dae1249726db72b324275c23d70524c030864f1c0af8280673b3f11f82f0e0edda78ecfaa487cea98f828112015a88f9a7e0bc23d5f9e9de5d⟩ (by decide +kernel),
  checkedHints ⟨16321325771159, 11, 0x98ffe01cfd25fa5c94d36d9b1e3fbe0ab8bf32387e23d705fed72add67cfc19fdfdf0cfefeffc4b9e5d36db95949a0b8dae1c1d9d9b847ae0a637f121f07a88e718e97f61d5829f4f97f05e114e0ec0d8b8059702e38c74bfb769e4043e0a0001f82f08a47afc4a6f4e935⟩ (by decide +kernel),
  checkedHints ⟨16321325771163, 11, 0x172a5fdf72c1f3ffbfbf8ffdb6aedfbfbe5c9b6dcac0399cd360ee0bd3742edacfadcdf24a05a5c8869c6b8bfb1be30c7c1c0d8b8059702e38c7c1d4bfb363131ddac1d73f60171d531de4043e0ee0a04170078001f83b82f08a613d3bfdbabd⟩ (by decide +kernel),
  checkedHints ⟨16322097625271, 9, 0x1086b8bb87e24da8bef1764d705b56f80610c9e3815c0ce767e23f84fb6f1d9f5490f9d531c22402b511f34fe1fe7c6fc6f9⟩ (by decide +kernel),
  checkedHints ⟨16322398337485, 8, 0x11137d55da15da13dc9d862500ea067410e2e067ea408b92e031a99c197b471fa3b473737a7f3a79397c06cbfa5c005a7002a7bc5f34f7e586eb5⟩ (by decide +kernel),
  checkedHints ⟨16338086658839, 9, 0x845beadcf611d006c7e1649f3f5407713007b626feac8e830764de40438001fc2291ed26a03bf1⟩ (by decide +kernel),
  checkedHints ⟨16338113137895, 8, 0x1dacc987b0001297c478f59449201080f08fe1584f901d⟩ (by decide +kernel),
  checkedHints ⟨16338113138119, 8, 0x9fde65329901f52a6562a8f6000252f88f1eb2892402101e11fc2b0cd501d⟩ (by decide +kernel),
  checkedHints ⟨16338117856711, 7, 0x40c970d2618253e31c5379010e0007f0b09259a9f5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank18 : List ProvedWord := [
  checkedHints ⟨16338151572407, 8, 0x58b21705dba3d29ee5b635215163540a5fe8fc385c70925873acc8c3fd4b4801a38ec9e1293c80870003f858493c2d0d⟩ (by decide +kernel),
  checkedHints ⟨16338176751962, 8, 0x2c275f0a9e927a6e1301398af90f5fba6461fea5a400d1c764f0d4f70879010e43d0000fa9ef0b09253ab35⟩ (by decide +kernel),
  checkedHints ⟨16338176838887, 8, 0x101adf6dee7027315f21ebf74c8c3fd48d400d1c764f0d4f70879010e43d0000fa9ef0b0924f901d⟩ (by decide +kernel),
  checkedHints ⟨16338179984615, 8, 0x1dacc987b0001297c478f59449201080f08fe1584f901d⟩ (by decide +kernel),
  checkedHints ⟨16338248961479, 10, 0x94455f36e9f59b6dc767340944a846766ef4da8b1c7e0b36a20031cb35a9000e2fb1714a057c0067267ba912ccf83e5b7ef915f638b38a59ab9511605cb95b8ecdb60a5a1a58e09452cf14af9a50399d63d2545f4d8344038fd48050d1fb8e71c62e4806893051073f4738e2900d8b99576802cb99500239ee38c7b4cc5f2d31958aa1fde18b77945532a5124804203c23d4ae29a4b353ebf1⟩ (by decide +kernel),
  checkedHints ⟨16338286448327, 8, 0x400eabe34b971db95b5710598fb5254aea1671488b0362e0165c0b8e31ca2490084078478a7e3e34fad35⟩ (by decide +kernel),
  checkedHints ⟨16338286464707, 9, 0x1002d75545e0ddb580755f1a5cb8edcadab882cc7da92a5750b38a44581b1700b2e05c718e5124804203c23c53f1f1a7d59ad35⟩ (by decide +kernel),
  checkedHints ⟨16338303241937, 7, 0xdd42e559f14fc545e0dd4882cc7da92a5750b38a5f91167481752347b1b0362e0165c0b8e31ca2490084078478a5f9f8db5⟩ (by decide +kernel),
  checkedHints ⟨16338355096477, 6, 0x10384938e830764de40438001fc2297e4f9⟩ (by decide +kernel),
  checkedHints ⟨16338384456605, 8, 0x22c81287d52491fdf4dc2652086a12e89a2df4927565bf08a45ffb89bb68b6ba969003471d93c31d060ec9bc80870003f845249e17eab35⟩ (by decide +kernel),
  checkedHints ⟨16338384588013, 5, 0xe4a64171ae3f0bc80870003f859249⟩ (by decide +kernel),
  checkedHints ⟨16338438335950, 7, 0x25c92af4ecdb6451cc97d13176f36bd50d006d3cbb79b5aabc767d5243e754c708900ad447cd3f86869f5⟩ (by decide +kernel),
  checkedHints ⟨18613320522299, 14, 0x2fdd33e99f18da02dd5e776fdbf6b01ba9d6d95ab5c742b56bfa07f666f3301ace23e96fb82bb3ead5e6ccf7f9d1d0d262c857d67c9b42b753aa93773b03da7cdd1e8b63afdf667b2df7859aa66ed1764d916049aa3e4d8159b83518ce1b9ca5bd96e22d0a07f55accd81d238e11cc97d63b3743a8193733ac7c9aad4b7dc8b2933df0c9a75a25ccf7c3269d6d76d959d581d40cf95047333fb1c59e67bc9b00023ba5a4a14b128c0e7f29004e8b2fb17c88d20c25a702dc6a000c1d8ae1ce00073b15fa39c728b2a368929c526b3ac2fa406cbfa5c26802cc01a97ad3e23e69e7a723e01744bd2e0000a5f11f34ffdf71155ad0add40529d19d⟩ (by decide +kernel),
  checkedHints ⟨19165896116078, 12, 0x840cbce3541bf5d9b5f76c46cf22dd4828db7fd32887efe53fbbe82985ca39855e4c2ee3f4206b8fa07f790589b03585b6d92a42f576139b4aa0a87de1f7037c7ec248a5f12b612825574a8e61412a32d5654cdee67b5dc4dde6016aa3b374c9316a4b8741e76338316e3eb1f99d8551a82f4d831bf2daee26c496c43a9022d31cb36e903a4016f49736300c5bb25c195251e862fc250630c602b90f31d8551ad501f4e52868052dc2b7b2ded7713651608b0b97c10ca8cbf4ced487c69a72a4003393394998b115c59f639e9c8f805d12f4b8000297c47cd3d8551a82c0abce3586d⟩ (by decide +kernel),
  checkedHints ⟨19166043210679, 12, 0xdcf0155cef88d0ab0340126af205cec0d0aa236bb65bb7ad80d8f9ae7637ec8fef076032b9d2f31a63930d473efd3585b9dd2b0dbc2e1f7037a3f1a4737cd1f426595bf4db9d8dfb0ddfaec46c34d52bcd22bb336b3b0b07f5a6f45a4dfd439ddbe89980369f17f7b7d13f48fef076458a2d854d37c62131a5164fa808ba8ae45758fb1c6aa67cba59a21300ce15339f22b8b3ec7e9af9c1e72523260422679cb9a5a684691869fa67468791cfa56f85758e6e6f4fe74f272f80d97f4b800b4e0054f78be69fd3585e16e761b579c9d⟩ (by decide +kernel),
  checkedHints ⟨19184283767655, 10, 0x10614376237ddbaeb1a81b348b99439379b49856bf341a82be0456facfc9c1ac2e8b0c97470ceba3b37454d47cfa7f60cbe045963f33f26458648a99cf9c7d8e1f59cf952167d8fc982da5f0dcea67c90759d1c7e8e112015a88f9a7f2585c1b1d75a875⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank19 : List ProvedWord := [
  checkedHints ⟨19421060795293, 9, 0x4f689680519e91fbd9d80cd40b9347949b8eb005aa8e079b63c0b9360733f4d8448056a23e69f02b0b7c80b7bd29d⟩ (by decide +kernel),
  checkedHints ⟨19575393196603, 15, 0x3b3c01898185a14eaff694ef0ea4ddcee3ac97d5dc1d4e7f677f73bb073f9b3ffda4bda1467abbfbd9dfef64cfbfb73bbbab7ed94ec06bb2f849ff033d76d0a0576d0b13d616a4000339d684d0e7033ab5a15850a20eb4a224ff756b42b0b13de9e8f7673d85769393a7ebb4eb4eae738c2d8534bf51d9ba22f2273f9203a3ac700d28726e6758fc96155a96fb0323e5fe8e19d6c7e49d599ec45be713991314ceabe9d686354571f92006d3d57d3adaed3ab01a4e7d62e195125df3014868e71fa3c16d2f86e7533e483ace8e3f47fdf4a2ca8da24a7149aceb0be901b2fe9709a00b3006a5eb4f88f9a7f255ab0b42ff6fb5e1d01779⟩ (by decide +kernel),
  checkedHints ⟨19579971077047, 11, 0x36be3aec6d037eb9d16dceedfb6bd613201a4c48f80d2ed8eb2dbd1db76c23a8475aed7ad80d8698ccbb4de8bb9da4d9a507cc2c25f34a0859000399c8afb1d63dd4d4457e6245bf74952019fb354826717390b88ae2cfb1fa6be7079c948c9810899e72e6969a11a461a7e99d1a1e473e95be15d639b9bd3f9d3c9cbe0365fd2e002d380153de2f9a7f4d1163ae4ecf529d⟩ (by decide +kernel),
  checkedHints ⟨20027529757621, 8, 0x606d37cd2c1a57aac0da1701b1da6e4f61a2e7580007b4de1713c349ae35⟩ (by decide +kernel),
  checkedHints ⟨20577279411127, 8, 0x83d585f613753723664f8b935206c714e4f635029ceb0a2b8e00078a785c4af24d779⟩ (by decide +kernel),
  checkedHints ⟨20577531069367, 10, 0x41eac2fb91b09ba9b34b07576750ee94d6b7727b01aa530a6939d7135c8526a42a471c0d8f4914e4f7798240a5e7b83b0286cf9c70bcc71c5214571c000f14d273ae2446af24d779⟩ (by decide +kernel),
  checkedHints ⟨20777984039483, 9, 0x823b3ef8534299167e7665fce14d0b89b9d83359345322e85dc9aa62e1671179367591f8680dab8e31c490134e0509cf8a5fe978a71309014a7779⟩ (by decide +kernel),
  checkedHints ⟨20784444475111, 8, 0x13cc6992ba8b4d37342904daeef9815347f21a5fc1f121921670bcf33e71f1229a4cd4d510063b52155033d163a82670a96c71671480416f2f8c7b8e001c5b69f0cf14e24124d779⟩ (by decide +kernel),
  checkedHints ⟨21105634445109, 7, 0x84f4280c7b13d65ec27aa406c7c140003f05c4c24a6c0d⟩ (by decide +kernel),
  checkedHints ⟨21122697134821, 7, 0x10c6ad37a2d73126eaeecc526b90bcc71c000fa4f76c271ac75⟩ (by decide +kernel),
  checkedHints ⟨21334200288999, 9, 0xe2f5fbed9b0a95be694064cb1d8514e282b9b30015b8a58504c0b6bb02a68fe434bf83e240bcf33e71f1229a4c7680c1cd281cce290a2b8e00078a605614124d485⟩ (by decide +kernel),
  checkedHints ⟨21334233712359, 8, 0x112b80b2dc8997d4bb99d6380d9767ecb704c0b6bbc2f65f0caa99f2402170739c7e8f498324cdf4e063380b1f99c22402b511f34f814124d485⟩ (by decide +kernel),
  checkedHints ⟨21382770152295, 8, 0xe280a4d4a759266b93228a585e260c974742ed839a647cefc5214571c000f14f2706e243aeb5⟩ (by decide +kernel),
  checkedHints ⟨21490180889837, 8, 0x4b4c1c9ae6fae5761d54cffe6855c6b3f2685d16198b6858fc9a16072e4b814ce0f3b2f9c7e8e5124804203c23f93098eb03abbd⟩ (by decide +kernel),
  checkedHints ⟨21490247474413, 9, 0x1072e0a16b9e4cf5beb95d84f285cd5737f773ee5aeda13ad1793bbee13a16635acf5452668ff9a072e4b814ce0f3b2f9c7e8fa2baf739802e8ad10b62719facb9e765412c6796700239e6ace099cabb7388add0afaceb9c4333f3019f225e5fc67fa712404338139c54f5a79449201080f08f0bf7d17933ccf581d⟩ (by decide +kernel),
  checkedHints ⟨21490249504487, 9, 0x3d99093a63f5db0996ec07b56b76b313025324d9c01b3816e674adeb7a64a1280f4e02582da3e0c197c04adf99d19c7ac261e6c8f4fe4ba3d6f53a1d31338113e678beb7af3d3e35533a04fa263fd4c01554d381d5565f11eb4f1eb3cb8d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank20 : List ProvedWord := [
  checkedHints ⟨21499538545211, 14, 0x272e9ef816fdad7347d589853c9a1713b5bbcff6f0edd549b8eb01174574b7f6fdbceeca77ed61c4faf99fec6eea6c66e46d1761692919f9f612dfe5d53fff6f0ea1f62bbdad812f419eaefef677c3b03ce313ecf8a7a7b090a21a4e9ec2627b89001ae9e88b09267d33ee9ec2627a63d1eec1852df742ea40c8738a3e483a491c714864ba3a176c1cd323e77e29fdf4a4195497cc2239c63dc7002216d1c5c00a9e078a7938984ff6fef4faef375405⟩ (by decide +kernel),
  checkedHints ⟨21499555256891, 13, 0x2070edd58ddd4dc8d8cdef342e61ab38045eabc3a0bed0fbdad8aec61897a4be28617c0549e8cf577f7b3bfdec8eb5b8af8a438b897f1229ffff7baa4dc759cd6cfae639ac1cd287500b1f99c520d165f34a7161638a577d614b7dde60a90b38a667b116c2ca44d13125f1a4289b44d697c82f66f983c73dc729065525f3088e718f71fba80d01113b19fa20cb84d13400a97953c0f002216d1c5c00a9e07f7514e261202f0e9f529d45d⟩ (by decide +kernel),
  checkedHints ⟨21504124388279, 8, 0x39de0c6dceeeead7ac00b576c2677ec06d1a046963b0bd360152167d8e5124804203c23d8584e4e94ebd5⟩ (by decide +kernel),
  checkedHints ⟨21563963050537, 14, 0x128646ff4f8caa17f5a0a1713bced6ff6f0e94ee8da4dc75802ba8ba5bfbceedfb667f653b25f38f0cf577f603be1d875543edc77b5b15dccf2cbe7723372368bb03ce313ecf8a7a7b090a21a4e9ec2627b89001ae9e88b09267d33ee9ec2627a63d1eeca942667b116c2f240347c97efa2903eac1cd296d0b1c53c9a160c8738a3e483a491c714864ba3a176c1cd323e77e29fdf4a4195497cc2239c63dc7002216d1c5c00a9e078a79309c4ff6ef27d7f7b75405⟩ (by decide +kernel),
  checkedHints ⟨21593192471789, 8, 0x857363ec3ae5760ad645c2742c3b3e97c37b2d6072e4b814ce0f3b2f9c7e8e5124804203c23f93f3ae367981d⟩ (by decide +kernel),
  checkedHints ⟨21593326689517, 8, 0x19e93ae7df07906f41adcfb96b31ad67aa293347fcd039725c0a67079d97ce3f47d1404b1cbe852ce0215f59ca249008407847e8bc99eb3c875⟩ (by decide +kernel),
  checkedHints ⟨21593328719591, 9, 0x403a43d388cf5bd1ea069733a338f576b22e135cc1e6c8f4fe4ba3d6f53a1d31338113e678beb7af3d3e35533a04fa263fd4c01554d381d5565f11eb4f1eae3679⟩ (by decide +kernel),
  checkedHints ⟨21593393798381, 7, 0x50b06be9cf9be9d01cb92e053383cecbe71fa39449201080f08fe4c243acf5⟩ (by decide +kernel),
  checkedHints ⟨21593427352813, 11, 0x93d52ebafdd8fb95dc0ec27306f68565f72d73d73189a45e88f7ed609c67cdce44c000739c7d8e072e4b814ce0f3b2f9c7e8f934213426a90b3ec72892402101e11f9379333b3cd2efce875⟩ (by decide +kernel),
  checkedHints ⟨21608361106669, 10, 0x100369c688ec26b9b1f72bb81d80f06be01d159fd679e55acf5d16d3603d40d2e6746756b3d645c26d9a6415407b56b10b802d3269f2670de835c908983aa670de81600aada786f41a9769f1aa99d027d131fea600aaa69c0eaab2f88f5a7cf571b3c88ea0d⟩ (by decide +kernel),
  checkedHints ⟨21609078195943, 9, 0x181b1400b1d8514802605b5ddf302a68fe434bf83e240bcf33e71f1229a4c7680c1cd281cce290a2b8e00078a605614124d579⟩ (by decide +kernel),
  checkedHints ⟨21672465564599, 6, 0x128a1222f130e2a0f88cf02ca249008407847c263af35⟩ (by decide +kernel),
  checkedHints ⟨21672517487207, 8, 0x3bde02aa9ff6adb46b9df3cf823549c1605c260048e3e0b6369d1449201080f08fc16933cd4eb8d⟩ (by decide +kernel),
  checkedHints ⟨22487113597879, 11, 0x10f2dad47935dd8fb0dd88deb682c4afb7615ecf539ef7af9761b9b1a31a06ba3d46d3e6175a7da4ec00bb577caccda6edbac0e9456852d6863e6500e49d0c7b8fa28d23f341f390aface24809a70284e7c52ff4bf45649f30ba3ccf57de875⟩ (by decide +kernel),
  checkedHints ⟨22497791723323, 12, 0x2f9a7626631bfaf68be97afe0085c897eae357992b9d673d800225fac0d29ae3524fd80ceabbbef6c6a0b2decff626c3a0ded44bf581a535c6c9532b598a49d675c3ee06d79815dea4b95dec6be9c293160adecb7b3fd72a93ee26f7b800e9673dc7ded8d2e5fe9616d1f1a4269a3f71f07cea01261cdfbdb12404d3814273e297fa5f9d512e35797ea53485⟩ (by decide +kernel),
  checkedHints ⟨22499730084711, 11, 0x1006ffc1d626a3530a26c9569db2ef57668d8bd5c9d511b0ddd7594be034564c2f6cad1aceace9456852d6863e6500e49d0c7b8fa2d2f759a2b99afcd42e3cc57fec5f2bfe2672bfe2ae22b742beb381d325ca844a1c48fcd5f4f8ce7480867049002a5e54f5a78920269c0a139f14bfd2f13f7d1592b3add43aeb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank21 : List ProvedWord := [
  checkedHints ⟨22736507112349, 10, 0x767c47f01af63405c6b8e0007b261b405bde94eef37ce35⟩ (by decide +kernel),
  checkedHints ⟨22787297971099, 9, 0x401e4d777d00c91e7b92aa3368bb650f4326b935d9559f1b4bfa9b26a2666c79984d49d22960f93593062cb9cb973aaa552167d8e24809a70284e7c52ff4bf26a26f90ebbceb5⟩ (by decide +kernel),
  checkedHints ⟨22925743623837, 9, 0x135e019af6adbbfaee1b66bb324cd1c529859ff8de970000e00297c47cd3cdacd51e779⟩ (by decide +kernel),
  checkedHints ⟨22967076946615, 8, 0x12e7876879d1773b1a830ab370caf67e99c62d2d1c7e8e112015a88f9a79247901467579⟩ (by decide +kernel),
  checkedHints ⟨23008438420023, 9, 0x10d4cfdb337f563cca25cc22d73fbf6056622b80d02cfe3a0006d3e19e0007f8e88afda6d6f919d⟩ (by decide +kernel),
  checkedHints ⟨23010315410589, 9, 0x80599be08991744af1ac046963c8b2892402101e11f42ef2d3bf57da9b5⟩ (by decide +kernel),
  checkedHints ⟨23010316131565, 9, 0x1cae45f45eae6fae57683676642c846b38398042beb3c8a09de5a6c3b919b45dd4de1608cda5f38f229261c5810a72e4ce199639449201080f08f91413bcd3581d⟩ (by decide +kernel),
  checkedHints ⟨23010318290157, 7, 0x81d982a5b1c000fc9a09a6bbc875⟩ (by decide +kernel),
  checkedHints ⟨23010349161709, 9, 0xd6704c6a6b03bdc8cdd4da2ee9ba3eff6642c846b38398042beb3c8a0969bc2c119b4be71e4524c38b0214e5c99c332c72892402101e11f228269ac0eed5⟩ (by decide +kernel),
  checkedHints ⟨23150098126533, 6, 0x8195d6db4ec641b55dabdae36920caf67e99f24348e3f4708900ad447cd3c12c3485⟩ (by decide +kernel),
  checkedHints ⟨23276062377783, 7, 0x428770fb81b64a3be0171ae38001ec951dfab1d579⟩ (by decide +kernel),
  checkedHints ⟨23284115441207, 7, 0x13ebeafa5505ce87e8ffa9361f563ac1f74a81f5526c0b8d71c000f64fd58eb8d579⟩ (by decide +kernel),
  checkedHints ⟨23288058287847, 6, 0x80d595155d1f9308900ad447cd3c9343485⟩ (by decide +kernel),
  checkedHints ⟨23680600900505, 9, 0x21357ffbf8db9ddd2eeeacee912336226be7a6e0585200a67a96c70003d8544df36d77929d⟩ (by decide +kernel),
  checkedHints ⟨23681674644375, 8, 0x208bb757ed6bd7dd000533d4b638001ec2cb5be77929d⟩ (by decide +kernel),
  checkedHints ⟨23687056661741, 9, 0x2735698955cdf5caec95b3e50ba2e3af8b0097930e2c844ceed0615d6392458dd5197fa3f265124804203c23c9342d3581ddaabbd⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank22 : List ProvedWord := [
  checkedHints ⟨23689270729965, 10, 0x10ee466ea6c26d176002524c5cc23385e539f467d17933d777dd0b22b90b4cfcb414990a59f19c3a8ab822b742beb3f267ae8b06ab9bfb96b16375465fe8eebdf26b9c4333f3019f225e5fc67fa712404338139c54f5a79449201080f08f0bf724cf5a6b3ced5⟩ (by decide +kernel),
  checkedHints ⟨23696438069909, 9, 0x82b589b7377323600533d4b638001ec2df28babd66aad5⟩ (by decide +kernel),
  checkedHints ⟨23698579786653, 7, 0x200cf497bb3b002e35c70003d9202df253b7bd⟩ (by decide +kernel),
  checkedHints ⟨23698586078107, 9, 0x107ccd5169b0ff60e5266db6b7cef253ac9817ce777757ed653b0be7a6e0580458059f639b4b1a67c53f4000f35eec2df36d57aef289⟩ (by decide +kernel),
  checkedHints ⟨23743358567723, 6, 0x7b3f88ca0903ff33ff48f7f030ab370caf67e99c62d2d1c7e8f13a0448056a23e69f13a4979d⟩ (by decide +kernel),
  checkedHints ⟨23784478870045, 8, 0xecfd6dfd9f0189993f563af1305c6b8e0007b27ea80a53b3548fd⟩ (by decide +kernel),
  checkedHints ⟨23789847839287, 7, 0xfd60be745c7589d31feccdfd5827571f1ab6835e8001f9dbb26f901579⟩ (by decide +kernel),
  checkedHints ⟨23791457666871, 7, 0x433301acff56877458165bb77733784112015a88f9a7a8efd501579⟩ (by decide +kernel),
  checkedHints ⟨23792349945069, 12, 0x4b314bf076f4fffd21bdc8cdd4d84d84a21b4bee67603d6b3fb9b45e4cf5febdbdddf722e8592a2b90b4cfcb414990a59f19c3a8ab822b742beb3f267ad2fb1dfbd1603c837a0d737f72d601260fd09303125f14d31c92006d3c9307eb1fbdbd8b1baa32ff4775ef935ce2199f980cf912f2fe33fd38920219c09ce2a7ad3ca24900840784785fb9266767aff5a6b3ced5⟩ (by decide +kernel),
  checkedHints ⟨23792351976685, 13, 0x142c841980b1d4493ee835cdfdcb5f2759f1daade95fee1ff6115d22fe6baf6185b59f77da1699f968293214b3e338751570456e857d67914923d67abb5a5f63bf7a2c25b55feccec17381295bdc2cd204a0616119f99c923d4fbbdbdfebbbeeab722c0edebcf5d7b01ec4931fa766f1f71b9da4986b2eb21b09ea2756d057e0fd02632a5fdbd9ea1565bb01ed5addac00921bd99d3699df1a533af3dda83cd33a1bd24835cdfdcb585fc2260923d60fd6cc1260624be29a638f524a74006d3c7a9260fd63f7b7b26aade8f58314e2f80d74738ef3d75ed3a1d31338113e678beb7b87fdae710ccfcc067c89797f19fe9c49010ce04e7153d69e5124804203c23c2fdc7a9266767ab8dfeb3cd35⟩ (by decide +kernel),
  checkedHints ⟨23807384362221, 9, 0x110b0669eaad745b4d9859a40940c2c233f33924fbb55b916d9a6415407b56b19a06aa9802c4906a5da0c538be035d1ce39449201080f08f24cf571b3cd35⟩ (by decide +kernel),
  checkedHints ⟨23808101459255, 8, 0xdf513b4af3ff6f567a60141bfd99b89bfab0015264e863dc7002216d1c5c00a9e07b2405be579⟩ (by decide +kernel),
  checkedHints ⟨23812044296871, 7, 0x10ccc06b39245aa4ea4d82368b5ea68fdf11b5aaa4eeda1ab2a2aba3c8ef2769767ca3f45ac22402b511f34f91d24d0d4ed⟩ (by decide +kernel),
  checkedHints ⟨23813744888473, 9, 0x8f43d7260124c2df28981705879e1651f768000f615137cdb5de6eae35⟩ (by decide +kernel),
  checkedHints ⟨23818031467421, 9, 0x41e897bb3b23f65f773e9bc0ed32726c2e35c70003d92c2df202ef253b7bd⟩ (by decide +kernel),
  checkedHints ⟨23818031498013, 9, 0x8636d2eeeac8fe52ff970c9ee466c6772d0274171ae38001ec9616f90178777929d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank23 : List ProvedWord := [
  checkedHints ⟨23818039856023, 8, 0xa6f6171dcdbff68bb1da000369f0cf0003fc7585be77929d⟩ (by decide +kernel),
  checkedHints ⟨23818119748845, 10, 0x43b919ba9b45d8160bca15f119f933d777dc8ba1679c0156bd4f5397c8adc37bc96ab2d639bb3b67ff35d7b24d0b4cfcb414990a59f19c0abb19c2fd8aea9f0874be0456f8972ae00b169700ab78add0afacfc99ebf516d01398a9e1bd24b5596b16375465fe8eebdf26b9c4333f3019f225e5fc67fa712404338139c54f5a79449201080f08f0bf724cf5a6b3ced5⟩ (by decide +kernel),
  checkedHints ⟨23819105209239, 8, 0x18e9aad2eee63768bb4de076993936171ae38001ec9616f90177929d⟩ (by decide +kernel),
  checkedHints ⟨23819105209243, 9, 0x40326f73ed466e3768bb00648f29371d6226be7a6e0583b4c9c9b0b8d71c000f64b0b7cdb5014a7779⟩ (by decide +kernel),
  checkedHints ⟨23833068078007, 12, 0x1de8002cabf7ea8cee957edeb78013378edf3a54674454abc36bcc16401497117c74790eaefabe3bdcbf6c8dd4def30caed4c1be8f2c2f8ec29939f117ac2830a1befd5c6dceeeeac13ae9be3b3371363cef9b0da5f0d1f859c4585b48531ccaf29f399d19d850ffef4db32a5fba952ccf8b3fefd85d489af32cfec7167f1d1170980b0131c87000369f0cff3f7f7ec0082df92f323e900d9c497b4e5be56e5124804203c23eb9fc7585817eabf68cead5⟩ (by decide +kernel),
  checkedHints ⟨23833871254421, 8, 0xb2af92afe957abe1bd9f1d7c00b8d71c000f64af50148fdbe579⟩ (by decide +kernel),
  checkedHints ⟨23833871256339, 9, 0x4db731d4ac8fa6f53efd7dacb4afff74b189be005c6b8e0007b27da80b7cdb5de579⟩ (by decide +kernel),
  checkedHints ⟨23833871265075, 8, 0xdf405f3d3702c02e35c70003d9202df36d779e9d⟩ (by decide +kernel),
  checkedHints ⟨23880679558507, 6, 0x10a5d9b136cf8259313ba3671813ab8e0d238ec9eea171ae3a1fb0000feeac904c75⟩ (by decide +kernel),
  checkedHints ⟨23880730220263, 7, 0x2f99a585ab3f47e8d595155d1c5af269d614170c7000369f0cfa3f422402b511f34f16a49fed⟩ (by decide +kernel),
  checkedHints ⟨23880746993383, 7, 0x2f9869775e4c9382e00da7d1fa2d6112015a88f9a7f7504bd5⟩ (by decide +kernel),
  checkedHints ⟨23880797263591, 5, 0x36d061566e195ecfd338c5a5a38fd1e476d2ecf947e8b58448056a23e69f23a49⟩ (by decide +kernel),
  checkedHints ⟨23880797324215, 9, 0x20276c17b37f4ae1fedcaf0fb0ccc06b39245aa4ea4d82368b5ea68fdf11b5aaa4eeda1ab2a2aba3c8ef2769767ca3f45ac22402b511f34f91d24d0d4ed7aafbd⟩ (by decide +kernel),
  checkedHints ⟨23882280032439, 7, 0x517ca7c10bb6aad541ee4dca7b9f0c90001e49a1ab576af35⟩ (by decide +kernel),
  checkedHints ⟨23882464365463, 5, 0x166beb7728bb1da0003d85be779⟩ (by decide +kernel),
  checkedHints ⟨23882514635659, 9, 0x10c4c72a3af7255466d176061352748a583e4d64f2a1a547f63a176c1cd323e77f9342a5b1c000fc9bc944c750ebbccd5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank24 : List ProvedWord := [
  checkedHints ⟨23882815854775, 8, 0x10041e90dc9b63fdb2f8648000fe4ff5a1afd79aad5⟩ (by decide +kernel),
  checkedHints ⟨23883051194830, 7, 0xd74748c9a82e8dc75f424bed2ba4c97520420fcc7b1b93462c799135174738e152d8e0007e4db1a82d35eed⟩ (by decide +kernel),
  checkedHints ⟨23883051194842, 6, 0x8527ab26a53d092fb4ae9325d481083f31ec6e4d44984d4db59359318b1e644d45d1ce3854b638001f936c6a2505⟩ (by decide +kernel),
  checkedHints ⟨23883088518022, 10, 0x107ab46f35ecda60ad546f6be493e6dff9b6c7dcb5d0d803b55cf35e4ed6d75df5955d6602f35aa033547d1a09dadc9b1162167ab46824e451fd1a9570fbdade6618fa5f49bc9d8d8139d8ce0215f59d26cdcde9fce9e4e5f01b2fe9700169c00a9ef17cd3f46825c779a87549d⟩ (by decide +kernel),
  checkedHints ⟨24305431066807, 11, 0xbb7012b9b679bea4a00a4f36df584b5569f77db6ed8b1c5dfea40fe5a36dd96858d2d62ecf3fcd240cae84ff36dda4d1305dff5db606b77c5d88519b2b799bfcc24935cdf5ec84ae03f2fccf336145fa7d62e4c80fa7c671f30095ba33f33e2ed2687b84cca8059e922754971ebb6c10b80b2dff2f49fe666c0cabd2e0415cb30b3924026814bc92e3d76de483640073f4738e49801109901197288888678a5e07d27f9c5d9e4aad0d⟩ (by decide +kernel),
  checkedHints ⟨24316897841626, 12, 0x1012fa6fd2fd69be9c029ae53b547b2bb09f66bbbebe1e08b0698b37328a6216a6aa3f4d885bf3442d75547a488fb79bd218b467ff342b35c7a4e658ae0afb48068fd37f34352f4feb388525fd4dacfd369229c4b1fd69b02a204e70c72cd6a4532a48c8748e382511354859a91751c768fd36b39d3210b3520d8eb1ce31b4f1fa8057ea42cfb1fa6d2592235d481a6e8e314532f32339163e094093126a2e8e71fa6b252bc67c0a4b8171c63b260c9810899e72e22519f94d85758e5124804203c23fa68a6938901d4eddded75⟩ (by decide +kernel),
  checkedHints ⟨24406573937006, 12, 0x30d39df91800e7592356b991e88d875876c4ffcf7fe091487b3dddeb91ecc7676759be33e8261974166497592d0cb908cbf67d5ba9d60ad64717341f99796e09c48a61af72336171862b2605d3d9b128c80b1c373ccf9c7c482510b802a471f63b47c900d2e8e71f13228a4bacd2c7c002a78a64561ec6ae1ac01638845479145389a341c5810a72e4ce199638a63a0c1c532892402101e11ec99153a975049cef2ed75⟩ (by decide +kernel),
  checkedHints ⟨24408423138099, 7, 0x2537f57eb911b2ab0f3006d3f3ac22402b511f34fe149ae350ed⟩ (by decide +kernel),
  checkedHints ⟨24423480575285, 9, 0xd967664d975dc7bbf62693e9bc95caffc7bc4e67ce92a0920269c0a139f14bfd2f5e485deac349ad75⟩ (by decide +kernel),
  checkedHints ⟨24442753060411, 8, 0x412a804d7559e7eac328be089eaa9574a8064d44cf3336a3601f56c744e4d8183b265124804203c23d13899e7eac0d⟩ (by decide +kernel),
  checkedHints ⟨24442771412539, 8, 0x2012767545c8b84c11328dbad15a87eeb527bbdd8c6062c318e8e71d46d2603214c349839449201080f08f44e2e92767679⟩ (by decide +kernel),
  checkedHints ⟨24540814226523, 10, 0x1c5f54bef20fab67dc1ee2fb26df8d82611a30734a1b433e4d3d460e31d4514ce2e53e04e5c1286e75a5ce914ce00715d2b7c2bac73e35533a04fa263fd4c01554d381d5565f11eb4f515134bbad4f9⟩ (by decide +kernel),
  checkedHints ⟨24616880505271, 9, 0x24f712be0cbeb7c3aef5ee6a6c26c4b3280e2ec1c5312404d3814273e297fa5ec90eb0bbcba7c935⟩ (by decide +kernel),
  checkedHints ⟨24627389924069, 8, 0x20516849ab9000adc9b4da926d76648dad262e6ae51308bd0003c9b4da9249ad35⟩ (by decide +kernel),
  checkedHints ⟨24627558631211, 8, 0x327fc8a2aa4a875657e06af5254cad36c6612fdba2b2f577fa5606dcac1aba460e298920269c0a139f14bfd2f44b8d5e48561d⟩ (by decide +kernel),
  checkedHints ⟨24627573818663, 6, 0x1032a06564ad36c3cc0989bfab2aa2a38348e3e240d8e0007e24124d485⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank25 : List ProvedWord := [
  checkedHints ⟨24629698258283, 7, 0x4b2c656cb49565dd36c19647fb976a336071760e298920269c0a139f14bfd2f64bb53e485⟩ (by decide +kernel),
  checkedHints ⟨24681455841646, 10, 0x100e743ba018939d64d722375d6a9c3f7d73e5d24bbe26465ff1fe4b594032713fcf723364d5d5f3dc3f69993a0059da92a3ff263789f54f54e6417e7b87ec3a904eae38c52da59fea41a471d0564ff200c764c002b8526052f417e7b87ec022063dc702107e638001e82b27f904a7539d0ed⟩ (by decide +kernel),
  checkedHints ⟨24685595816302, 13, 0xeefe2bdf15f62f74ffbdeb91ef97673cd2c5573b5b1bf72bb11b0eb0e7812a8a53af1fb15ded6c1b13e00066f2df1229a5ef7353633673bba803242cf228a7074c6d3ac31a34a299cd0b1d9383b22e3ad9f94e0fbe70c7a5ec531e959fc68997a6002a78a5e07cefb3e35533a04fa263fd4c01554d381d5565f11eb4fc1d64e0dc49f2bcd7531d⟩ (by decide +kernel),
  checkedHints ⟨24685599998830, 11, 0x815ced6c6fdcaec46ebac4ec32b13dcd4d8cd91d54ea7c868a8e82b270753ae3ad9f94e0fbe70c7a5ec5344cb18002bcc79df7a9858e47e12959c0015e6390f83a105c01f3bec490134e0509cf8a5fe97e0ea0ac9c49f2bc875⟩ (by decide +kernel),
  checkedHints ⟨24688392674541, 8, 0x63369fccdb51e23b4f47ec57fbfc05bdda552a9b6f1ae900447d6f77b624809a70284e7c52ff4bc7a81f4fad35⟩ (by decide +kernel),
  checkedHints ⟨24688466341101, 9, 0x436afd6c013cbde5f74bb72c0798e6ffce9b6ed59cec3ce052497f25d1e9308900ad447cd3c127d5277cae3505d⟩ (by decide +kernel),
  checkedHints ⟨24696270251307, 8, 0x47bd89da7d90f77d90f77e9b7b946a73b19595f32a7f79c69cf60534cac95a6d96d071760e298920269c0a139f14bfd2f64b8d61d214f9⟩ (by decide +kernel),
  checkedHints ⟨24696284906773, 7, 0x4654959664fb2a4a995a6d8ca00d8ec9290001ec9c49f24d485⟩ (by decide +kernel),
  checkedHints ⟨24696284914759, 7, 0x4f38312657158a32b2569b6c95bbe3e70348e3b24a40007b2413893e485⟩ (by decide +kernel),
  checkedHints ⟨24696287004519, 6, 0x449773237955b7f77e4ad36df381a471d92520003d9209214f9⟩ (by decide +kernel),
  checkedHints ⟨24696551246707, 6, 0x49994fd722365562554d0a7b991b8e830714ca249008407847b24f90ed⟩ (by decide +kernel),
  checkedHints ⟨24696551254387, 6, 0x27d0e731fae446caac6577273b8e830714ca249008407847b24f90ed⟩ (by decide +kernel),
  checkedHints ⟨24698216469351, 11, 0x20d773eca32c7cc5569db2ec01928d6b911baebb2c04b5e9bcb703cb75dfa2946bdcc8d836704cec939305afbb2617b6567561c5d83d2f62994df4fea638a02e7649b2f34e2e62aa232e31600152f2a78a5fe97b251a9f21d75a935⟩ (by decide +kernel),
  checkedHints ⟨24698216998251, 10, 0x807971dc8752157946a33673b35b23541b11b0eb024d834577b5bb2c014b070068e38a428ae38001e2924bb5b6abc90b5d4f9⟩ (by decide +kernel),
  checkedHints ⟨24698224759149, 11, 0x40c69f7e875d6ba2ee7623b0e8dff7d24d626cb5bf9bf3a3f57ff29f7e4ac5569db2ec2cd5c88dd75fa63ce272e36704cf5be8000a97bc5fc982d7deb7d85ed959d586552980b764a0005bac5000b744bb501c97ca0cbf2cf8ce7b402d3885c0134153f69f0cf63f4a6fa7f531c50173b24d979a7173155119718b000a97953c52ff4beb7d46a1d75ad35⟩ (by decide +kernel),
  checkedHints ⟨24698350626155, 9, 0x21498046f7242a3519b39d8f968f832ed72ed506c46e17a73e5e68ab2559765b48d706d45db41c5d838a624809a70284e7c52ff4bd92ed6da90b5d4f9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank26 : List ProvedWord := [
  checkedHints ⟨24698358482747, 10, 0x200e558751a9aed06c46c072d0bdb6b656ed61ebfb6bf155630657fbdfde32b1564adb435748c1c5312404d3814273e297fa5e89b6a42af28d77ad75⟩ (by decide +kernel),
  checkedHints ⟨24698358808923, 9, 0x99665d8016d446f728d466c7b61798da14a35c1b32595524530bcc71c000fa4a251adb5aea7ceb5⟩ (by decide +kernel),
  checkedHints ⟨24762664881381, 8, 0x206552d06f4132d601b1c1283dc900007cb504e269af0d⟩ (by decide +kernel),
  checkedHints ⟨24788715773165, 11, 0x78751004981d4aa6dbe1b15de57155126b9beb95d8115df9a06b39268576ba2c2da163926ab742c05cbbe6002a7926bb55ac18a717c06ba39c72892402101e11e4976b09a6b03bb5abbd⟩ (by decide +kernel),
  checkedHints ⟨24788731501805, 11, 0xf0e95f94fbe70e56b1544ad976ebbfadd5701f9a2e6119c1200e638ff9a06b38268576bb5ba2eaa28ad7d42002a7d76826ab6ed600f4e8c864963825c900d2e8e71e850e2c844ceed0615d639449201080f08fa1412ad4db69a90abbd⟩ (by decide +kernel),
  checkedHints ⟨24788782357741, 12, 0x191f00275a29267a98eed6eefbaadc2742d5b0115df9aebda1699f968293214b3e338751570456e857d6724bb536db9f7a2f1a7af838d071ad5737f72d6843b49d31f4e98f85fb926bb55addac18a717c06ba39c775ed7388667e6033e44bcbf8cff4e248086702738a9eb4f2892402101e11e17ee4971b3d4db69aaef679⟩ (by decide +kernel),
  checkedHints ⟨24788782877933, 11, 0x21e728dd1887b23df2effb604c69e5c6ed6a6eed76a364c92af0d9b6c57604577e681ace49a15dae8b13a24d56e13a163d42c5df300153c935daed60c538be035d1ce39449201080f08f24b8d9e69aed68f2bbd⟩ (by decide +kernel),
  checkedHints ⟨24797023963801, 8, 0x119095fb664f865616fd160b7ea39955e559f58f8944806c74480007a27136d66add51ed⟩ (by decide +kernel),
  checkedHints ⟨24797292399511, 9, 0x199c004d6271b6eafdaeaa4cc0b381b1fc74000da7c33c000ff1dc494ecd5be779⟩ (by decide +kernel),
  checkedHints ⟨24829589850525, 6, 0x80c5882df3a8921eb5c824809a70284e7c52ff4bc7a955e5d⟩ (by decide +kernel),
  checkedHints ⟨24831381938393, 6, 0x26ddcff345b42c744d0b2131838a65124804203c23d13091ed⟩ (by decide +kernel),
  checkedHints ⟨24845594001565, 7, 0x8099bb986dfad19b1ed99544b5bbebb0a91c70363d261b51305e638e0007d261b71335779⟩ (by decide +kernel),
  checkedHints ⟨24847114587763, 7, 0x2069b677f95176d601340a5fb3a43bfe60448056a23e69fb3af3b09⟩ (by decide +kernel),
  checkedHints ⟨24847114634983, 7, 0x89d1951e5b826a6fcae883a3926112015a88f9a78276af8d⟩ (by decide +kernel),
  checkedHints ⟨24861448342165, 8, 0x4ea25b896f77efb8fb25400d8fbbf507b3565b80000f7df65acd5c48f6935⟩ (by decide +kernel),
  checkedHints ⟨24861716908955, 8, 0x801b1b1289e9b00d8e890000f44e26dacd529d1ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank27 : List ProvedWord := [
  checkedHints ⟨24863714945207, 7, 0x4e5f65400f1cadfe8e71fab894ded656e0007d73d249af8de9d⟩ (by decide +kernel),
  checkedHints ⟨24865743440347, 9, 0xb2babe01b1b139bea273bbe9b4edcdf08b06c70363f0a10d1b4f0003f85c4a27dadb565d1ed⟩ (by decide +kernel),
  checkedHints ⟨24865995099029, 9, 0x100a82cf801b1c59ce3e262a41338cd1b1c59e93d5c7b549ae42f31c70003e926bb899abbc935⟩ (by decide +kernel),
  checkedHints ⟨24865995099035, 11, 0x40e9ddcfd68cda2ee46f798616c2cd1e93044b37412bab95cde5f35d44e27a6c2a0b3e006c716738f898a904ce3346c7167a4a246aeae3daa4d721798e38001f4935d44e26dac2e8f6fb5⟩ (by decide +kernel),
  checkedHints ⟨24865995099549, 9, 0x1fae00a26cdde7bd5d83a0001ef3d42ec1dae4d77920a91c779e854b6381b1f0769393d9f0bcc71de7a105c01e0007e0ed271283617779⟩ (by decide +kernel),
  checkedHints ⟨24865995099805, 7, 0x87572175726bb0a91c70363d242f31c70003e938941b35779⟩ (by decide +kernel),
  checkedHints ⟨24889627640503, 7, 0x22effb9f0a465f2970a29be715bd0003f8564935de579⟩ (by decide +kernel),
  checkedHints ⟨24891861572845, 9, 0x125b6d6d56e1391742c08aefcd0359c92ed4db6e7de8b420690162483596b0629c5f01ae8e71ca2490084078479267ab8de1b4d679⟩ (by decide +kernel),
  checkedHints ⟨24899053161026, 7, 0x24177731bb91bdabb69a1b3e09493046b73e2bf839a50026746963b2412d208cda5f38ec924c022063dc72892402101e11ec904c2779⟩ (by decide +kernel),
  checkedHints ⟨24899086846070, 10, 0x985a2519d827c5bc28fe9559627f4abd59f595928fcf2042713dcc6eea6cdce20bbea0119f99d92bbee26134df5b51d060e13a298417007a6f65124804203c23c275929d679de579⟩ (by decide +kernel),
  checkedHints ⟨24906603103975, 10, 0x2328aa893bcbd5aadd0b84c81b27cea84dd4dc8d8348233697ce3b24ea927598082db4f0ab35b3ab8e830714ca249008407847b25c682579de679⟩ (by decide +kernel),
  checkedHints ⟨24906606249703, 6, 0x2329f381a471d92520003d9209de579⟩ (by decide +kernel),
  checkedHints ⟨24906636471888, 9, 0x33d0109ee646f6af9ab8f4fce5f2fe650b4eb3e85764cf24bb034b05df5008cfccec984c022063dc72892402101e11ec99e447779a9d⟩ (by decide +kernel),
  checkedHints ⟨24906895989997, 9, 0x8002339267ad56e45c265afc1267adafd322485556b19a06aa9802c4906a5da0c538be035d1ce39449201080f08f24cf571b3cd35⟩ (by decide +kernel),
  checkedHints ⟨24907710205660, 9, 0x6b7f3cf9cd6650afc7412ce52d4cad215f59e7969b034b05df5008cfccec984c022063dc72892402101e11ec99e447779a9d⟩ (by decide +kernel),
  checkedHints ⟨24907710213740, 10, 0x823c0a044cc904cf3a2c97601a582efa80467e676492613690466d2f9c764926011031ee39449201080f08f648267911dde48fd⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank28 : List ProvedWord := [
  checkedHints ⟨24946125117623, 10, 0x96de07ff95be2d777a019bab7c5fbb1ec2f3756e4ffd8766eadc5aeef6b9b1f61bb02d9c0967ca400cb9598259f19eb7a00153eb7a009e281a970054bca9e27ee012cf5bd0ade8105d11e27ef3d717eec7b153344b4dd9959c062b9c70e84ffe2fa7471c5a80054f002a7d6f758c00153c4fdc5ad25276075494568b4c2b3965c93597e33066e8e71f2431644c27f74738e2d44e267d3a1d3133833841700153c0f000369f0cfadef2989a2b7a000789fb8b5a4cf5dde875⟩ (by decide +kernel),
  checkedHints ⟨24950092990939, 5, 0x12630a617df95c66290001ec9e1779⟩ (by decide +kernel),
  checkedHints ⟨24964646528363, 8, 0x343596c6fd9622e1aba460e29e4867c000fb1a8976b5d6daef5⟩ (by decide +kernel),
  checkedHints ⟨24966766136551, 9, 0x1036a9b6d56d45c26328db6a6f79800242acd6d5b6d208cda5f38ec924e3a0c1c532892402101e11ec904b8d3ebb5679⟩ (by decide +kernel),
  checkedHints ⟨24966769281221, 9, 0x24b4036614f7202c2fbdab07ce0691c7648f50a40007b247a82405de407579⟩ (by decide +kernel),
  checkedHints ⟨24966769281499, 4, 0x80a73aca40007b2785⟩ (by decide +kernel),
  checkedHints ⟨24966769281949, 6, 0x80520003d923d40501d⟩ (by decide +kernel),
  checkedHints ⟨24967028805277, 6, 0x23de01e7b9d624809a70284e7c52ff4bc7af2eed5⟩ (by decide +kernel),
  checkedHints ⟨24968816730343, 8, 0x201dcd4fba9b19d8d59214d8f609ea68e8018f839b4b1a67c53f4000f35ee29249cedef579⟩ (by decide +kernel),
  checkedHints ⟨24968816730349, 8, 0x125f00d59214d8f609ea68e8018f839b4b1a67c53f4000f35ee292480a73b7bd⟩ (by decide +kernel),
  checkedHints ⟨24968822524569, 9, 0x1c56cfc19bf2c8caaf2acfac7cdf7128903f82bfc5dc2e4d8d410d1b4f0003f8544e26dae3529d1ed⟩ (by decide +kernel),
  checkedHints ⟨24968822655451, 9, 0x833773f8ab6bed617466f799858cdf96465579567d63e6fb8944ecfa4a6c6d33fb03f82bfc5dc2e4d810d1b4f0003f8544e27dadb585d1ed⟩ (by decide +kernel),
  checkedHints ⟨24968822655895, 7, 0x8105821a369e0007f0b89de49ae35⟩ (by decide +kernel),
  checkedHints ⟨25084603411918, 5, 0x3a9858e47e12959c0015e6390e24809a70284e7c52ff4bd05⟩ (by decide +kernel),
  checkedHints ⟨25088831262149, 8, 0x20f9a6a9b6e8d88ec95e086de1a4d7ebc0920269c0a139f14bfd2f86de1a3cc2ed35⟩ (by decide +kernel),
  checkedHints ⟨25088831269339, 9, 0x96dd63e0139758809760e697a5952570615d63a261b687b18b72644cae9f6fb7b2dbc890ddcaec6972ff4b0b68f8d2134d1fb8f838920269c0a139f14bfd2f44c36bcedb585d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank29 : List ProvedWord := [
  checkedHints ⟨25088831270347, 7, 0x22cb2a0e8d28d2c92c744c36a8b2dbc890ddcaec6972ff4b0b68f8d2134d1fb8f838920269c0a139f14bfd2f44c36db585d⟩ (by decide +kernel),
  checkedHints ⟨25088831270350, 7, 0x8f9da9858e47e12959c0015e6390e24809a70284e7c52ff4bd0586d85d⟩ (by decide +kernel),
  checkedHints ⟨25089734554647, 7, 0x104682331c7a4ca249008407847926127cb75⟩ (by decide +kernel),
  checkedHints ⟨25090269329563, 11, 0x13248a24cb58dd8cd9cecf98014944c265accde2edbac026ecbfcdb09d1eb2fbf9ddf6ce6b5316d0b1cc6a249342c0ba859cb34a41198e38a4c6d265d4d49098c1cc68a6000515c8afb1ca24900840784798d44926132d6f91ed⟩ (by decide +kernel),
  checkedHints ⟨25090302621851, 10, 0x2ade05a15f6858744f7457d8b435229d9754bf281245ba22678db1c1e5b1c938ba8929b0931b039a2da163a24922beb75a16018f67ba074f67bb8bd15f6725e3e8999bc5d8752052c1c628314e2f80d74738e292131838a65124804203c23d12496ea53613cd4f9⟩ (by decide +kernel),
  checkedHints ⟨25090407141021, 8, 0x1021b7eb466c7b67cc6693a96bebb86d9aec829b3f89d1d8548e381b1e921798e38001f49c4cb536b35779⟩ (by decide +kernel),
  checkedHints ⟨25090570001803, 10, 0x3d3ee889f2a574826723fd1c12899e67d12cdd51659c13459ad48a61d2b4a4956aaa22be8274b73533dd254a8819c03aa267067a9012a2b8b3ec744d0a0694530e4c8d235cceb1d12a2c36867c9a7a8c1c638a67c6aa67409f44c7fa9802aa9a703aaacbe23d69e89a179ac2eef5⟩ (by decide +kernel),
  checkedHints ⟨25090570004761, 13, 0x647c000b134b69a2be33768b45bd09833095c2c7fcb8a79bb85d4d51711601e38165bfe5ebbb8a68512bb5bbd65accdb75d370f7f6339696d3ddc5ec8f62beca6fe7e2a574826723fd1c12899e67d12cdd06a4533a59263f52790b3ec744d0a6dacbecc6c026ecbfcdb42a1f787bf9ddf6eda090a76b687db95809962060e694530ea38b21133825aaacbe74873ad2e8d00715d2b7c2bac74486d0cf934f51838c714cf8d54ce813e898ff530055534e0755597c47ad3d13429b6cb5e6bbd7eb479⟩ (by decide +kernel),
  checkedHints ⟨25090570008731, 11, 0xf742bf054ae904ce47fa3825133ccfa259ba0d48a674b24c7ea4f2167d8e89a14a698d83491279a7bb8bd15f723d809962060e694530ea38b21133825aaacbe74873ad2e8d00715d2b7c2bac74486d0cf934f51838c714cf8d54ce813e898ff530055534e0755597c47ad3d134294de6bad4f9⟩ (by decide +kernel),
  checkedHints ⟨25090570008971, 11, 0x100637e70a57350bcd7eb647ba3602d3b62586322831b1544add77ad7f5b2a574826723fd1c12899e67d12cdd06a4533a59263f52790b3ec744d0a6360265881839a514c3a8e2c844ce096aab2f9d21ceb4ba3401c574adf0aeb1d121b433e4d3d460e31c533e35533a04fa263fd4c01554d381d5565f11eb4f44d0bcd61777ad35⟩ (by decide +kernel),
  checkedHints ⟨25152325687015, 11, 0x118ff91f1f380dffa0796e13a4955d21a3d537efcac0512f547bdbfed8fefdb79d05d81243bedeff98191cbae883a390d3bfd92610580152f2a7b2fd9758972a69dea67e9f277bebd08900ad447cd3c27486825e747aaaeed5⟩ (by decide +kernel),
  checkedHints ⟨25154444866981, 11, 0x825871c62e0f0dc3fd1e77fdfc1dbd9f26800a9ea3b82ff3c282597da4ef0761efe4c1df00a8e0d238e6378551dfe4eff783c1b273fc2b2fdb0f70d605c152d8fb7fb0000fc14c6f0aa3bfc8267aef5⟩ (by decide +kernel),
  checkedHints ⟨25156456880311, 9, 0x11f7b21a00b00153c37b42a4ec11a58f22ca249008407847d0b3d406e35e5d⟩ (by decide +kernel),
  checkedHints ⟨25158621402343, 9, 0x403b7bb5b55b91742c009eaced5ae0b818a717c06ba39c72892402101e11e4979d76a6db09e5d⟩ (by decide +kernel),
  checkedHints ⟨25158628742887, 10, 0x117bc48fb22c34bbcb708bbe3796e09a1597537eea6fcac06305be0942950a092240268583f4877dbd985919c90250046b99d63826458598e2d282c34818ce317aa0c206719752f41cf874768f91cdcde9fce9e4e5f01b2fe9700169c00a9ef17cd3c1342bcefd6ed5⟩ (by decide +kernel),
  checkedHints ⟨25158637065959, 9, 0x808d3ce922bcf77b63d7b98ecc8c86e799f38e09724034ba39c791438b0214e5c99c332c72892402101e11f22825e7785fad⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank30 : List ProvedWord := [
  checkedHints ⟨25158637130983, 9, 0x805e6046963827b7b22c9ac900d2e8e71ca249008407847825e7685faddade5d⟩ (by decide +kernel),
  checkedHints ⟨25158637131379, 8, 0x243c43c45512b75dfd6c22e84c89a14767cbe2268583f48768d0234b1d1322c190a61a4c1ca249008407847a268579d65d0ed⟩ (by decide +kernel),
  checkedHints ⟨25158637131491, 8, 0x2c988aa256ebb65d89d41fa43bedeef323408d2c74482645ad4060e31724034ba39c74483214c349839449201080f08f448268579dfad⟩ (by decide +kernel),
  checkedHints ⟨25160113216679, 10, 0x1918c5ed4f663b65ef20f5fbac1be9d07d5e1645e0dbc08fbd5c2bf5fd58001297c478f59449201080f08fe16f984f350494d⟩ (by decide +kernel),
  checkedHints ⟨25162314502363, 9, 0x2016dd9bf9d6c6c49183d2f601b4f6dec000fcea8924eaf6791ed⟩ (by decide +kernel),
  checkedHints ⟨25163609894426, 10, 0x3b3f000717a147906cd428f325a0312eefe968adea14537cf731bb19b0d8c6fd25baef9bf588d3374c6c014d8dc9b83742c0ba859cb340c23a39c731b636011d0b3ec731b0362e0165c0b8e31ca2490084078478a726d26791e4f929d⟩ (by decide +kernel),
  checkedHints ⟨25164237373495, 8, 0x4a9f24a9eff721db5367cc0e7b3377cfeac064d726d73980868da78001fc29cf5921da4d779⟩ (by decide +kernel),
  checkedHints ⟨25165306948663, 10, 0x18de86dfafc5521625707d81f57e37730db1bba9bde668fc0656e297eb0dbf5d9b580d015f34ac9e16d9be9238b0b1f99c531d060e299449201080f08f64e0d7ea1da7ce35⟩ (by decide +kernel),
  checkedHints ⟨25166649045661, 12, 0x201e5c5dfcb7d93dbd01a099b8b32406d1fef734ba25466c26fd30f5d1544744add77f5b25cf2f8999eb29f1ccb3f994058e169d67d0af22b25f7e80d25d8075a155eb755b56b3a91a046963b27b7b22c7a84e80ae01b4f83f7e7b87ec022063dc72892402101e11ec9eded0a03447737b8d779⟩ (by decide +kernel),
  checkedHints ⟨25166681806567, 10, 0x405ef123e802645f6dee44ad4d84d8498c2c8ce481280235cceb1c1322c2cc71694161a40c6718bd50610338cba97a0e7c3a3b47c8e6e6f4fe74f272f80d97f4b800b4e0054f78be69e09a1485bdeed5⟩ (by decide +kernel),
  checkedHints ⟨25168898034589, 10, 0x1012a52fac622b3f4523cf0a035a6c05811347a993f0f50aaf5b9ad80d85231a2cb731a2cb7b3f4523d626c799851d060ff7fa2980110b68e2e0054f03ca249008407847d9fac9e17eab8d11d⟩ (by decide +kernel),
  checkedHints ⟨25170871994171, 6, 0x406ae91838a79219f0003ec6a25daef5⟩ (by decide +kernel),
  checkedHints ⟨25172827309159, 7, 0xb28ecf16d323cf65498b3f948cbe52e14530868da78001fc2b241283779⟩ (by decide +kernel),
  checkedHints ⟨25174979122413, 7, 0x100942412d3623b000e6758e09916119b4be71c932892402101e11e0984d35⟩ (by decide +kernel),
  checkedHints ⟨25177186043623, 7, 0x7ba2aa24c2742da4119b4be71d9249c741838a65124804203c23d92099e4f9⟩ (by decide +kernel),
  checkedHints ⟨25177189189351, 6, 0x905a8b2ac974714be70348e3b278529197ca5c28a610d1b4f0003f856482779⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank31 : List ProvedWord := [
  checkedHints ⟨25177219467118, 5, 0x5a4119b4be71d924980440c7b8e5124804203c23d9209⟩ (by decide +kernel),
  checkedHints ⟨25177420020269, 13, 0xe3603b80ee3ab25bf5a1cc097e47da1607547ce0eda4c8bf5bdcc8def301251568525d022a88ec9575de35b4ec0eaf16011da16b90ed9b5c8c0c9992093aba2c976648062e38ec9a14ead2623408d2c764bcfb22f08068c6700da78553ad7ad80440c7b8e5124804203c23d92756850488e875faddaa3bd⟩ (by decide +kernel),
  checkedHints ⟨25177420475629, 10, 0x1ca69be34e04dd682927bbddfb6c77b0c4996fc264b5a725609fd2d0aa81223b23e809554fe97796e4911d84f72136734795cbf0924b4de8b25d8748c8f09a4c9312939fc4b84d99290099cd281c9701abe9d1ae2c0715d2b7e6758e6e6f4fe74f272f80d97f4b800b4e0054f78be69f090488eed5a9d⟩ (by decide +kernel),
  checkedHints ⟨25177424402151, 7, 0xde60323975d1074721a49dc800a9f9da5d6112015a88f9a790d04ed5⟩ (by decide +kernel),
  checkedHints ⟨25177424405805, 9, 0x2f1ae7c0570a3bf7a2c97792c900d5d9839ce3d1074721a3d493fa844d729671ea000054f867f0b9da0111f83be16112015a88f9a78f521a0911d81d⟩ (by decide +kernel),
  checkedHints ⟨25177424409837, 8, 0x2049690d002488e90dee426c0323975d1074721a49dc800a9f9da5d6112015a88f9a790d0488eed5⟩ (by decide +kernel),
  checkedHints ⟨25177424410341, 8, 0x233f5e6ee646c26c0323975d1074721a49dc800a9f9da5d6112015a88f9a790d0488eed5⟩ (by decide +kernel),
  checkedHints ⟨25177437701047, 11, 0x403d832fabff7076039c7e5c539d5c6ef2cbd6eb89b99393cf748f644a17f7a46133abfe043d1eee47b65ec8682566fa260039fa3b27076320629c5f01ae8e71d939d46a8e8307cea2986351980fc1d9449201080f08fceac92480de5d3e479⟩ (by decide +kernel),
  checkedHints ⟨25177453366169, 11, 0x40ee767b0bee46c26cf980116cf479e1406b4d80b7cf0be03603ce0ed73996a5fc6d16dd9ef07831a2cb7e14531363cc19383bceb8e830714ca249008407847b2785fab4bae3447779⟩ (by decide +kernel),
  checkedHints ⟨25177454412695, 10, 0x2ca7cf0be036002db8db83dc1e0c68b2df8514ecf626c7981b3d64e75e0eca51d060f83d14c19d2fe3433e6368b69449201080f08fd9eb2785faae34f9⟩ (by decide +kernel),
  checkedHints ⟨25177454414651, 9, 0x410a6b7b985f7237bcf07b07831a2cb7e14531363cc19383bceb8e830714ca249008407847b2785faae34f9⟩ (by decide +kernel),
  checkedHints ⟨25177474733799, 5, 0x6f3061566e195ecfd338c5a5a38fd1c22402b511f34f24ed5⟩ (by decide +kernel),
  checkedHints ⟨25177487316711, 8, 0x8044d2df24fb6f730991b09b0006b99c93edb22e13050b5074317aa22e1a3e4724cdcde9fce9e4e5f01b2fe9700169c00a9ef17cd3c13edb3ced5⟩ (by decide +kernel),
  checkedHints ⟨25177487318247, 10, 0x35bfb6b24f77bb55dfb6c32bddf768006b99c926dbb5645c26696f57e4b404aaa7f4bbcb724bd5ee426c3da12a8274abd59b6c5a83a18bd51170d1f239266e6f4fe74f272f80d97f4b800b4e0054f78be69e093ebb5679a9d⟩ (by decide +kernel),
  checkedHints ⟨25177487318253, 9, 0x132972fd6fea9fbad2492f80269276b4281375a93ddeefdb6624cb7e4b5a7177812aa9fd2ef2dc9223b09ee426c03336b382679d16d360035cce49917098b5074317aa22e1a3e4724cdcde9fce9e4e5f01b2fe9700169c00a9ef17cd3c133c88eed5a9d⟩ (by decide +kernel),
  checkedHints ⟨25177487836087, 8, 0xe0f018d165bb247ac4d8f3368022063dc72892402101e11ec9e17eab8d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank32 : List ProvedWord := [
  checkedHints ⟨25177487837459, 8, 0x70780c68b2dd93c2c4d8f304cd71c64e0ef3ac022063dc72892402101e11ec9e17eab8d⟩ (by decide +kernel),
  checkedHints ⟨25177487838109, 9, 0x47b0254f2ccbfd5c4de650afc7412ce52d4cad215f59c79e1406b4de0f018d165bb247ac4d8f3368022063dc72892402101e11ec9e17eab8d11d⟩ (by decide +kernel),
  checkedHints ⟨25179252806503, 11, 0x87d1d5b5da6ee26dbadfaeca13ef858c67df11a8d7b991b3e76381935c84fb11b0e34e6b5f400a9e00f17c35b1a75b65675671b37c38bb0786b4bd8a6005c165c00e738e356316dce44d45d1ce3c351f300054f8678d580110b68e2e0054f03e1ad8d64a350ebbc935⟩ (by decide +kernel),
  checkedHints ⟨25179253335403, 8, 0x833f0058d1ab09ee5da8cdd9606cca7edb766f8d5b1b1b3767d4fd0a2b8e357730001e354524976b6d4f9⟩ (by decide +kernel),
  checkedHints ⟨25179269437159, 8, 0x46b16d435ee426e46ca452d9f86ac9ad4071c6ae8b2ac974786a07e809d5c786ad9c0d238f0d593c2948a4171ae3c35e140369e35610d1b4f86a0001f0d7856482779⟩ (by decide +kernel),
  checkedHints ⟨25179303458029, 8, 0x4698cfbfdc8cd84d99221a38f0d7441d1c86926a9800a9f9db0d6112015a88f9a790d0488eed5⟩ (by decide +kernel),
  checkedHints ⟨25179303458221, 8, 0x79285eb2147a0a1a4bb4f45fe648868e3f0b0d65107471ea4349315370a00153f85ced86b0a2ce700fde16112015a88f9a78f521a0911d⟩ (by decide +kernel),
  checkedHints ⟨25179318879693, 7, 0x33982a569892c9116d20068e3b24a40007b24938901779⟩ (by decide +kernel),
  checkedHints ⟨25179326202331, 10, 0xa28297c654aad8e92fb34b157152fb18967e6564ad36d97763b67da453096f951ec6d2f79d60348e381b1ec6a27b7d696e7226a2e8e0cd00153c0fb1b9219f0003ec6e7544e243acd51ed⟩ (by decide +kernel),
  checkedHints ⟨25179326203233, 10, 0x363808b7e776fb79a01acec9c4bb5d1602c3a8a68259c022bd47b1b4bd80d238e06c7b1a89edf5a4316dce44d45d1ce380110b68e2e0054f03ec6a2712e369a935⟩ (by decide +kernel),
  checkedHints ⟨25179326203339, 10, 0x19ca27c3cfd7efd35a6db2ee6acdcd79b4bec4b4d80b3a8a68259c022bd47b1b4bd80d238e06c7b1a89edf5a4316dce44d45d1ce380110b68e2e0054f03ec6a27134d4851ed⟩ (by decide +kernel),
  checkedHints ⟨25179326203619, 11, 0x40c1d8926a53ba2da6e9ac0fa91274fe25bae0f429a312dd707b8db6d717d936d942c44b7c538376d742cea29a0967008af51ec6d2f60348e381b1ec6a27b7d690c5b739135174738e00442da38b80153c0fb1a89c4cf24d4a7405⟩ (by decide +kernel),
  checkedHints ⟨25179326203691, 10, 0x84d4bdf31e8f7673db0ec08b7e776fb79a01acec9c4bb5d1602c3a8a68259c022bd47b1b4bd80d238e06c7b1a89edf5a4316dce44d45d1ce380110b68e2e0054f03ec6a2712e369aef5⟩ (by decide +kernel),
  checkedHints ⟨25179326203754, 11, 0xb280c4fe70e508b7e776fb79a01acec9c4a0aed74580b7a8f8f66fe2427b65735b3ab46b0e3192ea413a92fcc7b1b749d453412ce0115ea3d8d4148b7675d20d238e06c7b1a82f6fac90307a5ec5364c3a273ada98fd483cab370d8cc5b8005798f63462db9c89a8ba39c7002216d1c5c00a9e07d8d415138976b4d579⟩ (by decide +kernel),
  checkedHints ⟨25179327579449, 8, 0x20052c1c49183d8da5ef7391351747066800a9e07d8dc90cf8001f6373aa25daef5⟩ (by decide +kernel),
  checkedHints ⟨25179339689197, 7, 0x4dcd0ac4825a6f45974457d3ac9a0984e858119b4be71f124987d5b1f26ca249008407847e24133cd35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank33 : List ProvedWord := [
  checkedHints ⟨25179369510631, 7, 0x134bb4bfdcc2fb91b09b03070a2ce704e480481fbc2d24195ecfd33e48691c7e8e112015a88f9a78247aed5⟩ (by decide +kernel),
  checkedHints ⟨25179459831611, 8, 0x259605be9f22c65c6ac2da6fcc91b4e6f8c7c1c5318b1e644d45d1ce3801e9b2a14bc0fb1a8976abcef5⟩ (by decide +kernel),
  checkedHints ⟨25179493254971, 7, 0x40269a9a90458d8f63512052c1c49183d8dc90cf8001f63513cd5daef5⟩ (by decide +kernel),
  checkedHints ⟨25181405161655, 11, 0x24a0aaebe693a5786deaeab8003f2f49849d565eb4fb99bbe6066d1eb76c0b6858e4965edf6d56e8593982331c73ab7da3ddd261541f1b3b17bd3d0bbb17a17762f487a63d99566057fd3133aa600becf855cbb5bb6f98068c6700da785509e9449201080f08f3ab7dacbd24c25ba9f5⟩ (by decide +kernel),
  checkedHints ⟨25181405220551, 12, 0x49b804ab49d2abcf86e06deafb997be3db19d93727463d028ba7b09be487a3ddb2f6b9855faacf37f1b767b26dbf6c02ad56c3f2ccfc268b4e2c2c79cdf9933056f0924e4fb6bbe680099d1a58e49aad82120497c27dd1ce3d27f50034633af684f7739f32f6a64f2f806d3d7b427a5124804203c23c2ae4984df3ed577a7c9f5⟩ (by decide +kernel),
  checkedHints ⟨25181407323847, 9, 0x84dcb9806b240001e229249ad35cdec0d19d⟩ (by decide +kernel),
  checkedHints ⟨25181408822733, 8, 0x4000bcc71f47a05da0007b76d269aef242875⟩ (by decide +kernel),
  checkedHints ⟨25181413584103, 10, 0x10248955274af0dbd5af322c3248f8978adefed8efca84ffc02ddcd4d84da100d41cd60e31cd280133a34b1c5206c5c02cb8171c639449201080f08f14c24127cd4e9f5⟩ (by decide +kernel),
  checkedHints ⟨25181413639907, 9, 0x80773edaf56a6e46c26deb00f234a5b42c71482685f660362e0165c0b8e31ca2490084078478a413095e7db4f9⟩ (by decide +kernel),
  checkedHints ⟨25181413641267, 8, 0x24e6d2abcdeac3cd7c800585309be7b9a9b0791a52da1638a7ead0b00d8b8059702e38c72892402101e11e29be6127c9f5⟩ (by decide +kernel),
  checkedHints ⟨25181413648567, 10, 0x100faa7541ebd2df84fd5ee6a6c26c0849d599bbe6dd63c8d296d0b1c5355ba1600d18ce75a006d3ceb42abd6c0d8b8059702e38c72892402101e11e293ab09faa7c9f5⟩ (by decide +kernel),
  checkedHints ⟨25181413770803, 7, 0x1ace064f735372368d1c58d296d0b1d93f5685ba6b2e14b799b6eb008818f71ca249008407847b27eac2779⟩ (by decide +kernel),
  checkedHints ⟨25181413902055, 7, 0x165016d0b1d9209a16d208cda5f38ec924e3a0c1c532892402101e11ec904c24f9⟩ (by decide +kernel),
  checkedHints ⟨25181415932133, 8, 0x2077202d4d84d9f3ccd99b3362413a2da6c2fba499440d54859d92091a57dd24e5300001e2dbb24138901779⟩ (by decide +kernel),
  checkedHints ⟨25181416522855, 7, 0xdb78092d69029ee6a6c0a5838348e38a428ae38001e29049f2bc875⟩ (by decide +kernel),
  checkedHints ⟨25181417178855, 5, 0x9920b8d71c000f6482779⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank34 : List ProvedWord := [
  checkedHints ⟨25181420326125, 8, 0x1d9f8dcd0ac4827dab4de8b0855f7713b4f1f084a2f71b49b62a6a1493a4d1a2da163e4da161f56c7c9b2892402101e11f8984827dad35⟩ (by decide +kernel),
  checkedHints ⟨25181420326459, 8, 0x8f52250faa85c1ea2f402128bdbe71b49b6022613336dd7f57cd2345b42c7c9a89a1607d5b1d13936060ec99449201080f08f44e26137cfb5⟩ (by decide +kernel),
  checkedHints ⟨25181421372465, 8, 0x85f46562a89590bbe8113336dd7f568d0183d0ac987164226776830aeb1ca249008407847d0a89be4dae35⟩ (by decide +kernel),
  checkedHints ⟨25181421378717, 8, 0x5e41428f7636936f67bfac0234b1e459449201080f08fa17ea8f6fb569d⟩ (by decide +kernel),
  checkedHints ⟨25181421378733, 8, 0x71b22f88efda2f303171c7a17ead26122b75df3046963c8b2892402101e11f42fd504b4ed35⟩ (by decide +kernel),
  checkedHints ⟨25181421385909, 7, 0x5eb9eba2a895e3580234b1e459449201080f08fa155afd569d⟩ (by decide +kernel),
  checkedHints ⟨25181421573349, 8, 0x9b9467d57f09574abd5800733ac704c8b08cda5f38e499449201080f08f04c2786d35⟩ (by decide +kernel),
  checkedHints ⟨25181421634619, 6, 0x10f4c694b6858e89fab42c064298693072892402101e11e89fab09⟩ (by decide +kernel),
  checkedHints ⟨25181421767321, 10, 0x81e9bb9f6a75646c26cf99f53d7636c249b7b3d8248eac2666dbaf9a2da163a26ab742c2131839d68a6034633806d3c2abd6ca2490084078479d544c27eafb51ed⟩ (by decide +kernel),
  checkedHints ⟨25181421841639, 6, 0x92b24004ce8d2c72892402101e11f09049f5⟩ (by decide +kernel),
  checkedHints ⟨25181421906103, 8, 0xbd770dbd5a17f4f542ddbe99e4fbe6fe5b42c7aadd0b01a319c0369e155eb65124804203c23ceac27ea9f5⟩ (by decide +kernel),
  checkedHints ⟨25181421906999, 6, 0x6fa0b6858f42ca249008407847c27ea9f5⟩ (by decide +kernel),
  checkedHints ⟨25181421962469, 7, 0x84a256957abe1bc900133a34b1ca249008407847c2412bcd35⟩ (by decide +kernel),
  checkedHints ⟨25181421964487, 8, 0x89981ede480099d1a58e5124804203c23e12093e7da9f5⟩ (by decide +kernel),
  checkedHints ⟨25181422027827, 7, 0x9100896eba55eace68b6858e89fab42c2131838a65124804203c23d137cc2579⟩ (by decide +kernel),
  checkedHints ⟨25181422035127, 8, 0x15cbd6fa17f4f542ddbe99e4fbe6fe5b42c7aadd0b01a319c0369e155eb65124804203c23ceac27eaf0d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank35 : List ProvedWord := [
  checkedHints ⟨25181422035175, 8, 0x105cd49d2af56bcc4e8ea9274996d0b1eab742c068c6700da78557ad9449201080f08f3ab0904f0d⟩ (by decide +kernel),
  checkedHints ⟨25181422036071, 7, 0xbd64ac009d2af569d16d0b1e859449201080f08f8482579f6d⟩ (by decide +kernel),
  checkedHints ⟨25181422036086, 6, 0x77305b42c74eb42c2a5b1cc6ca249008407847a7584bd5⟩ (by decide +kernel),
  checkedHints ⟨25181422037143, 10, 0x1007bb1b6124dbd9ef37b0aabb93aa1363db42fe9ea85bb7d33c9f7cdfcb6858f55ba16034633806d3c2abd6ca2490084078479d584fd53e7da9f5⟩ (by decide +kernel),
  checkedHints ⟨25181422038039, 8, 0x4bebda817cd0ba5579bd5ecfa65fc4f96f919af9ee47b616d0b1e859449201080f08f84fd53e7da9f5⟩ (by decide +kernel),
  checkedHints ⟨25181423403061, 7, 0x727cb18cdfd89ae4daea406c726dc9ec31b421a369e4da0001e4dbc2e243b6f9⟩ (by decide +kernel),
  checkedHints ⟨25181423535847, 7, 0x21c2e8b69b0166493a79edf7693a901b1c9b727b0c6d0868da793680007936f0b8904d35⟩ (by decide +kernel),
  checkedHints ⟨25181423535975, 7, 0x439370ba2c05e493a79ed2606c7c9ec21a369e0007f0b8904d350ed⟩ (by decide +kernel),
  checkedHints ⟨25181424387811, 8, 0x102fba4db2aa44ecfb42edac16e8fd480d8e4da09448d2bee92600007936a24138984d35⟩ (by decide +kernel),
  checkedHints ⟨25181430078007, 10, 0x10a15e6d55bd3e876b17b74fe33ab5f21e98f47bb65ecc7615de84a3591ba9b19d8690cbe1d0f98dafcb92666dfac08b8e3d8d9b9bd3f9d3c9cbe0365fd2e002d380153de2f9a7925bac255aed561d⟩ (by decide +kernel),
  checkedHints ⟨25181430551075, 10, 0x80772cbd56b237537bcc630898c74eb404e9ba98e861718eb7509e9d6855aad9d5bbffc10f47bb65ec1bac8ba161d4864bf374764d1687e469f28e05c752dfccadf97c3637e5ecb7649243a91a45323f838c50629c5f01ae8e71d92011031ee39449201080f08f64925bac24c755aed5⟩ (by decide +kernel),
  checkedHints ⟨25181430599731, 10, 0xb299463d1eed97b31d803f584a35de753633b0d2197c3a1f31b5f9724ccdbf58c81a471d93636011031ee39449201080f08f64925bac255aed561d⟩ (by decide +kernel),
  checkedHints ⟨25181447263459, 8, 0x40468d2801cceb1d9209916d208cda5f38ec924c022063dc72892402101e11ec904c2779⟩ (by decide +kernel),
  checkedHints ⟨25181447265517, 10, 0x4270772137537b579980ccdacf0924e8b69b0468d2801cceb1d9209916d208cda5f38ec924c022063dc72892402101e11ec904c2447779a9d⟩ (by decide +kernel),
  checkedHints ⟨25181453556973, 7, 0xee6000e6758e09916119b4be71c932892402101e11e0984d35⟩ (by decide +kernel),
  checkedHints ⟨25181453618747, 7, 0x4a2fab93789816d0b1d13f56858060ec99449201080f08f44fd584f35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank36 : List ProvedWord := [
  checkedHints ⟨25181665296443, 9, 0x108cc036930f31d592d5ef06485201614d24eac27b91e6a6c03ab0999b6ebbe60f234a5b42c714926ab742c0eb4a56d27413d3ad0aa7565208cc71c534981b1700b2e05c718e5124804203c23c524901b091e4f9⟩ (by decide +kernel),
  checkedHints ⟨25181665299511, 11, 0x48bafaeac15893a5579bd5846601b498798eac96af783242900b0a69275613dc8f353601d584ccdb75df30791a52da1638a49355ba16075a52b693a09e9d68553ab29046638e29a4c0d8b8059702e38c72892402101e11e292480d848f27c9f5e5d⟩ (by decide +kernel),
  checkedHints ⟨25181665300125, 12, 0x10d9eccddf36eb3ba026a0164b4005ee6074eafb51e646c26c04ae0ebb3ef376ab742c2fbb4bbf6b36c1f9a0749275767b0999b6ebbe7597aa1698ac6e956675bf813f1b7e85ae506c3acdacfa8c6d16dd9ee9767343c8d296d0b1c5223a49aadd0b0222480d69b016075a52b693a09e9d68553ab29046638e29a4c0d8b8059702e38c72892402101e11e292480d11d84fb581d1e4f9⟩ (by decide +kernel),
  checkedHints ⟨25181665306807, 11, 0x8079cdd78684d003a7b42bd5be487a3ddc8f6cbd895eabfa5579f0dbd5800f325a016be7b93ab53613601d584ccdb75df30791a52da1638a49355ba16075a52b693a09e9d68553ab29046638e29a4c0d8b8059702e38c72892402101e11e292480d848f27c9f5e5d⟩ (by decide +kernel),
  checkedHints ⟨25181680908471, 9, 0x1a285f0aae4bfd5685d2bc36f56f17bbe2578d613876bb90046b99d63d4d9161dcd4d9b9bd3f9d3c9cbe0365fd2e002d380153de2f9a784da1406b4e9f5⟩ (by decide +kernel),
  checkedHints ⟨25181681028147, 11, 0x20f28aabc895baefeb642ceab75f03aa875a174aaf37ab014a0d9b5875879af93cb80f2de47d00b0a685be7b90eda9b001e5839a50e2c844ceed0615d638a40d8b8059702e38c72892402101e11e29a17ea9b53e4fae35⟩ (by decide +kernel),
  checkedHints ⟨25181681030195, 9, 0xbc8e92afd0c1d8106d0a7ce957ab0f32f7802c29a17b90eda9b1e30234b1c5322c0d8b8059702e38c72892402101e11e29a143a9f2bce35⟩ (by decide +kernel),
  checkedHints ⟨25181681031219, 10, 0x52b050af28aabc895baefeb6d3b04aa757d588cce4554d2af5d07e1d685d2abcdeacee8ea9b587587995a8bde00b0a68556bdc876d4d815c876cdade30234b1c5322c0d8b8059702e38c72892402101e11e29a143a80d3e4fae35⟩ (by decide +kernel),
  checkedHints ⟨25181681031835, 9, 0x813500a7b956bed71ac8d84d83d7f5bf428b6ecf74bb078c08d2c714c8b0362e0165c0b8e31ca2490084078478a68501ad3bed4f9⟩ (by decide +kernel),
  checkedHints ⟨25181681035447, 11, 0x4014e955e7c36f5755c07d5003cb714df3dc9d5c6b53613602582adf355b7ad9d5bc801e5839a50e2c844ceed0615d638a40d8b8059702e38c72892402101e11e29a17eae3501a7c9f5⟩ (by decide +kernel),
  checkedHints ⟨25181681039515, 9, 0x23d70b6ecf79bdd2ec34b833029ee55ae3509b078c08d2c714c8b0362e0165c0b8e31ca2490084078478a68501ad3a7cfb5⟩ (by decide +kernel),
  checkedHints ⟨25181681039545, 9, 0x13e9a76008e816ee55ad4d84d9999e30234b1c5322c0d8b8059702e38c72892402101e11e29a140501a7ce35⟩ (by decide +kernel),
  checkedHints ⟨25181681160369, 9, 0x410bb798abf5b75d8958655dcab509ba9b00ccdacf42e8b69b46811a58ec9916011031ee39449201080f08f64d0a23a0377969d⟩ (by decide +kernel),
  checkedHints ⟨25181681162905, 10, 0x1367da6ffd60f7c8cd42e368b6ef3b3dd2ee2b0095ee426e46c332397f32857e3a0967296a65690afacf42b4da3408d2c764c8b008818f71ca249008407847b268511d69d01bbcfb5⟩ (by decide +kernel),
  checkedHints ⟨25181681291315, 9, 0xc6593e32b798aa256ebbfad8440769e6ee55ad4def31b300c9a16b90eda3408d2c714c8b8e830714ca249008407847b26850ea034f969d⟩ (by decide +kernel),
  checkedHints ⟨25181681422387, 9, 0x8f28aa256ebbfade358142939d42d721db36b01a6492d48bdcd4da3408d2c764c8b008818f71ca249008407847b2685de43a80d69d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank37 : List ProvedWord := [
  checkedHints ⟨25181681425047, 9, 0x1c2ef3fed3be2dac9bd714300d94cd508b6adfaeaa61ff1b779c1eecf7dd023408d2c764c8b008818f71ca249008407847b268501bbcb4efb5⟩ (by decide +kernel),
  checkedHints ⟨25181681431197, 11, 0x2d388abf5b75d895e358000dc1eecfa6a5eb7c268b6ecf74bb0ee426e46ccc8e5f1ebd2f81ace397915a6c9768d0234b1d9322c022063dc72892402101e11ec9a1447406ef39bd69d⟩ (by decide +kernel),
  checkedHints ⟨25181681432733, 11, 0xef41428b6ecf74bbcdec22afd6dd76256d3b3cba73992ad4cef2df84da5a3b448a23ac956bdc84d9991cbe3d7a5f0359c72f22b4d92ed1a046963b264580440c7b8e5124804203c23d934288e80dde71afb5⟩ (by decide +kernel),
  checkedHints ⟨25181681432749, 11, 0x8004d8aa256ebbc6bfad9230696909812c9ee55a84dd4d84b2e5f04ab5d16d364bb002a9d6bd6eab675792018b8e3b2685a4d1a046963b264580440c7b8e5124804203c23d93428255a88eef2d3a3bd⟩ (by decide +kernel),
  checkedHints ⟨25181681433111, 10, 0xc746cfc74ad222d9b7795b30ff8daebb83dd9ef37b1e5157eb6ebb12bc6b032fcb7c3b55a8b181a83b64556bdcc8d815c876cdad1a046963b264580440c7b8e5124804203c23d934287501bbcb4efb5⟩ (by decide +kernel),
  checkedHints ⟨25181681433113, 11, 0x100ee3cfd6f92ed0a2dbb3dd2ef37b15b45512b75dfd6da76065f96f876ab503b806a11d0eda155af73236023d5c876cdadeb29f1ccb3f994058e169d67d0af22b249768d0234b1d9322c022063dc72892402101e11ec9a144743a80dde71afb5⟩ (by decide +kernel),
  checkedHints ⟨25181681433121, 12, 0x2008e814fd4292ec5512b69dbaef1ac6cd42ab580023b5341342d721db36bf2ccb7cf68aaa49d5ee6a6e46c002a9d688ed56deb6ad60c999209d164bbc900c5c71d9342d268d0234b1d9322c022063dc72892402101e11ec9a141223a757790ebf5a3bd⟩ (by decide +kernel),
  checkedHints ⟨25181681487923, 10, 0x172e3ea2a895baefeb78d6001dbdcab5a9bde6095048a29ae43b68d07160429cb93386658e298e830714ca249008407847b264536a034f969d⟩ (by decide +kernel),
  checkedHints ⟨25181681490587, 10, 0x11ebbda84dc8def3016dd9ee97608d07160429cb93386658e298e830714ca249008407847b264501ad3bed4f9⟩ (by decide +kernel),
  checkedHints ⟨25181681498297, 10, 0xbd7018d55a84dd4def3046838b0214e5c99c332c714c741838a65124804203c23d932280d69d3e405⟩ (by decide +kernel),
  checkedHints ⟨25181698996781, 11, 0x6471e5c19508ec27b93ab237537bcc0063525e73cadf64c244755ac6682ad56c108476dba11023b42924ead7303b1f30154476ab6ad602268492593a2c9760752348a647f0718a0c538be035d1ce3b24022063dc72892402101e11ec924c24474ea875daa3bd⟩ (by decide +kernel),
  checkedHints ⟨25181699004974, 11, 0x104cc6e675bf6340eb427a1579aef355b3ab56b0e6ddc8f591ba9bdab28b0f54ebc9bc4c190348e3b2677dd8d92d72517362582c1397267ecc617d459704cd1ce31c089f33c5ec9ade80440c7b8e5124804203c23d923d49309e6bbca35⟩ (by decide +kernel),
  checkedHints ⟨25181714715185, 10, 0x200ad44af73237537bcc08aa256ebbfad92d50bc58a16b90ed845ad665108f2b97f59d9342e8b46811a58ec9916011031ee39449201080f08f64d0a23a1d5a7406ed5⟩ (by decide +kernel),
  checkedHints ⟨25181714725405, 10, 0x1012a00076c8aad44af73237bcc08aa256ebbfad892a142cc9508e808eb2685ae43b6f594f8e659fcca02c70b4eb3e857915924bb46811a58ec9916011031ee39449201080f08f64d0a23a1d5a7406ed5⟩ (by decide +kernel),
  checkedHints ⟨25181714725421, 12, 0x1569eb25df7ae02853abdc89591ba9bde614f876f88ed57014fcf5cc9a144743ac5575d895b4ed633975b7496a8504ab5f160ebb081223a008edb7403aa23a0964d0b5c876c03ad11daadbd6d5ac19302593a2c9779246811a58ec904c8b0ea413ab8e31724034ba39c76480440c7b8e5124804203c23d9209a14474ea875faddaa3bd⟩ (by decide +kernel),
  checkedHints ⟨25304178433253, 9, 0xc5701ccfbbed0b4cfcb414990a59f19c3a8ab822b742beb3c279373ef4584177d40233f339267aeefb84dd7c841bd3ea26837a4906b2d62c6ea8cbfd1dd7be4d7388667e6033e44bcbf8cff4e248086702738a9eb4f2892402101e11e17ee499eb3cd35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank38 : List ProvedWord := [
  checkedHints ⟨25319329377735, 8, 0x4c900d2e8e71f37aebd80f6c3801d2fe3acd002a5fe3abdac370980b0131c87000369f0cff3f4a249008407847f8eb8df1a09⟩ (by decide +kernel),
  checkedHints ⟨25336223217847, 12, 0x41ccd7e2ffe4ed9f7f89fb556eddf6c09a9c7b3cf27a7dbb6f5bc4d52d45fecf3c9fe686917fd27e12ddba1b76e52f9171ade0d6e806a5fd5bf8ec428cd95bc5feff309e4df6d725560626e4d5febb6c0aa919cf4c23385fdba80119f99fc7793fcdf6c0b84ea4045c006d3cd7dff9a4b55bedb76f242d54aa4d1ff975ef9324cea5cd69859fc761957a5c082b9661670bfa139c155054f14bc09a052ff1d71ebb6c12559bdd49d04531a0ae4cfec597dd35e622b8b38920219c09ce2a7ad3c2fe801109901197288888678a5e07f8eff349a1b3cdf5⟩ (by decide +kernel),
  checkedHints ⟨25337296894135, 11, 0x40094d6dd62ea4c27f9ceb7dbebb86ddf59afc0527f9c9ee57b0ba80119f99e93fce75bed81709d48a9057ff9a487f2498016c9eff3496ab7db6edd1006d3cfb60cd00153c0ffe5e7b93dcaf6166a49f4f97e92e3d76d9f6f241b20039fa39c724c00884c808cb94444433c52f03e93fce75a1b3c955⟩ (by decide +kernel),
  checkedHints ⟨25337296959667, 10, 0x21a61aaba80119f99d12493eeff302e132b3be7a54bf94494800b7f34944b55bedb76e6a0b3724fa7cbf4971efcf5db67db05a962e195125caae8fc9d260c81256971a4a931f293019ce31ee3e0e00442640465ca222219e29781e8924ff343679⟩ (by decide +kernel),
  checkedHints ⟨25337298958519, 9, 0x40c678fc273ad0df5dc36efac9414995ec468939d6fb605c267506606a0494e81ab55bed81198e3e75a4c19a002a781f2bd9449201080f08fcea49a1b3c955⟩ (by decide +kernel),
  checkedHints ⟨25338471587053, 8, 0x205f5d171d795c109ae657600133a34b1c922c6ea8cbfd1f932892402101e11e4984df5a6abbd⟩ (by decide +kernel),
  checkedHints ⟨25351202346727, 8, 0x106a9cfd35d98325d1e1af2605c6b8ecda0001f0d59209f1ac3485⟩ (by decide +kernel),
  checkedHints ⟨25351235835623, 8, 0x10373576825daca6b07b8beca7634804b36c35827571c1a471d92171ae38001ec90490df1ac3485⟩ (by decide +kernel),
  checkedHints ⟨25368522867052, 8, 0x21cadea1dba2e9af9400759268f89e4c669056160420fcc70003d05c48277af76c75⟩ (by decide +kernel),
  checkedHints ⟨25383753887175, 7, 0x3445a6e5e82447bcdef24034ba39c775ee13016026390e0006d3e19fe7e9449201080f08ff1d04f8d⟩ (by decide +kernel),
  checkedHints ⟨25385826464110, 10, 0x4ace039899fa4ba7504877747e04d15fb6e827a3f0848414d656ee5bb2585e4d7213ec46c04c16f8d232583e24628154d1d8581c097c0038fd1da3e24525d793059ecf8a5853d959f61417a3570d65508454714b0bc4d2bc67c0a4b8171c63b2600cf97c220b9a19c768ea0e2c153f69eb4f14a752ea090ed⟩ (by decide +kernel),
  checkedHints ⟨25387025745687, 10, 0x479f881a0fb0bd49f68d6ed6185c93ddeed47b0ea2702589c65fa4a8b0a2d4dd812624d45d1ce3c4d108fcba6eca249008407847c4da4c0a03b07dc9d86d⟩ (by decide +kernel),
  checkedHints ⟨25392624960811, 7, 0x7aff847c0fe69b74ae1f6e560ca1f18b035435d1ce38448056a23e69f4979da6d36d⟩ (by decide +kernel),
  checkedHints ⟨25394292853017, 8, 0x3d3995b5f01d19b45d98a01dceefa6e0599fe26a5a49e80001e89a5d01dc4db51ed⟩ (by decide +kernel),
  checkedHints ⟨25400647727287, 10, 0x207dd6ed9ade25a9e793fcd0d24ddbfd5c4d5496aaddb010a33656ffcf2686c26b92ab0ba80119f99f927dda1ee05c264a684dfcd24c4d85dfcd279b45ce3f924979a93cdad55bb69d74fca671e8b552a9347fe79324c0eaf4b820197c99c02aa36a52fd8e2ce5c609ce8cb85544d4f50197953c52f71e801109901197288888678a5e07ff349a1b3cdf5⟩ (by decide +kernel),
  checkedHints ⟨25401213678261, 10, 0x6db8def92aa449b2ff3549dd3fbd1693606c6a2474c5f6aacd03535f41e36c7e4c8e88b35214b3a0167a2bec724a4ec7ff67176358989678e8259e37a0d492d22d30b970172f1bd002a7ab51bd06a496aa356545574775ef93002216d1c5c00a9e078448056a23e69f1bd24a4ef354edb1d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank39 : List ProvedWord := [
  checkedHints ⟨25411851982567, 12, 0x47bb7ffbe003258ff7fb7bb546d27da6ef176729da84fb0dda0ddf58f7bda296743264ad2d8a47e62e74510493a5c21a74b8d20b8d9cf1ce31ee3b3684e7725f2444f67e99f241d001ce71fa3d8f651001b4f867f2fd80110b68e2e0054f03e1af2593fdac37bb49aeb5⟩ (by decide +kernel),
  checkedHints ⟨25412925658309, 11, 0x41478f77da761b5bbb4dde2ed46e1b436b6dd5db4ecc2e067aa3db1fd85200da7b36d8f70d601c93a18f71c490134e0509cf8a5fe97b26874a6def506b2e935⟩ (by decide +kernel),
  checkedHints ⟨25412925724387, 12, 0x10013343526bfdacba0bb2371bb41d9947bbe924a0b99590f7b6c35b326bfe2ab4ed976137b2975dedbfde2ea36efcacb7fe069e8fe551d6480c2bf33ac786bfdaa2c29006d3d9b6c7b86b00e49d0c7b8e85db0734c8f9df8001fc964d0eff6db526be375af95⟩ (by decide +kernel),
  checkedHints ⟨25437441897895, 9, 0x899fe7c2acb7603db0dbb596d70b87eff9bc88bbfae0ee730466d2f9c7febc2f6f49321370b87ec9a8fe785ced86b0ece94d33e0111fb4ffe707600f17e1fbedeca249008407847ff3c2ff504b8d⟩ (by decide +kernel),
  checkedHints ⟨25456634113479, 8, 0x21ec157c13b3de6f7b9d5997b66a020b6d3d7b42a80f79201a5d1ce39449201080f08f04b8df6a3bd⟩ (by decide +kernel),
  checkedHints ⟨25456651801829, 9, 0x8002339267ad56e45c26d9a6415407b56b19a06aa9802c4906a5da0c538be035d1ce39449201080f08f24cf571b3cd35⟩ (by decide +kernel),
  checkedHints ⟨25461311738535, 7, 0x893927c11b46aa93b1ab2a2aba3f26112015a88f9a792686eae875⟩ (by decide +kernel),
  checkedHints ⟨25463012330263, 9, 0x10089e8af71323df2eed87b7c0c4f736ffda2efd300006d3e19e0007f8ee24a747b49aef5⟩ (by decide +kernel),
  checkedHints ⟨25463408367335, 8, 0xdc63a27ff66515f0d493dcc7bfce2e0c974786bc99482e35c766d28800da7c33c000f86ac904b2e94d⟩ (by decide +kernel),
  checkedHints ⟨25467307296795, 9, 0x13eb617fb919b45d8cac4e777ed74bb0377f24bf8944c0b0c4c44f4000f91ea27136d71add51ed⟩ (by decide +kernel),
  checkedHints ⟨25467307297693, 7, 0x2000001f891ed29ddeb7bd⟩ (by decide +kernel),
  checkedHints ⟨25467387190509, 9, 0x10072d9bfc9d67d19f933d777dc8b84c737676cffe6baf649a1699f968293214b3e33815763385fb15d53e10e97c08adf12e55c0162d2e0156f15ba15f59f9373efea2da0273153c37a496ab2d62c6ea8cbfd1dd7be4d7388667e6033e44bcbf8cff4e248086702738a9eb4f2892402101e11e17ee499eb4d679⟩ (by decide +kernel),
  checkedHints ⟨25467387197677, 11, 0x853539f24b4f6c7dcaeefacaac29a975a4b696d3cd3549ea1feda7b13abedddf722e132b38730110e6c4b8440e5d0afacfc9b9f64bb00273153c92d56fb72d62c6ea8cbfd1dd7be4d7388667e6033e44bcbf8cff4e248086702738a9eb4f2892402101e11e17ee499eb4d679bde875⟩ (by decide +kernel),
  checkedHints ⟨25469364803239, 6, 0x1b6e011b41a9a991b5aa8d595155d1f9308900ad447cd3c9343485⟩ (by decide +kernel),
  checkedHints ⟨25469404598821, 8, 0x34dd95f055f6cad1ad86c2a411636392401a38e00079279af76d8eb8d4ed⟩ (by decide +kernel),
  checkedHints ⟨25473563563579, 6, 0x81d46668317fa3f274983214c349839449201080f08f4492679⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank40 : List ProvedWord := [
  checkedHints ⟨25473829641453, 7, 0x11b325701acf09e4cf5d16b9822e06af542772f8356aa2c6ea8cbfd1f932892402101e11e499eb3cd35⟩ (by decide +kernel),
  checkedHints ⟨25478507337447, 6, 0x4056aea4ec0c9747e4c22402b511f34f04eaed0d⟩ (by decide +kernel),
  checkedHints ⟨25482369073627, 6, 0x4468058e89e9b0a249008407847a2605a5d⟩ (by decide +kernel),
  checkedHints ⟨25483657668667, 11, 0x43aaa1f787d9f591db139ddbf6f97dfb58675994bcc64da4b25d7d92eea5850d3249393792029327431ee3d1033b3f356338001b4f8678001e27eec924e263adb505de9d⟩ (by decide +kernel),
  checkedHints ⟨25483674816199, 7, 0x80052c1c1a471c5214571c000f1482787757579⟩ (by decide +kernel),
  checkedHints ⟨25483675863763, 7, 0x800d70edb5814571c000f14f0ec2517579⟩ (by decide +kernel),
  checkedHints ⟨25486485689773, 6, 0x40c90001f4929a83485⟩ (by decide +kernel),
  checkedHints ⟨25486493816551, 7, 0x1125b93cbecda192e8e357932905c6b8ecda0006d3e19e00078d56482485⟩ (by decide +kernel),
  checkedHints ⟨25486527305447, 7, 0x26071f0e4a9be9e7300153c139dacda09d5c70691c76485c6b8e0007b241243485⟩ (by decide +kernel),
  checkedHints ⟨25486577186605, 7, 0xd94bb7cb2c6564ad36da760236e260bb5aac16d2f86e7533e483ace8e3f4708900ad447cd3f93f3ac3485⟩ (by decide +kernel),
  checkedHints ⟨25486577198893, 8, 0x4c2cbb7ccaa6fb2cb19592b63ba6d80236e260bb5aac16d2f86e7533e483ace8e3f4708900ad447cd3f93f3ac3ac3485⟩ (by decide +kernel),
  checkedHints ⟨25486577201197, 9, 0x2776efacaaf24195a6db4eeca5bf7c046dc4c176b5582da5f0dcea67c90759d1c7e8e112015a88f9a7f27e758688ed8e875⟩ (by decide +kernel),
  checkedHints ⟨25486577202021, 10, 0x2035ddbed3a755a7ddaee26dfac32539cd9d254cad36da765a682da5f06a06e7533835c903247c33a0e738fd1c022402b511f34f46df92c36c753b43a935⟩ (by decide +kernel),
  checkedHints ⟨25486830935277, 8, 0x13240756c7030b08cfccf9341322c38b78ff4703ac9347c9bc9842684d52167d8e5124804203c23f2682679a9d⟩ (by decide +kernel),
  checkedHints ⟨25503665493421, 7, 0x8ad05902df9cd3998b533ae5da40d5241a85e638e0007d27e77bb485⟩ (by decide +kernel),
  checkedHints ⟨25505951338854, 12, 0x71755f86c0a91eed687588dd75c376b7c18c16f80c94aa094ea2bbdad864862848ac2d3301d649a3c8b8914975e4e6963e00153c5322b0f63570d7b530bc4d1a0e2c0853972670ccb1c531d060e299449201080f08f64c8a9d4ba8257931d0ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank41 : List ProvedWord := [
  checkedHints ⟨25506085548398, 11, 0x115f0131985e4d722361db0c90c5091585a6603ac934791712292ebc9cd2c7c002a78a64561ec6ae1af6a61789a341c5810a72e4ce199638a63a0c1c532892402101e11ec99153a9750487531d⟩ (by decide +kernel),
  checkedHints ⟨25506085564780, 13, 0x30da9bab72c52764497aeb6e357fc8f5d7ec46c3b75d6048f7f925de8b8eb11d90da7bbbd723df2ec001a3e27c7a87f66ff787ec3243142456169980eb24d1e45c48a4baff3c9dd5d9811a58e5d53ac8b006ca73f11f0d6139c0054f14bcbaa7543fb37fbc3f734b1f000a9e2991587b1ab86bda985e268d07160429cb93386658e298e830714ca249008407847b26454ea5d7f90498ea76875⟩ (by decide +kernel),
  checkedHints ⟨25506089730926, 9, 0x1c50af82da03ac934714f271d060e2981083f31c000f41592094eabcef50ed⟩ (by decide +kernel),
  checkedHints ⟨25513890944711, 12, 0x2046ff610c969d3debcec36b77617fbc5db67a7df0089eeae98f487857a3dd9ef62dbf7e2c7c6562abce8b6b6d69d8350efd0f49fb5bec8763500153d938bf763dd0ec63e5fecda5ffdf45ac03927431ee3d1fa31694c71c000da7c33ff7d12404d3814273e297fa5e2d592435e77574a6f76935⟩ (by decide +kernel),
  checkedHints ⟨25513890946279, 12, 0x40ebf909f7dbf7ebb0ddc36d06c237fb0864b4e9ef7f96eec2ff78bb026a64c4f457a3dd9ef62dac7a1fbe58f8cac55b1f5b6b4ec6a002a7b2717eec7ba1d80724e863dc743f631694c71c000da7c33ff7d12404d3814273e297fa5e2d592437575e74a6935eed⟩ (by decide +kernel),
  checkedHints ⟨25520936924973, 7, 0x3658028e5616fa369ed236976c16d2f86e7533e483ace8e3f4708900ad447cd3f93f3ac3485⟩ (by decide +kernel),
  checkedHints ⟨25521058489671, 6, 0x11a49d01be82767bc900d2e8e71ca24900840784782737a3bd⟩ (by decide +kernel),
  checkedHints ⟨25521117933934, 10, 0x202ab909f62361db568c90c5091585a6603ac934791712292ebc98ca73fd294c698c4c714c8a0e7fa48a0bd61ec6af6a61789a341c5810a72e4ce199638a63a0c1c532892402101e11ec99153a97504875⟩ (by decide +kernel),
  checkedHints ⟨25521192709351, 5, 0xf175b4096b3909eae6704a8bc900d2e8e71ca24900840784782679⟩ (by decide +kernel),
  checkedHints ⟨25521192830245, 8, 0xbc51279e9416f75e728f273ff1a22e31a2cb704c4dfd5e4806974738e5124804203c23c123c80ead5⟩ (by decide +kernel),
  checkedHints ⟨25521192840471, 7, 0x447c18d165bc4d8f32892402101e11ff57c6ad5⟩ (by decide +kernel),
  checkedHints ⟨25529946473739, 6, 0x27cfc7170274aa55c3ecb92b40ffa0999d82924bf92e8f498448056a23e69e0979d36d⟩ (by decide +kernel),
  checkedHints ⟨25529993991911, 10, 0x8d989ef96dbabf55b723566f5fdccac3be94fc748dfffb402d121c1d32aceca44fe1d59df8aa536db64aeaec065eab681d5d0965eab6d721bb0eb84c043d89eb2f653699a1faee0aab3b56d808d2c724c8b51602c5c2635338071fa3f26011031ee39449201080f08f6492612c37fb6faeb5⟩ (by decide +kernel),
  checkedHints ⟨25529997656807, 7, 0x1aceb6e8ababb93feceb2b39fae4377ddb1ab2a2aba3f26112015a88f9a79243aff6eb5⟩ (by decide +kernel),
  checkedHints ⟨25530010765031, 9, 0xb2fada510abe1958ab2575b7abb518e7c09313d65eca6c092f3f5dbe155676adbce830bb53417733ac704a8b03cd91f9324c022063dc72892402101e11ec904c2586ff6eb5⟩ (by decide +kernel),
  checkedHints ⟨25530061095863, 10, 0x51b8b6d4df63d45b6bef64ad36f5766740327935cd8fb0dd955802c5c2635338071fa3f26011031ee39449201080f08f64926868757deeb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank42 : List ProvedWord := [
  checkedHints ⟨25530061096759, 9, 0x1248dbe05364a98fbd5dd36c2843be617049fe51b4a7b96db484b864924877fcc058b84c6a6700e3f47e4c022063dc72892402101e11ec924bced0d7deeb5⟩ (by decide +kernel),
  checkedHints ⟨25530062697141, 11, 0x125e0a884a00b8e496aa5bf53b667d1b4d7d01e36c7e4c8e88b35214b3a0167a2bec724a76a4ec7ff61292774fed26c9776980290c76aa498def2a7cc29896724b4809a0a9e496aa8da356545574775ef93002216d1c5c00a9e078448056a23e69f1bd24a4ea76f35b1d⟩ (by decide +kernel),
  checkedHints ⟨25530064705255, 5, 0x40c2acdc32bd9fa6718b4b471fa38448056a23e69e49d5d⟩ (by decide +kernel),
  checkedHints ⟨25530064765879, 7, 0x91d02368d552763565455747e4c22402b511f34f24d0dd6afbd⟩ (by decide +kernel),
  checkedHints ⟨25531731628398, 10, 0x412ffc43d91ef977fdba68eeac2caa44be27f508d681282f75c4d35820beffd833482827bab0b0693d3f1715fd03ac9347eebc9e1701083f31fba83340054f03c000feea82827131d77a875⟩ (by decide +kernel),
  checkedHints ⟨25532111066855, 10, 0x228c3afc55d5deb5963fbb7ffb546d3778bb98d89a7ba0c15ef98f627bfdb0a401c93a18f71d9b50bb60e6992c7be4fca200369f0cf0003e1af25921d4a693565d⟩ (by decide +kernel),
  checkedHints ⟨25532127839975, 9, 0xd8f815e15d9b7cc7b3dd173b5be2bd89e94d8660c9747b1ef9331314b070b8d71d9b5736a6f6a99ca200369f0cf0003d4fdd920915dfed65d⟩ (by decide +kernel),
  checkedHints ⟨25532127844070, 10, 0xc4f8013257577adbd6b04141649ff0339491fc4c63d15e90f4b3a7bc5c81263dc4a0b09ef0af71202750498f487b13d690649a39669480eba903a3b47c4d8f7c9835232587bc4cc68b8f0d6011031ee3b36be77b409d4c721c0841f98f0d4a200369f0cf0003e1aa0ac94ea09fed65d⟩ (by decide +kernel),
  checkedHints ⟨25533184808675, 11, 0xd8fbda2b3192c9697796f43b6d49aff6b2ec6ed07763e32d2544bfef6d996c7a8e27e1abfbfdb7fb7ec7c6564ac5565d8069b2a192c7a1d26bfdaa2e45932975df97f6ddf1751fb596ff58c5200da7b36d8f70d601c93a18f71d0bb60e6991f3bf0003f92c9a1dfed26b6d75af95⟩ (by decide +kernel),
  checkedHints ⟨25537936164068, 9, 0x800fbe827fb71ae8b8eb3aa15bbcfea8b81605124804203c23df7dfed848275ad35⟩ (by decide +kernel),
  checkedHints ⟨25537971244603, 7, 0x1eacb596b24f467bbdd91700c8530d260e5124804203c23d133cad5a9d⟩ (by decide +kernel),
  checkedHints ⟨25537991218987, 5, 0x469092307a4e48000fa4a2485⟩ (by decide +kernel),
  checkedHints ⟨25538019571895, 12, 0xd8fd27ca522622adf584995047d27e1258fc4a8ab0932b254c7de358040bfce6f7a7e0791fce6f61249ae6c7ddf581f7687bceee45c0b04cd7ddb5e81945ef92797a23de6f792694a66ed71e92cacfb76ff3c992636702113383cb638b3b76e4dca61cee6d3ce0f4c0a5fcdad54b8c139d1970aa89a9ea032f2a78a5eddae3d13be9fc9bf5736fa612fa4b26864de6d6aa109a1354859f639449201080f08fc9addbfcd27c6c243aeb5⟩ (by decide +kernel),
  checkedHints ⟨25538021636279, 8, 0x2534656c7eb6eb6e8ab0992b8d60126b9b1f77d60124fbb22e05e4ad36340d401ab552892402101e11e53da4c243aeb5⟩ (by decide +kernel),
  checkedHints ⟨25538021766199, 8, 0xc283ef075916a2e0594aae6c7ddf5e4ad36340d401ab552892402101e11e53da487584eb5⟩ (by decide +kernel),
  checkedHints ⟨25538025297319, 8, 0x1000e8f9296de4c01a8001f2db4926a1d485⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank43 : List ProvedWord := [
  checkedHints ⟨25538040825703, 7, 0x2628921db11b78c766668000fc4824a6b0deed⟩ (by decide +kernel),
  checkedHints ⟨25538047055591, 10, 0x4fee2db62aab6ce55b6b2f63d4a35b694d8ab25485812d4255b418aafbf6dde4c12923e32586c24935cdf580234b1c92f3ec8b516f56355da4c957d0aaadb0162e131a99c038fd1f93008818f71ca249008407847b2492c36121d4a6eb5⟩ (by decide +kernel),
  checkedHints ⟨25538050725607, 9, 0x13cd6debffef25b6ccbfdf6fc95fe2aeb592d15cf6fddf5f76ed34cfc498be01c7e8e356545574716bc9879c02d38004d054fda7c33c22402b511f34f16a490ea53485⟩ (by decide +kernel),
  checkedHints ⟨25538057475815, 6, 0x1092a2b400d1c70003c93dda53485⟩ (by decide +kernel),
  checkedHints ⟨25538057733285, 8, 0x425548293ddab57132527127f4ab959b6faba848fd7363ee7300350003e5b493ddab579ae35⟩ (by decide +kernel),
  checkedHints ⟨25538063828711, 9, 0x8150e7c8ab2575b642d4639f024c4f597b29b044a63265f55f6bb402135da090aaadbce830bb53417733ac704a8b03cd91f9324c022063dc72892402101e11ec904c2586ff6eb5⟩ (by decide +kernel),
  checkedHints ⟨25538063828846, 8, 0x2f15b7c0935c876c46c112e355da0109aed0485556d808d2c704f4da8b03cd91f9324c022063dc72892402101e11ec904c2586875⟩ (by decide +kernel),
  checkedHints ⟨25538067498727, 8, 0x7b7f81a5dd79324c002b34a5fb4f16b08900ad447cd3fba827fb485⟩ (by decide +kernel),
  checkedHints ⟨25538067498862, 9, 0x5e2b6f8c5e73e0963feecad5b601e6c8fdd79324c04ea63806d3d0533f6276298d8cf1992e0015e638448056a23e69e82f7504b0deed⟩ (by decide +kernel),
  checkedHints ⟨25538069859565, 8, 0x26495b9f3b97c2d7b448bd2892402101e11e23d61b0904eb5⟩ (by decide +kernel),
  checkedHints ⟨25538070381934, 6, 0x4ea82892402101e11f0904875⟩ (by decide +kernel),
  checkedHints ⟨25538070382030, 7, 0xc4f0f212404338139c54f5a79449201080f08f1abdd61209⟩ (by decide +kernel),
  checkedHints ⟨25538086647991, 10, 0x109e41e4c5f814935cd8fb0eb2ab25127a7c227a7e3736b5521334fd24e6d253124e6d6aa0d725299c7b2cacfff3c9926d9c0844ce0f2d8e2cf9365c609ce8cb85544d4f50197953c52f71e842684d52167d8e5124804203c23f26ff349a1b3cdf5⟩ (by decide +kernel),
  checkedHints ⟨25538086680743, 11, 0x10961cbefe940ec2acfc3a96fdd1bd174d64bb09e41e4c5f814935cd8fb0eb2ab06884cd3f4939b494c4939b5aab76f25299c7b2cacfff3c9926d9c0844ce0f2d8e2cf9365c609ce8cb85544d4f50197953c52f71e842684d52167d8e5124804203c23f26ff349a1b3cdf54ed⟩ (by decide +kernel),
  checkedHints ⟨25538088679607, 7, 0x839927c01ab55b1f653d81e7126b9beb08cc71e932892402101e11e492ab43679⟩ (by decide +kernel),
  checkedHints ⟨25538088743095, 8, 0xd3154cb6dc94a7d378da5fde13ff2955cd8fb0ebbeb991a99aa94f69d1449201080f08f24d0d9e4aaeb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank44 : List ProvedWord := [
  checkedHints ⟨25538091888823, 7, 0x4cb145dfd5a7de2ec006ad54c90001f49feb4349aeb5⟩ (by decide +kernel),
  checkedHints ⟨25538115760821, 10, 0x5276dbf89823a82da5ba76c96816d796fc984746c6d2dfcb724a76f734da137b5666599f0c891fd8fc984589291d317f045a22c0d5a9062d6cc52a8b675102cf457d8e495ab24a5f00039ce3f47e4cce86976806ad56d36340d401ab5508900ad447cd3d1b724f354edb1d39d⟩ (by decide +kernel),
  checkedHints ⟨25538116794157, 7, 0xe4832b4dbd6b0aedb2b71b1aa5323690591b5aac16d2f86e7533e483ace8e3f4708900ad447cd3f93f3ac3485⟩ (by decide +kernel),
  checkedHints ⟨25538117768237, 7, 0x259692b4dbaeece8ece24a36804946d6aa18559b8657b3f4ce316968e3f4708900ad447cd3c93f3ac3485⟩ (by decide +kernel),
  checkedHints ⟨25538117768935, 5, 0x1030ab370caf67e99c62d2d1c7e8e112015a88f9a792485⟩ (by decide +kernel),
  checkedHints ⟨25538117771805, 8, 0x40a6dfea9364bb4ed8676b6fbb1ef77b21b33a3b38928da01251b5aa861566e195ecfd338c5a5a38fd1c22402b511f34f24fced36ff511d⟩ (by decide +kernel),
  checkedHints ⟨25538117793333, 6, 0x21438be18559b835032bd9fa6706b92c2ea192f9c7e8e67434bb40356ab69b1a06a00d5aa8448056a23e69e8db92485⟩ (by decide +kernel),
  checkedHints ⟨25538117829173, 9, 0x44dfa9b745a4da76edba3a5ab24a5f00039ce3f47e4cce86976806ad56d36340d401ab5508900ad447cd3d1b724ff6eb511d⟩ (by decide +kernel),
  checkedHints ⟨25538117838637, 7, 0x84a92b4dbd6b06a94c8da01251b5aa8d595155d1f9308900ad447cd3c93f3ac3485⟩ (by decide +kernel),
  checkedHints ⟨25538117857972, 10, 0x4ecc9dad3ef176fd7a7ecb6ccafb17237022506aa79d51c9282a758c8aa46d0162e131a99c038fd1ca7bc98a63633c664b8005798e53d99d0d2ed00d5aada6c681a80356aa112015a88f9a7a36e829279ad8ea76935⟩ (by decide +kernel),
  checkedHints ⟨25538124060391, 4, 0x1001a38e000792485⟩ (by decide +kernel),
  checkedHints ⟨25538124148917, 6, 0x406951fd8fc9a661688b035a9116a4d457d8e492aad36340d401a8001ed5724f35b1d⟩ (by decide +kernel),
  checkedHints ⟨25538124149425, 7, 0x94982a21d5e6e4b539208b1b1c92891ab2a2aba3f26248c1c000f449279adb5b1d⟩ (by decide +kernel),
  checkedHints ⟨25538174079342, 8, 0x10e500759268f89e4c669056160420fcc70003d05c48263a98e875⟩ (by decide +kernel),
  checkedHints ⟨26625444631399, 12, 0x2e5d1dabbe6de177e8ffb03787daf30365710e94c5e2b46908e8e388fb11a022d71ca3966a5403198bb97f59ca3de6e6536408c74fe15f59c0058face23e9b1e3f5244bf4834b19c21ac67fcd0678f804ce3b747c8add0afacf22b0eb506d0eba2cecc2543761d72bb11b6e642613306de5ca73f1ce73ee0936ef9c9839f7915874aeb5c3ee06c1b7230c652aebbd5d895eb5b4ec3aae269785964b216708b3612f35a5ff8c7d40415e72e4ce9484559a34c664adfd89d3e9f6a73924a7500b9718ad4ee3d3e0b14b8cddf7a972e31c6912b83b274fdc5dd2e11723e1b18e3965cf8c6d734299a7e39ee38c7c1ca3a5791fc2d8945a0eacaa72ed1e2c109a67d92e0844cf39704a0116d9766f69735312558d908b7c92f4a99ce2c005802dccfc574adf0aeb1c22c0423016892fa500a9465c52e7140f39929551697038ed1c9403680acbc65e92e51d1f49003e6f8678a5f717c8ac30babcd754ed⟩ (by decide +kernel),
  checkedHints ⟨26853132736231, 7, 0x4f6eca81adf6de5545a5fd2b87d8615c70003d841b5576aadf5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank45 : List ProvedWord := [
  checkedHints ⟨26862478034798, 11, 0x189e95f29a131956ec74e267f0db1bb3e7237e5633a6f9521a409910f13529416d5354a5aa361d4b102cd47f0734a11d0d20458063dc7c1fa6c4de115304255ce5ce26390ea350580b1c0b2dfa6daee26c32899f0099e72e1e6f8d85758e007a6ca852f03fa6a8de16136b55579⟩ (by decide +kernel),
  checkedHints ⟨26898847188842, 12, 0x3598084a3982aee6e8b77f2fe70666d67b5fd0399cc9073e5fb2dd45d178626ed76fd799c1bf8386918bccd99919516182004c721ee92aeea80002bdc721cb3706a520b12243568acdd34aa2cd90d22e70d315a41602e38c7062947c63de6e65320b3e494098b15f5cb8d209d51f74b800e972cb99d0d282d1cf71c63e0fa2e0de14208b7c674bc25e6aea11f4032797de9c12a33836017f9bed9b0964538be2e71573a5fa9a4a39167c5ce0ba959dd2f09573800eaea02dd8b762c12d15977a43a88ae42c83bc702bcc721d450a96c7fce0e5ace23e85a5f2fe338192ca8d9f19c16bb32c7e67d1545915d5244bf4834b19c2ab2a967fcddce72d0abd80dbf168d90055bc56e857d67324cd1c529859ff8de970000e00297c47cd3f45c1bc2c2dd57959d⟩ (by decide +kernel),
  checkedHints ⟨27059810479207, 7, 0x40b9e9dbd580c2a363cc6963e18571d4502ccb1c000f51586f9fde9f5⟩ (by decide +kernel),
  checkedHints ⟨27174349177783, 10, 0x13133d585f72361375361a5606deaf86c0cae359d8785d16d361c6ae49a3736752aaceac35ce55828d3e11d0d20458063dc7c1f85000f4d950a5e07f0ac2234055e779⟩ (by decide +kernel),
  checkedHints ⟨27174355469239, 10, 0x2575a980167f1dd160ac797f63fefd9b9c15d6c7167f1d69abcef393d9e6373ab981c573957f7ed73001b4f3c773ac000da7c33c000ff1de14055e446ef3f1⟩ (by decide +kernel),
  checkedHints ⟨27174477958711, 6, 0x788db87cb93eb81b268112ecc1f411e549419b17e1295226390ef4e0626a3fb5115f638448056a23e69f9378579⟩ (by decide +kernel),
  checkedHints ⟨27174486476983, 8, 0x123b3ebff169bd1bd167d80e13eb43666e3b6054b639f565f7936b9b9b9e40438001fc3434fafc6f94ed⟩ (by decide +kernel),
  checkedHints ⟨27174600836023, 10, 0x49bb9f173373036f57c3793ed9572030e756e745b4d8f9c9ef8774dcd9d4aab3ab0d72237f1823a1a408b00c7b8f83e75000f4d950a5e07e75616e4055e779⟩ (by decide +kernel),
  checkedHints ⟨27238913934887, 7, 0x3951520a96c7fea834b6b2ab6600da7e768001ffd506fc779⟩ (by decide +kernel),
  checkedHints ⟨27264948378860, 7, 0x1034adb4009d2a5c82fb1f3ba90691c7e13bfdbc80874dec20b803c000f09de1049f581d⟩ (by decide +kernel),
  checkedHints ⟨27265968909421, 10, 0x2fd5f435b8595035b27fdbe69c95bea3497a87fbf6d8ef6f982698af94752d8dec0a2df77dacf67cc9097747e2d45b8dfeb0a8ddf31601f0dc8c7f0728e095c2c863dc77e637b0d8a73f9169348062bf4738e095d91c2cd2018afd1ce3eefa00442da38b80153c0f000e2db4f867eefafcb08f3fbd⟩ (by decide +kernel),
  checkedHints ⟨27301141417286, 7, 0xa8c020b2d53771364262b3887e6de19f4f97d45bdf60599638001ea2cb5416f901d⟩ (by decide +kernel),
  checkedHints ⟨27334562582215, 8, 0xa8df3e1c55adfee637723600599638001ea28f3355174da9f5⟩ (by decide +kernel),
  checkedHints ⟨27334688419015, 8, 0x47a006151b1e634b1f0c2b8ea2816658e0007a8ac37ccd51de9f5⟩ (by decide +kernel),
  checkedHints ⟨27385708680935, 7, 0x1e2fe7df44d95617013ac2abbe5641625eedff7edb030ae3faf533f4f93bd0003c27585576aabd5⟩ (by decide +kernel),
  checkedHints ⟨27402351679207, 7, 0x56a0002dd855746bdb7c25ffced2f7755d61ee646e378d6f8135e5f6155dd2a55525f55d07ccc2abba54b920b12f50ff7edb0c2b8f1bd80110b68e2e0054f03d85575ead55⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank46 : List ProvedWord := [
  checkedHints ⟨27402351680743, 6, 0x13936952cd1bc6b7f4a9727d641625ea1fefdb618571e37b002216d1c5c00a9e07b0aaebd5⟩ (by decide +kernel),
  checkedHints ⟨27402351680749, 7, 0x828ca897a0b99f925e8d6a1fec2256dc5bed1d84130c2b8f1bd80110b68e2e0054f03d85f9f6d81d⟩ (by decide +kernel),
  checkedHints ⟨27402389458375, 10, 0xc47a82e0794713f1f122379c17fe5ffba5fe2e4f0f973a5417d9f5f545d58282726c458f9dd48348e3f0baf677fb22de9f79010fe3a9bd80006d3e19e0007f8ee0bc209f8bd58ed⟩ (by decide +kernel),
  checkedHints ⟨27403022634215, 8, 0x20654056f1bd8d40056ec237faa3618571e37b002216d1c5c00a9e07b0df283779⟩ (by decide +kernel),
  checkedHints ⟨27403022634439, 9, 0x228e86d8dda2ef7980d3b3fd34611a8611bfd86d51b89b38b80099c0c2bac76186de9b0a405a618f71c30ae3fdfe80110b68e2e0054f03d8506b35be4f9⟩ (by decide +kernel),
  checkedHints ⟨27406466920685, 8, 0x80d0cd91fe1ee55a8ceea6c24c57684f53bb3ab30b04d4b1f86e7645ed716fbce8ff540744c721c490134e0509cf8a5fe97f092ed0aad779⟩ (by decide +kernel),
  checkedHints ⟨27406478744123, 9, 0x3dd0573fbf66d77d60031f329c5d29b59ef34acefa4ab28f943a7fb3215c9ae2e10afacf93526c016be9ea2416063b52195717c0c28e718f71f2680b4b9cb9731351fda88afb1c00885b4717002a781f93584056e779⟩ (by decide +kernel),
  checkedHints ⟨27406478751803, 8, 0x4c7717055c3494b32d54226099f1a42bb098d25d8526a4c6c32ae2f81851ce31ee3e4d173aa716fec7c9b002216d1c5c00a9e0798d6101779⟩ (by decide +kernel),
  checkedHints ⟨27406485062327, 10, 0x12ba0baadca4db4ddcec36de3df1bab3363cc098c0b3be772ff8eb72d5a22f2ab9f0000da7c33c000ff1d7ed36bf1be40519d⟩ (by decide +kernel),
  checkedHints ⟨27406501077789, 11, 0x27f79cfec3bebc2bdfeeba72afe00003f06bf3d3a3c9f2c3a3bd85d9ed⟩ (by decide +kernel),
  checkedHints ⟨27674377323367, 10, 0x8f9bc9758ca8eb08f1ffbb70fb06dc0d80668eadddb0f65d605c0d30bad0f3a2d26fe37c622e6154b6e418571d851e6535e719f616d76014cf52d8e0007b0a3cb0c7551d6e579⟩ (by decide +kernel),
  checkedHints ⟨27674377323374, 11, 0x16ef30fb2df066d6eed87b2eb00b85bb3181a4158535a41479d169366d02d2976c716e912fca65445e0fd96e82b0b6bba21a97a830ae3a0ac2c480299ea5b1d0502107e638001e82b0ac23cc7551d6e579⟩ (by decide +kernel),
  checkedHints ⟨27825137522407, 8, 0x22db6b882c18571fba806d3c5ac000feeac3037c6df5⟩ (by decide +kernel),
  checkedHints ⟨27825187854055, 6, 0x104ae3aad34e7b2fe15d8430ae38001ec33c8aedf5⟩ (by decide +kernel),
  checkedHints ⟨27867306047671, 9, 0x100022d51fb34f3fd53b4c6e7ffdd2f9d569a73d97f0afa7fb002a7eef60007ff59e53b7e307de9d⟩ (by decide +kernel),
  checkedHints ⟨27867306047719, 9, 0x200045aa3ad69d996b679fea9da6361fd746ee761d569a73d97f0aeb5ba7fb00003dd77facf29dbf1e1d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank47 : List ProvedWord := [
  checkedHints ⟨27901104755943, 8, 0x1e9f87cdfcd731bf61bbeed87d625f28b4be4374ae1f60c25d618571c000f6121a0da3d5e75b9⟩ (by decide +kernel),
  checkedHints ⟨27937578424039, 8, 0x13bbb0fb03daaefdb6ad477823a1a408b00c7b8f83801e9b2a14bc0f6106dbeb7bd⟩ (by decide +kernel),
  checkedHints ⟨27942257924651, 10, 0x199f149a0b9b309fd0ab8d672df726dced26c0d354703cdb1e4599ef26c034a12630aeb1cb7d945951b4494e29359d617d20365fd2e134016600d4bd69f11f34f915858ea7cdd5⟩ (by decide +kernel),
  checkedHints ⟨27943758780061, 7, 0x212bec8bc1b0259c21d002a7843b9dbcbf7b506c6e4b806cf2ce3e6000a9f0cf28800da7c33c2fdceaacce9f89797f19c000da7c33c000f0bf721dddeb35⟩ (by decide +kernel),
  checkedHints ⟨27944691828583, 9, 0x80034a358551dd1693679c0e7545f3352350615c751ac2854859c616d76014cf52d8e0007b0aa35854763a88d⟩ (by decide +kernel),
  checkedHints ⟨27978031908667, 10, 0x401b43762366d61d703adbc2df2206fa9592a42f1ac114b3ea2885e85546b69045994d1792c331ad67aa293347fcd039725c0a67079d97ce3f47d1404b1cbe852ce0215f59ca249008407847e8bc944b8d5e75ad75⟩ (by decide +kernel),
  checkedHints ⟨28094485922535, 9, 0x417ffede57a88b616000898a675edc2e00da7af68001f5dbe0abd63aef3f1⟩ (by decide +kernel),
  checkedHints ⟨28094604019863, 9, 0x11a704d51161357e2d360ad40a22c0399c000f816f9f8c1f53b5eaf8d⟩ (by decide +kernel),
  checkedHints ⟨28098004260068, 8, 0x2c5cf1a88c9dcfc968f9dd48348e3f084d3d3772f2021c000fe109a092167aa0d⟩ (by decide +kernel),
  checkedHints ⟨28099047097271, 8, 0x4d1882e1e40438001fc2037e31d5eacf5⟩ (by decide +kernel),
  checkedHints ⟨28109730946315, 10, 0x89998ffcebd7b3f0bd49f735bc9dbb581d25422793435bbbc5dc76ca5eda93669cdafd13c9be628680054fa1a89f1ec35d0ec88e6d96bf9d8752348a647f0718a0c8530d260fc9039725c0a67079d97ce3f472892402101e11fc944d0d21b7cb8d⟩ (by decide +kernel),
  checkedHints ⟨28109932272651, 8, 0x418c16d2c744cb551702f2347f0a1a44f27240a9b39c0052f44f279b65ac3a91a45323f838c506429869307e481cb92e053383cecbe71fa39449201080f08fe4a27e7685⟩ (by decide +kernel),
  checkedHints ⟨28115104437479, 7, 0x23e6369e7e8684d56db8d81dccf2136274435458676ff5de60003e8690d9e6aab0d⟩ (by decide +kernel),
  checkedHints ⟨28134431807157, 10, 0x49a46f877323613601b4fccf243597dfc6025dc94e7df93eea8b0868e3d8dae6006899c1ade60003cbb77e679febcd6aaad5⟩ (by decide +kernel),
  checkedHints ⟨28141795443607, 8, 0x65b808ebf129ee5b7a3b0f884ec1ce25ff8e0a9362b6e5fc14458f2021f050000fc1787e31d686bd5⟩ (by decide +kernel),
  checkedHints ⟨28149331334955, 7, 0x815ca26fafbb6077313ec7306be00d5aa80007a2686a0ecf688d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank48 : List ProvedWord := [
  checkedHints ⟨28159028366795, 9, 0x885c36fa758da89ceefc6eeac02fff3defd76a0d3ad49f67be4cc34a2f874d51ac3f66cdfb68000f51546a24a6f76e4eaf5⟩ (by decide +kernel),
  checkedHints ⟨28159226184631, 11, 0x1020fa176fc4a7b96dcf5e8ec3133d56e56b03d56e64abaed6b60215b741f032b772dfe2e3b1d7d770db58d3262a4df2e74aad5bd5c570f9ba7ea39f169b49ba6acdf25a099eea0dad8e2ce22cf8d54ce813e898ff530055534e0755597c47ad3fe31d5c75b983ed0d⟩ (by decide +kernel),
  checkedHints ⟨28186341558075, 9, 0x158ceddedfe9ea6fb7dec034551da5ed866e600da7e8bbdb0359c000fd173aa8ea25daef5⟩ (by decide +kernel),
  checkedHints ⟨28186610124599, 8, 0x100dee0000fcea02fc5c6bef579⟩ (by decide +kernel),
  checkedHints ⟨28186610128435, 9, 0x201a6294b4c33ce75616129a79ceba2c13af2fa273ac8b00003f3aa2679017e2ed579⟩ (by decide +kernel),
  checkedHints ⟨28188762069559, 12, 0x49ae19e8dd037c97a35bbddeced57639b0f830d33f87d0166b6036ad6e36c439700a083bb0580098eb918fb96ec280b5c86ec8b02b0e5fd8f79b05801cbb0b0ba2c6cb16fb52079b63b0e4d8266b8e5124804203c23d8585015b95e51ae35a9d⟩ (by decide +kernel),
  checkedHints ⟨28188762069563, 11, 0x839d0dbf52b700a3727ad895d761ff1cb805041dd56b20b00131d7231f72dd850151ad721bb7ce22c0ac397f63de6c160072ec2c2e8b1b2c5bed481e6d8ec3936099ae39449201080f08f616140546adce35a9d⟩ (by decide +kernel),
  checkedHints ⟨28190497119469, 8, 0x8436037b3ccb5fcec6b064ba979010fc942ed839a647cefc000fe4f0ff59e67a875⟩ (by decide +kernel),
  checkedHints ⟨28190909553181, 13, 0xbb373e45c0e35b98d9f930182a35fe33d03ef7bb81ef6773d3152e895baef577adb00d9f5b946b02e45cf30012a1a9cb76153a0151ad721bb35dbe71160561cbfb1ef3726d9a12a010ae31f32e3589882e359d0aec2c28d962df6a40f36c761c9b04cd71ca249008407847b0b0a02a356e4a759ae35a9d⟩ (by decide +kernel),
  checkedHints ⟨28210057184999, 6, 0x40a6814dd2b87dbd58095c2c863dc7000e2db4f867b094d06d⟩ (by decide +kernel),
  checkedHints ⟨28252909815611, 11, 0x4346d1b2aa35b9e86ec46ebace55cf48e4fa95c6bd6b74c0cf77bbb9ec0fb0630034761fcd4a801cba2792b3ee8b869a458d6183c8e3d8d9449201080f08fe4a25c680a03a42875⟩ (by decide +kernel),
  checkedHints ⟨28253194700599, 8, 0x800ac397f6381e663fb1f4561600e5f459449201080f08f017e2abadcbd5⟩ (by decide +kernel),
  checkedHints ⟨28255340086199, 9, 0x8079fbe3b0561cbfb1c01cbb0ab7fba2c076b63f9fa07998fec7f1d6170980b0131c87000369f0cff3f4a249008407847f8efc4056e579⟩ (by decide +kernel),
  checkedHints ⟨28278981465899, 10, 0x29383cb30b73255d778d7a5d29bca9e5c79544d721bbbeb0eb22bbb37251283b7a8cca4577e6ce729f420072e857e4a27caa4d80796f950796fc944a0eda472586072e4b814ce0f3b2f9c7e8e5124804203c23f9289f2b3dadceb5⟩ (by decide +kernel),
  checkedHints ⟨28324479311243, 8, 0x4fcc1d226e4a2727d6eeef9b758d7737c0b0752348a647f0718a0c8530d260fc9039725c0a67079d97ce3f472892402101e11fc94490dc9d8ed⟩ (by decide +kernel),
  checkedHints ⟨28326413338215, 8, 0x3c98a217347541ef76b0beee082da3b6bb0000fd1dbe7bb63afc779⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank49 : List ProvedWord := [
  checkedHints ⟨28332249849069, 8, 0x24365afd72dce07605db2d7f3b86d39805ec359758f9dd48348e3f0bc80870003f8413fd69767aa0d⟩ (by decide +kernel),
  checkedHints ⟨28337309781622, 8, 0x20d7dff8b9dad8aef8fd819bf2a6ef3a59f2900c5bfc60afcc733f40fe8716a5be954c7fca298d8cf1992e0015e63a6ef75b4d44012cf8ce00159a52fda799fa07f40b2de66c22402b511f34f4ddeea829f5⟩ (by decide +kernel),
  checkedHints ⟨28337310800499, 6, 0x3b9d44012cf8ce00159a52fda799fa112015a88f9a7f759ed⟩ (by decide +kernel),
  checkedHints ⟨28339294733239, 8, 0x6d7e9ddf0a92b6e5fc9d41e88bf6826b4757b5eb7f53c80870003f87477277e31d779⟩ (by decide +kernel),
  checkedHints ⟨28347781355239, 7, 0x203d516d8df7e365e499fd2a0bec1b787d818571fd7b1bda67e9f277a6bfb002216d1c5c00a9e0784eb0bd505d⟩ (by decide +kernel),
  checkedHints ⟨28352316739190, 8, 0x413af6a8bee66d46dda15a71e88bfa7cbe0420fcc70003d05fe7e3e36f9d9d⟩ (by decide +kernel),
  checkedHints ⟨28352563161271, 8, 0x80ed66500d6711586e77c5c01cce22b0818571cc68000788ac302a76f4ef8d⟩ (by decide +kernel),
  checkedHints ⟨28357079353147, 9, 0x40012ab8e31cd1422cca68b82ccea26066064c6d3e4fd49bebfb21d8ed16f429ad67c1745bc8a221ca200369f0cf2de9449201080f08fc1526cceb09b5⟩ (by decide +kernel),
  checkedHints ⟨28357079354939, 10, 0x9399856b642f5b707d9f510e87cf40d14fb5139543770db0012ab8e31cd1422cca68b82cceb0c064c6d3d26fafecfb643b1da2de8535acf82e8b7914443944006d3e19e5bd2892402101e11f82a4d99d449b5b1d⟩ (by decide +kernel),
  checkedHints ⟨28359725315187, 6, 0x1ccc6fbe0112015a88f9a7e6f7799ed⟩ (by decide +kernel),
  checkedHints ⟨28364328436663, 10, 0xc48f315dbf196edeb69ddb8d8013181677cee5ff1de1e168688b02ed96dcf5845bd3ef2021fc74000da7c33c000ff1de1e1686fc63a80d⟩ (by decide +kernel),
  checkedHints ⟨28364462132679, 8, 0xb270fefd4a0b2b6e5f0bfa09fea22d5300bde5fb2eb1f3ba90691c7e175ec8b7a7de4043f8e8001b4f8678001fe3bc209febf1⟩ (by decide +kernel),
  checkedHints ⟨28365068044039, 9, 0x4089d73deede9b816017cdcf526e3af130cf80003ee7bf1be40541acd779⟩ (by decide +kernel),
  checkedHints ⟨28365335069623, 7, 0x1015b72fbc80870003f87e20367ac75⟩ (by decide +kernel),
  checkedHints ⟨28368539594989, 7, 0x43dae142ea15a6ee77858e4c095190f4cb1c0f32c7e4f0992ea5e4043f250bb60e6991f3bf0003f93c342c75a5d⟩ (by decide +kernel),
  checkedHints ⟨28369362521799, 10, 0x20bd526da6ee76018d7c605d4800add46c000fbe7e2cd4da9f2bd405⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank50 : List ProvedWord := [
  checkedHints ⟨28369363011271, 10, 0x217563772367cc0c6be202f76e77702c6aeaef24d72fdf2c2c002b751b0003ef98ebf15ebddacd779⟩ (by decide +kernel),
  checkedHints ⟨28369363013063, 8, 0x2c9889d5de19a8eb7cb0b00003e3adf3f166a6d779⟩ (by decide +kernel),
  checkedHints ⟨28369363043047, 8, 0x22b2dff7c007392415b8001f7cfc40536abd779⟩ (by decide +kernel),
  checkedHints ⟨28369363044070, 11, 0x100bab79d1d5eac2c45e3700f50015ba0ba3aa3601083f31c000f417476f98ebbcaf5f89b5⟩ (by decide +kernel),
  checkedHints ⟨28369481935079, 8, 0x934d37c4e8e2a56f8b1c1ce49056f0281cce0007c0b7cfc53b4daaf5⟩ (by decide +kernel),
  checkedHints ⟨28369492544967, 10, 0x6fa38f1f00119d46fc577de9b8179200fcbfc412d7fb51b89bc974fdd409116c2f244c8e3e0bc900d2e8e71c274000da7f66f09d9449201080f08fc1413f1be59a9b5⟩ (by decide +kernel),
  checkedHints ⟨28372616220103, 7, 0x40119fc77a6e058ad752b50d238e0d238fe3bc245bd3ef2021fc74000da7c33c000ff1de104b35⟩ (by decide +kernel),
  checkedHints ⟨28372748340679, 5, 0x40467e9b8163e77520d238fc2f2021c000fe104b35⟩ (by decide +kernel),
  checkedHints ⟨28373651687143, 9, 0x18ae0f5d0db5f38dbddddd584b4a5d51c00add85b5da8ddc80299ea5b1d8430ae38001ec2c2df3ddabd405⟩ (by decide +kernel),
  checkedHints ⟨28373651687271, 9, 0x205d5eedd169371d60195296f757bb6d76a371361f50b6da6c6deeeee4014cf52d8ec218571c000f61616ea88dbe405⟩ (by decide +kernel),
  checkedHints ⟨28373657978599, 7, 0x80a3667c0003ef9f880a83779⟩ (by decide +kernel),
  checkedHints ⟨28373658800941, 7, 0x132a09ccabea740007bf393b1d77981d⟩ (by decide +kernel),
  checkedHints ⟨28390348769083, 10, 0x1eacadfd185efe550dd88d9b5827227dc6a9521b7344bd68b8f91fb080890154ac952160c60068ec3f9a950039744f2567dd16042f557d9ada35b48b1ac30791c7b1b2892402101e11fc944b8d0175ad75⟩ (by decide +kernel),
  checkedHints ⟨28392058981837, 9, 0x815ccb576b96e56fe5511b81d8027992be2fa6da57cffe7586a8b8165e55b7f9b787b96b1acabf04f55b6ed6d23c7a35664ba979010fc942ed839a647cefc000fe4f090d61bf3b429b5⟩ (by decide +kernel),
  checkedHints ⟨28392125046155, 11, 0x8f21afbe46afd73ad5daca7e01f34350eeb75d6a0495adfd90b86c2f7d9a86c89e4eb56eb5ce5511b8ee17be29576c0089c5d71aa564ad6fec859f952df63fd49f78bbbe6dd6013d217b35b76bea80014bd13e3d86b1ab0ea46914c8fe0e314190a61a4c1f92072e4b814ce0f3b2f9c7e8e5124804203c23f928921ae363b75a9b5⟩ (by decide +kernel),
  checkedHints ⟨28416725530807, 8, 0x1287c1fce8ddcee87ab3e0733d0f7f4f97c000ffe605f8a76f4ef8d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank51 : List ProvedWord := [
  checkedHints ⟨28417061825998, 5, 0xea600841f98e0007a0b35479⟩ (by decide +kernel),
  checkedHints ⟨28417061858422, 7, 0xa30b77c415bbb51b1e775567213d5ccfa7fb51601083f31c000f417facf3f18ed⟩ (by decide +kernel),
  checkedHints ⟨28417061858534, 7, 0xa30b77c415bbb51b1e775567213d5ccfa7fb51601083f31c000f417facf3f18ed⟩ (by decide +kernel),
  checkedHints ⟨28417192707387, 8, 0x4befeefb0c1f6b5bd6b0e4a8ddf36eb5ab95995133aa99ffcde4cca854815fc67359ec6b0b48b1ac30791c7b1b2892402101e11fc944c758edb1d⟩ (by decide +kernel),
  checkedHints ⟨28424154189037, 8, 0x21c6de472e04e5581dd9fdb3e6e6e1e4de4043d9fb3aab33a7e25e5fc67000369f0cf0003c2fdf8413bc9b5⟩ (by decide +kernel),
  checkedHints ⟨28424155827655, 8, 0x486a57d517d3702cc970f2fdf8f62b5d4ad4348e38348e3f8ef090dace54c0054fe1cede5fb22de9f79010fe3a0006d3e19e0007f8ef090d04b35⟩ (by decide +kernel),
  checkedHints ⟨28424155890919, 6, 0x3e988b7a7de4043f8e8001b4f8678001fe3bc209⟩ (by decide +kernel),
  checkedHints ⟨28424189267515, 10, 0x100d1bdcebff713ed07606c644e8d0113a35aa83529ec1cc25f4a4018e68bc2068bc382b0feac4d82e8b49b769e4043e0a51001b4f8678001f82f0e8d44d0d45db1d⟩ (by decide +kernel),
  checkedHints ⟨28424206092091, 9, 0x94f849dc2a5757b216115c8920b32687f928941da1ba2d26e73a4996c72c62ee7e03796fa264b57bcf5648e4f0a27b989f639835f006ad5787b29ec1ab858664ba979010fc942ed839a647cefc000fe4f0a2686a0ecf6eb5⟩ (by decide +kernel),
  checkedHints ⟨28424206095931, 9, 0x2938f2e9cc83bc3abd816a2e85fe7115c8920b32687f928941dd1693739d24cb639631773f01bcb7d1325abde7ab247278513dc83570b0cc9752f2021f9285db0734c8f9df8001fc9e144a0ecf6eaf679⟩ (by decide +kernel),
  checkedHints ⟨28424271236557, 9, 0x102b956d81b2a88dc0ec04cc3545f4dc0b0027aabeab6df7db495300153f87c7a35664ba979010fc942ed839a647cefc000fe4f090d61b429b5⟩ (by decide +kernel),
  checkedHints ⟨28424287948231, 7, 0x4da325c3e3d8f9dd48348e3f090dace54c0054fe1ced79010e0007f090d04b35⟩ (by decide +kernel),
  checkedHints ⟨28424649788983, 13, 0x136eb6f8335afe2509d80f50c74be1bec0d36a428b6eb6c3e0005926c0d36a428b6f2f5baf7777560c203749552bad7abbb1deb6c0c225faf99bae8d36a0bef0fb06dc0d80c39700baddd1856f9ed004ed7202b75caa1bbaeb00fccc3c7f6cfe94af37e6615842740551b6eb2cff67459fda8818384ec2e583d9fd6a4e300515f6384ec02a42cfb1ecfeb099d6758ce7434966a232fd0997c63dc704cd71c2747a567f1a265e9800a9e29781e5124804203c23c2758585016f936af548505d⟩ (by decide +kernel),
  checkedHints ⟨28424658046523, 10, 0x1272dd7d4aeb5d8ef5b795df3e4e715cb75caa1bbaeb03f368ac382a8db758025571c639a2845994d170561fd589b05d169361c4f37d3a0c6a64b3f11eb4f2892402101e11f82e8d44df26d485⟩ (by decide +kernel),
  checkedHints ⟨28424659027771, 7, 0x83984be948031cd17840d17870544c82c45dace14d6b3e0ba2e137d404c721de4043e0a51001b4f8678001f82f0a4d61⟩ (by decide +kernel),
  checkedHints ⟨28424691058030, 11, 0x4015e57cfedaed46f4fddf300b3f413affd8024d7f610d2dfe824277caff6e8b8eb002fffd98de3bc3fda09d7fef79e34f564b84d7f7b98277937a9e404384ed9fb4cfd3e4ef4d7f60006d3e19e0007f8e84ef0827fb7cacf6b75⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank52 : List ProvedWord := [
  checkedHints ⟨28424708376379, 8, 0xdb406d54ad8ec858d208b329a2d8d44c0b3177e68535acfc9d160f238f6365124804203c23f9293586baeb5⟩ (by decide +kernel),
  checkedHints ⟨28424723058235, 11, 0x293b5a937c67bbdd81f773d9e3ca575b642f5aebb195c5739543766d6115d99b59d6ff745a4d80031ee3d9fb06429869307f1d000369f0cfb3f65124804203c23fc7513a36baad5b1da9d⟩ (by decide +kernel),
  checkedHints ⟨28424725088059, 8, 0x4004aae38c734508b329a2e0ac31da2de8535acf82e8b7914443944006d3e19e5bd2892402101e11f82a4d44d75⟩ (by decide +kernel),
  checkedHints ⟨28424725089851, 9, 0x26d8112a5437eec77adbcae9ce2b9caa1bb36b004aae38c734508b329a2e0ac3fab1360ba2d26de45110e51001b4f86796f4a249008407847e0ba35135d485⟩ (by decide +kernel),
  checkedHints ⟨28424725153336, 7, 0x26d9cb81872a9b5845994d15130a6b59f459449201080f08f49ac35d485⟩ (by decide +kernel),
  checkedHints ⟨28802165801639, 7, 0x16dfeaeb1ae27f1b6ff7a622e44cb1b99c86c2619dbfd63a6ae7abbdaae4000fcab90d9e71af35⟩ (by decide +kernel),
  checkedHints ⟨28804620448110, 12, 0xb1462fcf761ad979deb25bd5802f30a75a8d5deabcf7233673b69157f8b62b2ec757118e81ffdbbd5b8b988b931d04bb762bbdad9159cbe18915ecf777ae47b31db1317f7a4aa9521334fa954cd2562ab2efaa8ea7234f8c514c42e00a91c7d8ed1f24034ba39c7c4b09752900153d8587b1ab86b2e4d48a6718da78fd402bf52167d8ec218253e31c532892402101e11ec3892ea09d6bcbabcd55⟩ (by decide +kernel),
  checkedHints ⟨28808898630503, 13, 0x100894aaf30d40149758aaebb65d895eb595d17511b95d875b73298cff562e5dbb15dc0ded6c62b377ca3d9c0d497f12c265c30c968f1b4b45304c07d3c8ac595ba00615ccb71f3967fda32de45c4b0f7353eea6e8b0b9d22e26f31ebef8f46ad57b86b0a48d166b53f1b096347d298e9628cf8171c63947c48a66c74bf95c57c04a2ccd4001c5722bec758e0084c97d8bdd52d0066a90390cbf06726714f47fa41e988afb1c59e450ea38b0214e5c99c12f3256ff4804adf0aeb1cf8d54ce813e898ff530055534e0755597c47ad3e45c4b0975aaabcd7585d⟩ (by decide +kernel),
  checkedHints ⟨28808898638183, 12, 0x6b371f7c8aaebbd6b12b65d80a4e775375187c98b1f61f6ef4813062645612e6aabb762bbdadb1618492dbcc007465bfb3a5f91712c3dcd4fba9b39dd16173a45c4de63d7df1e8d5aaf70d61491a2cd6a7e3612c68fa531d2c519f02e38c728f8914cd8e97f2b8af8094599a80038ae457d8eb1c010992fb17baa5a00cd52072197e0ce4ce29e8ff483d3115f638b3c8a1d47160429cb933825e64adfe90095be15d639f1aa99d027d131fea600aaa69c0eaab2f88f5a7c8b89612eb5557985d⟩ (by decide +kernel),
  checkedHints ⟨28808898638187, 12, 0x11d30950bcc007465be245225579ee466ea7dd4d9ceca8c3e4c58fb0fb76174e90260c4c8ac30ba5cbb762bbdad91516173a45c4de63d7df1e8d5aaf70d61491a2cd6a7e3612c68fa531d2c519f02e38c728f8914cd8e97f2b8af8094599a80038ae457d8eb1c010992fb17baa5a00cd52072197e0ce4ce29e8ff483d3115f638b3c8a1d47160429cb933825e64adfe90095be15d639f1aa99d027d131fea600aaa69c0eaab2f88f5a7c8b89612eb0babcd55⟩ (by decide +kernel),
  checkedHints ⟨28808898638189, 13, 0x19189142be335e981308fbf9c00397d6791584baed6d5512a4bbd1623b1d30950bcc007465be245225579ee466ea7dd4d9ceca8c3e4c58fb0fb76174e90260c4c8ac30ba5cbb762bbdad91516173a45c4de63d7df1e8d5aaf70d61491a2cd6a7e3612c68fa531d2c519f02e38c728f8914cd8e97f2b8af8094599a80038ae457d8eb1c010992fb17baa5a00cd52072197e0ce4ce29e8ff483d3115f638b3c8a1d47160429cb933825e64adfe90095be15d639f1aa99d027d131fea600aaa69c0eaab2f88f5a7c8b89612eb0babcd554ed⟩ (by decide +kernel),
  checkedHints ⟨28808898638190, 13, 0x1017912b3befd7f83bf25a05e6003a32df1229c1d12abcf7233753eea6ce76548abe299df604c58fb0b6f6177dba74804c189915b7ac30ba5cbb762bbdad8326c4a95014ab0c5565d895eb5d16173a45c4cefb7952f467c064c6d3d8645f5f7c7a356abdc35852468b35a9f8d84b1a3e94c74b1467c0b8e31ca3e2697b14c11aa8f50e9f91677de0edb7b363a5fcae2be0251666a000e2b915f63ac7004264bec5eea9680335481c865f8339338a7a3fd20f4c457d8e2cf22f6fa0256f3bedb7b0ea38b0214e5c99c12f3256ff4804adf0aeb1f074000da7f66f9df783b3e35533a04fa263fd4c01554d381d5565f11eb4f6dec8b89612eb0babcd55⟩ (by decide +kernel),
  checkedHints ⟨28819446711595, 8, 0x43ab1722be18744fb8d2e74ad96052b2569b63f7857a53600007a25c6b0e90abcd75⟩ (by decide +kernel),
  checkedHints ⟨28819711018811, 12, 0x905ca5437b8f77e0688d92aebb2174db17a61d11b0ebaeb41b05cbb2b7558f6f093f61d01d620e9225574b9d2aeddc0d8c7f9fba3ddc8f65368bd9f1a7b3e0bd02e3015d841120bdf1e8d58318630c714d867c6aa67409f44c7fa9802aa9a703aaacbe23d69e89dde80eb0eaf2dceb5⟩ (by decide +kernel),
  checkedHints ⟨28819715147575, 7, 0x4002a5b1c000ff894d81a23485⟩ (by decide +kernel),
  checkedHints ⟨28823616619447, 8, 0xe4f84b93df2e606f86d89880363b0e4f79500007f0ac38909b8d579⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank53 : List ProvedWord := [
  checkedHints ⟨28823650042807, 8, 0x111ba47134c343727bc4c37c0d49760d0df6bfe1bc9fd1b53a87c0c2b8e0007b084d1eb4379ae35⟩ (by decide +kernel),
  checkedHints ⟨28823868277687, 9, 0x2632d697ab8a46c70e0783d73ff189b985f7537237d5c189ae446c0363b0e4f6591a7c0003f3ab0e25b909abce35⟩ (by decide +kernel),
  checkedHints ⟨28823931016039, 13, 0x109ffeae84aaaf446e5761d6dcf4b81793d322faf325abde18db502131632de45c4b0af3dc895a9f72375360bcbaec4af5ae1760b143aaeaac25c8d2a3e29918eabedd6a957e59be6dd0f3baae24b9d2aeddc0dd1666ada9143c7a0bdf5f46ad57b0a48d166b53f1b096347d298e9628cf8171c63947c48a66c74bf95c57c04a2ccd4001c5722bec758e0084c97d8bdd52d0066a90390cbf06726714f47fa41e988afb1c59e450ea38b0214e5c99c12f3256ff4804adf0aeb1cf8d54ce813e898ff530055534e0755597c47ad3e45c4b09755e5a76aad75⟩ (by decide +kernel),
  checkedHints ⟨28823931023719, 12, 0x49198b0c2bc82f325a2543084ae96b0c000e8cb7f674bf22e257969d14f7353eea6ce760bcbaec4af5ae1766de3ab31f3abdbbb1562862674ab23948bd5584b9012717c4cd22f5514a2645f2658cb4fc8ac3d57dba16918bf898ee8a6174875536e8750073efd5645c4b0973a55dbba2ccd5b522878f417bebe8d5aaf61491a2cd6a7e3612c68fa531d2c519f02e38c728f8914cd8e97f2b8af8094599a80038ae457d8eb1c010992fb17baa5a00cd52072197e0ce4ce29e8ff483d3115f638b3c8a1d47160429cb933825e64adfe90095be15d639f1aa99d027d131fea600aaa69c0eaab2f88f5a7c8b89612eabcb4ed55⟩ (by decide +kernel),
  checkedHints ⟨28823931023723, 12, 0x49198b0c2bc82f325a2543084ae96b0c000e8cb7f674bf22e257969d14f7353eea6ce760bcbaec4af5ae1766de3ab31f3abdbbb1562862674ab23948bd5584b9012717c4cd22f5514a2645f2658cb4fc8ac3d57dba16918bf898ee8a6174875536e8750073efd5645c4b0973a55dbba2ccd5b522878f417bebe8d5aaf61491a2cd6a7e3612c68fa531d2c519f02e38c728f8914cd8e97f2b8af8094599a80038ae457d8eb1c010992fb17baa5a00cd52072197e0ce4ce29e8ff483d3115f638b3c8a1d47160429cb933825e64adfe90095be15d639f1aa99d027d131fea600aaa69c0eaab2f88f5a7c8b89612eabcb4ed55⟩ (by decide +kernel),
  checkedHints ⟨28823931023725, 14, 0x25d45d7c7dbefdd6fb9bfd8009917ed4d9ceef3667db38d35e6e650e90e61cc6dde45d2be981308fbf9c00397d679157961aaa5d44aff24bbd1623b0c2e4fff5a77c7dd6fb9bfd9233161857905e64b44a861095d2d618001d196fece97e45c4af2d3a29ee7f9a9f753673b28adf7d7975d895eb5c2ecdbc75663e757b7762ac50c4ce956472917aab0972024e2f899a45eaa2944c8be4cb1969f91587aafb742d2317f131dd14c2e90eaa6dd0ea00e7dfaac8b89612e74af8fb76eca690fe816c05bf07ee258645e9189adf6048bebef8f417a356abd8189466458010f74c2678057c21f1287f79932f9899164d39bf2d195133d10b381340a5f8943fb07ed6fb9bfd852468b35a9f8d84b1a3e94c74b1467c0b8e31ca3e2453363a5fcae2be0251666a000e2b915f63ac7004264bec5eea9680335481c865f8339338a7a3fd20f4c457d8e2cf228751c5810a72e4ce097992b7fa40256f85758e7c6aa67409f44c7fa9802aa9a703aaacbe23d69f22e2587f92eabcb4ed554ed⟩ (by decide +kernel),
  checkedHints ⟨28823931023726, 12, 0x124662c30af22556a92d58973ed3e0fe96b0cd6c5c8007465bfb3a5f917122557914f7353eea6ce766de029752522affb7762ac503133a5591ca45eaac30ba5c8024e2f899a45eaa2944c8be4cb1969f91587aafb761740b48c5fc4c774530ba43aa9b743a8039f7eab22e2586174b9d2aedd83594ab6ff7c652a0c315712257ad6d3ba2ccd5b522878f417bebe8d5aaf61491a2cd6a7e3612c68fa531d2c519f02e38c728f8914cd8e97f2b8af8094599a80038ae457d8eb1c010992fb17baa5a00cd52072197e0ce4ce29e8ff483d3115f638b3c8a1d47160429cb933825e64adfe90095be15d639f1aa99d027d131fea600aaa69c0eaab2f88f5a7c8b89612eb0babcd55⟩ (by decide +kernel),
  checkedHints ⟨28823997866295, 11, 0x117bc59d89986aae3599b89b7eb1e602f3498b173f25b1de3aa8d998579ee6a6ce766dea2cb14330b3c7e25d56925c967a97d1318cb4fb0f55f6e8c5a3ba29d0b9bf41b77faab0973a54016874b925c58c0165e92e74892850b37c690b38b3ae3e0e31c5362dd2a4a1d594b16c881d56975ce16a3353395019f0a262b873f4738e00442640465ca222219e29781f49615e6aae358ed⟩ (by decide +kernel),
  checkedHints ⟨28823998128435, 12, 0x1023bd45c625869b46ad5599b89b7eb1e6c4555bbd52a256ebbd6b85d8496f56623d9d2f8a712bcf7353eea6ce7608993375514e9562162a2631969f61eaba57dba6263975561aa862eaa6dd18c750073efd558713a54b976ec005ee248805ef8f46ad57b2e4d48a60084c97d8bdd52d0066a90390cbf06726714f47fa41e988afb1c59d8410b1873a92e05c718e299f1aa99d027d131fea600aaa69c0eaab2f88f5a7b0e2777abcd55a6d8ed⟩ (by decide +kernel),
  checkedHints ⟨28823998259511, 13, 0x20bdea2e186aae3529eccdc4dbf58f306112b75deb5d36e1761977b798b9cfe968084196f49c4b0f733d6a6ce765dc89b3fefa3685dc8da0d4a7bbedcf5e751d14401a40b3fd3a535100dbc0b38c700a539db1c63966b525c68ee80274e97d8be9506305cc77462ac5f1cea4be95291cfcc0e7ce4c00a64ea1f4a7ce78e7b8e31f1202cf55edecaba9164a132f8071f63b4738d4d0000b97a6722bdd27527405b531339111f4f8457167d8f4918b74b22034145d1c39ce3807cfc05bf550eaa5c9449201080f08fd2bd2712c3436aae358ed⟩ (by decide +kernel),
  checkedHints ⟨28823998310771, 9, 0x10312b3d99b89bb5d8f39947755f4a36efe952e5dbb3eb1dac4acf65d65c9a92a592e9f68e1f56c7a4b0e4d821630e7525c0b8e31c53024c49a8ba39c72892402101e11f4961c4eef5798ed⟩ (by decide +kernel),
  checkedHints ⟨28823998325031, 10, 0x1a9c185ddcd24e7745c777ea0b77cc4b0d5589b7eb1e6b9bab0c644cc2bcf7353673b0b3d4bfa569362162a2631969f61eaba57dba0755a4831a3ba29fa6e2ec4b0e952e4b93520858c39d49702e38c7c48a6226a90b3522ea38ed1ce31b4f1fa8057ea42cfb1e920498935174738e5124804203c23e9389615e6aac76e35⟩ (by decide +kernel),
  checkedHints ⟨28823998325107, 11, 0x42aa2ddfc6ab3d99b89bb5dbf58f3ece5cdd5863226615e7b9a9f753673b1dac4acf6eddaaf65d6167a97f4ad26c42c544c632d3ec3d574afb740eab49063477453f4dc5d8961d2a5c9726a410b1873a92e05c718f8914c44d52166a45d471da39c6369e3f500afd4859f63d24093126a2e8e71ca249008407847d2712c2bceef6aae358ed⟩ (by decide +kernel),
  checkedHints ⟨28823998326839, 10, 0x31de025fb92c5524fab0ccdbf58f3390132eabedd61d2b8a2931d857e8b4bfc5cc389d2a5c9f5949da7c12d268d234c2cddc9b3a9a653e9480c6c1cd28a60735d1d19313276e5f38e0940a4b8211b3d54f5237b3f857e67a4b0e24b935254b25d3ed1c3ead8f4961c9b042c61cea4b8171c638a60498935174738e5124804203c23e92c3899e5798ed⟩ (by decide +kernel),
  checkedHints ⟨28823998326887, 10, 0x411ad8ab179bd8a8b7fa9b2e079a4972029a4d134cbaafb74a51b7726ca2d2ff1730daee24b9d2a7d61494b400fcbe267914bf5daec79949da7c12d268d234c2cddc9b3a9a653e9480c6c1cd28a60735d1d19313276e5f38e0940a4b8211b3d54f5237b3f857e67a4b0e24b935254b25d3ed1c3ead8f4961c9b042c61cea4b8171c638a60498935174738e5124804203c23e92c3899e63b579⟩ (by decide +kernel),
  checkedHints ⟨28823998326898, 11, 0x10097ef1727647c527d567b3376bb7eb1e6720265d57dbac3a57145263b0afd1697f8b98713a54b976ecfacecd8959ed57bddeca4ed3e096934691a6166ee4d9d4d329f4a406360e69453039ae8e8c98993b72f9c704a0525c108d9eaa7a91bd9fc2bf33d2587125c9a92a592e9f68e1f56c7a4b0e4d821630e7525c0b8e31c53024c49a8ba39c72892402101e11f4961c4cf25d5798ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank54 : List ProvedWord := [
  checkedHints ⟨28840799571515, 7, 0x10caa5721d7954160d1bd574a915d99b59d26f45e1092307e179010e0007f0a2746c0d0ed⟩ (by decide +kernel),
  checkedHints ⟨28840829911991, 7, 0x21722698686e26077353618571c000f6109b4379ae35⟩ (by decide +kernel),
  checkedHints ⟨28841048081335, 9, 0x481c0626b911b6e6774cddcfb52cd01b1ea6b0877353618571c000f6109b8981a1d67ae35⟩ (by decide +kernel),
  checkedHints ⟨28841077441463, 12, 0x45cea5035c6b63ee27d94f72dba1b8e09be00f3b37fc7acda2379ad4fb1ab21b62c149e6ad5066263526a6f35ae446db9859f96fd46e773ed480199a3d4dbaaeaa9b4961c4e9402f78cb7d2df68a4b0f73536009d3a5f62e31562f8e7525cce85cec28e7b8e31c093126a2e8e71ca249008407847d258426f350ebfd75acf5⟩ (by decide +kernel),
  checkedHints ⟨28841081111479, 10, 0x8130cbe00d627dd0d84f39f058c60f79a476a6b520a9aa5b1c22c6c791d09ac21dcd4d8615c70c2b8f23a105c01e0007c8eb084de6b3d43ae35⟩ (by decide +kernel),
  checkedHints ⟨28841081119669, 10, 0x45a98b528cff7b989f753613752aa8d7dbede74060e2c63077e6f348eb5219854d52d8e116363c8ebf2c33d47e91b6fb62667c8c7fa3939d92e8f23b498615c70c2b8f23a105c01e0007c8eb0bf33d79a9cee35⟩ (by decide +kernel),
  checkedHints ⟨28948564165947, 9, 0x9d9a6df29a836dcc00000369f0cfd2b9058000fd2bf8ea269b4a6d75⟩ (by decide +kernel),
  checkedHints ⟨29027744769387, 8, 0x6cb62a4ab2ee9b6020d76a3367cc38bb08000f61c488d76b55485⟩ (by decide +kernel),
  checkedHints ⟨29027752625979, 8, 0x6cb059600003d12ed4855e446ef5⟩ (by decide +kernel),
  checkedHints ⟨29075721384775, 12, 0x860e0668c6e0d1a4a40031f06de6e65ba8046711f6459f9a0fa150b7f5900240e5f63d47042c897e90abaaa74c857d6731b83453bd44adcfb25d8139b12ebb8bd25f653723df2ec19bdcda298059a3e5f347bcda6bea3696734aeb06f966b5208d2c7c1b00008afb1c59e4514df698d8a67ab47a05e6d9f0e7c1a0171f06e8f79b4530093092e8e057c1a1e7134c980af83747a22668f97c2f3315c39f0680cd00153c0fc1ba3de6d46d04e15f94c8d1839a539a1638a645800e97d8b8b1802cbd25c0c2239ee38c73e35533a04fa263fd4c01554d381d5565f11eb4f14e0dbedc4c2eef54ed⟩ (by decide +kernel),
  checkedHints ⟨29075723473735, 9, 0x40ae44acaec3761d6dcc66f14a2147cb35a904e15f94c8d1839a5042c61cea4b8171c63e0dc48a644ba44d1c7f63ac79160084c97d8bdd52d0066a90390cbf06726714f47fa41e988afb1c59f069cd0b1e459f1aa99d027d131fea600aaa69c0eaab2f88f5a7e0dc4b0c2ed75⟩ (by decide +kernel),
  checkedHints ⟨29076976583335, 8, 0x10db43e43713e6b066886bf5810dc1b000a9f9da000790d84935aebf1⟩ (by decide +kernel),
  checkedHints ⟨29079090434619, 9, 0x1b91a32958ab5bfbd6bd18044cafa1d645835d17eb935d9480018f83c3514c0359e1a80007c35d15121d613abd⟩ (by decide +kernel),
  checkedHints ⟨29079091368301, 8, 0x72a024ac5565d82cfba2c01a471f06a357680003f06a357e44775ad75⟩ (by decide +kernel),
  checkedHints ⟨29083522886935, 11, 0x20e984ad7363ecd766d62375d78a6cd1544ac85c2ec34cd9c06d2c7c9afd65aa8bc1b3531a995afcbe25bb5377337c94e7c312236f36b76efb6152d8e6379366e6f4fe74f272f80d97f4b800b4e0054f78be69f8996afd59ae350ed⟩ (by decide +kernel),
  checkedHints ⟨29083523935255, 10, 0x102b9cab63ecdacd775d60b78d29bbfc32d706d45c266a63532b5f97c4b76a6ee66c0c488dbcdaddbbed854b6398de4dbc767d5243e754c708900ad447cd3f87132d5fab350ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank55 : List ProvedWord := [
  checkedHints ⟨29086003127659, 7, 0x588188b975dd2a00006d3e19e0007f8ea269b579⟩ (by decide +kernel),
  checkedHints ⟨29086003129435, 8, 0x2c44dc5c9f5937f17c0000da7c33c000ff1d44f8d9e579⟩ (by decide +kernel),
  checkedHints ⟨29087035043053, 7, 0x56b68f89989cec9747516931a58f8615c75140b32c70003d45617e71a9f5⟩ (by decide +kernel),
  checkedHints ⟨29094169052087, 5, 0x2085f96bbd8d94f965bf0bc80870003f8626f35⟩ (by decide +kernel),
  checkedHints ⟨29094199559095, 7, 0x26d30fd36c8d84db10a5437ee9b6054b6381b1c275861a082e00f0003c27587138d4f9⟩ (by decide +kernel),
  checkedHints ⟨29094205850551, 7, 0x5a751006c769b82e2685c0001f82b4df8e35⟩ (by decide +kernel),
  checkedHints ⟨29094223545271, 4, 0x40000f11bf1⟩ (by decide +kernel),
  checkedHints ⟨29094232982455, 8, 0x57338fc04d92a073592aa5437ee9b65afe8afa368afd80c323686e276bfad7fecfa368afdb9fccd0615c709d0000f09d6109b4379ae35⟩ (by decide +kernel),
  checkedHints ⟨29094316762411, 9, 0x10e7c8d506c46d87acb29539f657c52b25485b10717610001ec38929a8d6aad36d75⟩ (by decide +kernel),
  checkedHints ⟨29094331418371, 8, 0xd6506fcb555f05b707bddd99fd8e3fb9bf55a4ad36e88b935206c7148515c70003c5389aaa42876f8d⟩ (by decide +kernel),
  checkedHints ⟨29094331426051, 9, 0x22dc15c88da0d99512569b67170515c70003c5389aaa42c76876f8d⟩ (by decide +kernel),
  checkedHints ⟨29096262980455, 10, 0x2031610772c21d75aa3591bd6c1798c2c1b8914f0b01b1f0680007e0dc4b0a3565daea7c935⟩ (by decide +kernel),
  checkedHints ⟨29096263509355, 10, 0x201330fa35aebabddad8aec0f2e3b90ea42a3519b39db1006118d14c2a5b1c000f31ac30946b5d4853e579⟩ (by decide +kernel),
  checkedHints ⟨29096397137259, 9, 0x1b2a8bf8a623148362ac9565da8d6d1123068a4c6edac20003d8706e251ad75214f9⟩ (by decide +kernel),
  checkedHints ⟨29096404993847, 10, 0x9cf836f30e9aed06c46fab01154faa2ac9500a96c7c1b494e7c000fc1bf126a42ef55e6bab0d⟩ (by decide +kernel),
  checkedHints ⟨29096404993851, 9, 0x36580092b156da1aa929cf8001f835128d4855e77ad75⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank56 : List ProvedWord := [
  checkedHints ⟨29096405320027, 8, 0x5da1ed8c41a6036b0ae0007e0d44a35d6b5d4f9⟩ (by decide +kernel),
  checkedHints ⟨29097335367374, 10, 0x85cf04272afaed06e1b6791cbe025565f7a7464daacc63e694058e29e1b9d516858a6b8452d364bb0106130ca8b10ef4fc329054b638a428ae38001e2931a82dcec24dae6f4f9⟩ (by decide +kernel),
  checkedHints ⟨29097337464014, 9, 0x201957d768370db2a48cb5402c761e151732308c6a0a298444d3d3f0c2a5b1c000f31a82b0c24dae6f4f9⟩ (by decide +kernel),
  checkedHints ⟨29175795418007, 8, 0x10f9f807b5eaa0f66ae26097b9feaaf5600e9ab9eaef6ab90003f2af4377985de1bf1⟩ (by decide +kernel),
  checkedHints ⟨29185296920795, 11, 0x8006540733ac7feddde836d8ea35ceee858000448056a23e69eb3be3486f4ebef66ab35⟩ (by decide +kernel),
  checkedHints ⟨29185296921235, 10, 0x13ce1ac0515a9f58e6540733ac7e6bbbd46b9ddd0b56c11d1166a42967402cf457d8e8d486f776144112015a88f9a780d21be379ab35b1d⟩ (by decide +kernel),
  checkedHints ⟨29186236445339, 11, 0x1e489715a11adf7cbf3bf9ac1f12baeb5bff835b0ff7dbe0515a9f58e6540733ac7e6a93a4351ad0b023a22cd4852ce8059e8afb1c86a0f677eca4d44112015a88f9a780d21a93bcd59aaf5b1d⟩ (by decide +kernel),
  checkedHints ⟨29193243722011, 8, 0x106a3cb58beaba60f2aef72891ed893077cf69135ce0f00007e7544b72abbbccd5⟩ (by decide +kernel),
  checkedHints ⟨29220999905975, 8, 0xe972f7bb9a9f61375377298dcd9aa3daa8e22c22402b511f34fe6a4d4a7486d55⟩ (by decide +kernel),
  checkedHints ⟨29224180581771, 7, 0x19cfb9f8ddd5581b3ee0f57ae0b8eae7380003d1342e4ef8d1ed⟩ (by decide +kernel),
  checkedHints ⟨29226226027982, 8, 0xdefef5fdce25fbdfbb919b8dd81ef54587d3e5f0003e5aa0a7bd848f69f5⟩ (by decide +kernel),
  checkedHints ⟨29226359196877, 8, 0x2714e3391ef43d31b1fdc5f35131f31b1ef93fcabebb86d9ed85931b39fea7fbf29b63dd0ec0f4cb1c1a471d4502ccb1c000f515f929a435069f5⟩ (by decide +kernel),
  checkedHints ⟨29226359197123, 8, 0x1dae5cc00a61b626df319561b76d016658e0007a8a8941a4d4faef5⟩ (by decide +kernel),
  checkedHints ⟨29227349835957, 9, 0x9c311638b80d8ed3785e1bbbf7130386f0a9ddb4daf71058b9d2bc300007f0ae378680bf18ed⟩ (by decide +kernel),
  checkedHints ⟨29231595389671, 6, 0x4faa136bbbe6716163ae6006899c1ade60003cbb784935⟩ (by decide +kernel),
  checkedHints ⟨29231662498471, 6, 0x2019a8691fdc2794d9bf05c5da04d02978001e3d686cf3f1⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank57 : List ProvedWord := [
  checkedHints ⟨29235933479863, 8, 0xf744d93df386c4cd6c0363b0e4f79500007f0ac38971af5779⟩ (by decide +kernel),
  checkedHints ⟨29235935609783, 10, 0x809dd07c452e74ac0df0d85d54dae3727b11789bd544a544ae9b6025d0bdceb38fb3e03e6da79b5c2c2f57b400b8da7e759449201080f08fe15c680b0bbf171d⟩ (by decide +kernel),
  checkedHints ⟨29235939804061, 7, 0x2b9a6df000003dc680b0bbbcf0d⟩ (by decide +kernel),
  checkedHints ⟨29236185138103, 8, 0x24cc3e4cb9f9fd2970ac9fc381b73ffab83135c88d806c761c9ecb234f80007e7561c4b72f5779⟩ (by decide +kernel),
  checkedHints ⟨29253116431931, 7, 0x9954160d1bd574a915d99b59d26f45e1092307e179010e0007f0a2746c0da9d⟩ (by decide +kernel),
  checkedHints ⟨29253233383607, 11, 0x1d2eafbff9c5282e74a9ad3677c613c37f98edd17a362b527ce12e4a552a1f2e63b74af8fbe1b8471f2a408bc343dc2742c016776db8f6d9ea7c78e53e0547167e1fe445989b531c776d992ea42f31c7e1fe409a052f76dbc80870003f87f9a4fc6798ed71d4ed⟩ (by decide +kernel),
  checkedHints ⟨29253250156727, 8, 0x7ab43e03d6b3ff1fe63b745e8d870ccddf315b72fb8f44581340a5eedb79010e0007f0ff3f18ed4ed71d⟩ (by decide +kernel),
  checkedHints ⟨29253364941751, 8, 0x235d5be173037c361dcc4fb09ba9beae38ba7ad72236006c7610c2b8e0007b0e267ab73bcbd5⟩ (by decide +kernel),
  checkedHints ⟨29257431253901, 7, 0x437ff4d591b1ed80071f05a4f730e9ab9eaef6ab90003f2af82bf335779⟩ (by decide +kernel),
  checkedHints ⟨29257548202151, 7, 0x4aa9c76f99358b9c5c82fb5691300007e0a9dbf171d8ed⟩ (by decide +kernel),
  checkedHints ⟨29258833734893, 5, 0xa66273b25d1d45a4c6963e18571d4502ccb1c000f51585f9⟩ (by decide +kernel),
  checkedHints ⟨29258833735111, 7, 0x228c018571fa6db40007a8ac24d66a9f5⟩ (by decide +kernel),
  checkedHints ⟨29258839909799, 8, 0x830e811379774a9b6c0ecc15fb68000f517e24d4a6f8de9d⟩ (by decide +kernel),
  checkedHints ⟨29261761456311, 8, 0x4be838b0b1eb972fd0a4d445e541951353970399d638e9ab9eaef6ab90003f2af42935f8f8de9d⟩ (by decide +kernel),
  checkedHints ⟨29261959103411, 11, 0x42179eafc4a7b96dcf5d28032ba92ff171d61b161ea0549f8b8e87766416dea9396e8971d11789a2818c396ec3e916dd421cef69cb7a4a2786fc6b906be7e2e5c77c36004859d138988b26ad34c5e9f1a4c1d13024c49a8ba39c72892402101e11f4961f8bd56e75ad0d⟩ (by decide +kernel),
  checkedHints ⟨29261963201395, 8, 0x205c9f58006c744b73b3b89e5400007a25575b9f8bd5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank58 : List ProvedWord := [
  checkedHints ⟨29261963201437, 6, 0x40eaef6ab90003db97e447779⟩ (by decide +kernel),
  checkedHints ⟨29262096894427, 4, 0x3ed00007a25b9⟩ (by decide +kernel),
  checkedHints ⟨29431747987259, 6, 0x800001e8901adcef5⟩ (by decide +kernel),
  checkedHints ⟨29432526442100, 8, 0x43ce99034acf8015bd96e82eef5376f509700153d4fd05ed0ec531b19e3325c002bcc708900ad447cd3d05dde9350ed⟩ (by decide +kernel),
  checkedHints ⟨29443104835303, 6, 0x100363b4dc4c0003c05f8935⟩ (by decide +kernel),
  checkedHints ⟨29484058545614, 8, 0x24b609eab6ddad86c3e7545804d0297800a5edbde6d96b0d939f0003c7aa0bf3b09c9d⟩ (by decide +kernel),
  checkedHints ⟨29487287880343, 7, 0xd0c6986a8f6aa388b08900ad447cd3f9adef59a935⟩ (by decide +kernel),
  checkedHints ⟨29487781064859, 8, 0x252a941d452513c342c18c318638a689992ea42f31c7e179010e0007f0d258612dd4f9⟩ (by decide +kernel),
  checkedHints ⟨29488361016950, 9, 0x10423f2e2ffda2fb4ddccd8626c4d4431e2fec1659f03f5b7b14c6c678cc97000af31c22402b511f34f4147abce9350ed⟩ (by decide +kernel),
  checkedHints ⟨29488362032758, 9, 0x20847e5f4745ffb45f73369bb06507e9f6ff99f52660dee26c4d4431f474364e7f4740fd8bfadbd83200da786f79b65adea08900ad447cd3f874747abce935⟩ (by decide +kernel),
  checkedHints ⟨29488616511881, 9, 0x10dbb17a4bee47b29b02852e50fbdadf0d809962060e694530ea38b21133825aaacbe74873ad2e8d00715d2b7c2bac74486d0cf934f51838c714cf8d54ce813e898ff530055534e0755597c47ad3d13429b6ef5⟩ (by decide +kernel),
  checkedHints ⟨29495743595191, 9, 0x2759cfcce16deeee37d84ea21aa3daa8f53507a22c06edee6a6c9cc3a5c000a511fb4f0de8448056a23e69edda1379a93529d⟩ (by decide +kernel),
  checkedHints ⟨29495745675831, 8, 0x2f9ae5799aa3daa8f534459e5da5a18571ea680796fdc8001f535879a93529d⟩ (by decide +kernel),
  checkedHints ⟨29495745692342, 8, 0x10a4dd4307a2dbdddc6fb09cb50d51ed547a9bc222d021f0ee6a6c30ae38001ec2137879a93529d⟩ (by decide +kernel),
  checkedHints ⟨29495748267579, 8, 0xf374576d53db2d666c042c665c72f73ef45e8d935736e1092307e179010e0007f0a265acf6b75⟩ (by decide +kernel),
  checkedHints ⟨29495839747351, 11, 0x208e1fbf5c88d9b59aeebac0b7c66a467c118d9f58e06d2c74dd1150fe89551783605778fcbe2617517da6ee66cf8ca54768458aa25642df31f50c7cbf51f0fd116636e99258431c000da7c33fe7aedb3737a7f3a79397c06cbfa5c005a7002a7bc5f34fc3f7130bb7cb350ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank59 : List ProvedWord := [
  checkedHints ⟨29495840795671, 9, 0x81c287f706d45c2615de3f2f8945f69bb99b4a8a5c222cc6de3b3ea921f3aa63bb6dd324b08638001b4f867fcf422402b511f34fc3f787137cb35⟩ (by decide +kernel),
  checkedHints ⟨29495856847511, 10, 0x258ee2c5e92fb29b0db72fee6116133378bb4ddf34a98222cdba43735476a8f6aa3d8de18488b768e1a178361c7a3f4945ce84a798ea000af31c8718b511c708900ad447cd3ec6f0c279ab7531dd9d⟩ (by decide +kernel),
  checkedHints ⟨29495873562807, 9, 0x1313337e6762f497dd4f6416ba40a8e6d26ef098d88b0e2d4b7d2a98ff95e3b3ea921f3aa63ccd02cb799b08900ad447cd3d377879a94d71d⟩ (by decide +kernel),
  checkedHints ⟨29495873596951, 9, 0x2f203f310f7480576c70a96c74dde165f663600a5bcb599b4dd944067511e0d79b6fb6f1d9f5490f9d531c22402b511f34fe196add79ab35⟩ (by decide +kernel),
  checkedHints ⟨29495873620631, 9, 0x10d3337e0b0151c5ba0296e22ccda6edaa22ba5aa3daa8fc222de3b3ea921f3aa638448056a23e69fc3cd5bab35a9d⟩ (by decide +kernel),
  checkedHints ⟨29495877747383, 7, 0x12f24d7f9b3547b551c458448056a23e69fcd49ad5529d⟩ (by decide +kernel),
  checkedHints ⟨29495877812887, 8, 0x21a6032932ff35ee426daa3daa8e22c22402b511f34fe6b5549ab3529d⟩ (by decide +kernel),
  checkedHints ⟨29496228671579, 8, 0x10213c33378bbb5d963b8706e859e9ae93ea737c53c26361d54670281962afc874a5e747faa03a26390ec24c69ccd9f18e29e4867c000fb1ac3c38984b75⟩ (by decide +kernel),
  checkedHints ⟨29496236774043, 8, 0x252a941d452513c342c18c318638a689992ea42f31c7e179010e0007f0d258612dd4f9⟩ (by decide +kernel),
  checkedHints ⟨29499084115175, 7, 0x102d20cf8a6f9984a28a60599638001ea2b093536bfbd⟩ (by decide +kernel),
  checkedHints ⟨29499351903463, 6, 0x4caf67c6963e18571d4502ccb1c000f515849a9f5⟩ (by decide +kernel),
  checkedHints ⟨29499351903469, 5, 0xa66273b25d1d45a4c6963e18571d4502ccb1c000f51585f9⟩ (by decide +kernel),
  checkedHints ⟨29500400223539, 9, 0xfc87a173226baed6c57676600a96c7c1a891aa929cf8001f83513f126b5d5eaef5⟩ (by decide +kernel),
  checkedHints ⟨29501104205006, 6, 0x81f4f97c000f96a82c24f9⟩ (by decide +kernel),
  checkedHints ⟨29501228977351, 7, 0x416428b0da9bbbe61b5598d28515c75140b32c70003d4514a0d26b7bd⟩ (by decide +kernel),
  checkedHints ⟨29501237104078, 7, 0x37bf0655f5dc36d44f2fc16084a716094c721c0b32c70003d45417e75069f5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank60 : List ProvedWord := [
  checkedHints ⟨29501237374155, 6, 0x3ed2befbe4d2fdb40599638001ea2a250690d⟩ (by decide +kernel),
  checkedHints ⟨29501237374158, 6, 0x6f7f2afa89e5f82c1094e2c1298e43816658e0007a8a82fce9b5⟩ (by decide +kernel),
  checkedHints ⟨29501245922422, 9, 0x85cb8bb77a9bbc5d80054f05ec35d0ec531b19e3325c002bcc708900ad447cd3d05dde9350ed71d⟩ (by decide +kernel),
  checkedHints ⟨29501471862091, 7, 0x2005db2d66d0d469449183a8a0599638001ea2a27e74facd5⟩ (by decide +kernel),
  checkedHints ⟨29501471862094, 7, 0x414682c1094e2c1298e43816658e0007a8a82fceb2e9f5⟩ (by decide +kernel),
  checkedHints ⟨29501474088359, 7, 0x4c2e0a8b97cda16731b02ccb1c000f517e24d5eaef5⟩ (by decide +kernel),
  checkedHints ⟨29501474088365, 5, 0x40f4cb1c1a471d4502ccb1c000f515f9e5d⟩ (by decide +kernel),
  checkedHints ⟨29501488639207, 8, 0x201d98ba9f51e57ab2fb31b005767aa6ec7981764e8000f2eb3d7c69f526bf1⟩ (by decide +kernel),
  checkedHints ⟨29501488639213, 7, 0x44cd63e4e93a0003cbabf33d57a9f5⟩ (by decide +kernel),
  checkedHints ⟨29501488639431, 8, 0x12266ddf0594b51e4facd5516cbf1d58aabe9f2f9768001f2d4fafc49ab2eb35⟩ (by decide +kernel),
  checkedHints ⟨29501488639437, 7, 0x205ca1f7b5b0dac9a3df0000ff9d7e59ab2e9f5⟩ (by decide +kernel),
  checkedHints ⟨29506485912503, 7, 0x9898384bb46ed89b1e4043f3680344ce1768001eddbc37cf35⟩ (by decide +kernel),
  checkedHints ⟨29506516419511, 8, 0x58804b80acdb4f5edc4c2f66b6054b6381b1c275861a082e00f0003c2758712e3779⟩ (by decide +kernel),
  checkedHints ⟨29506518549173, 8, 0x100bab05b9da6d71a22f130dfc16f9e73e69697b617af5b1e525437eef305bd09d9449201080f08fc169b5c680bf1⟩ (by decide +kernel),
  checkedHints ⟨29506519466935, 6, 0x102dfc5dbf16eddd444f2021c000fe1b9df8d0d⟩ (by decide +kernel),
  checkedHints ⟨29506521301943, 7, 0x5bb8b8cd980369f9da0bd79010e0007f0ff5a1bf1⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank61 : List ProvedWord := [
  checkedHints ⟨29506522448309, 8, 0x6bbc51006c769b82eefdc4c085e80007e0ae3405f8935⟩ (by decide +kernel),
  checkedHints ⟨29506522743709, 7, 0x9ad010bd0000fc15c6cd501779⟩ (by decide +kernel),
  checkedHints ⟨29506535719845, 8, 0x3c3e19aecdc283d117f1992ea42f31c7e1e1ec79010fcda00d13385da0007b76f0d279a9b5⟩ (by decide +kernel),
  checkedHints ⟨29506540438429, 7, 0x20f6c001a2670bb4000f6ed7e607779⟩ (by decide +kernel),
  checkedHints ⟨29506544632759, 8, 0x40aab85bb7b909b91bdef254052a8fc283d117899100d685be0ce11d0d6e5dbcdaddb78ecfaa487cea98fbdd8035a112015a88f9a7a4f7e1a1bcd779⟩ (by decide +kernel),
  checkedHints ⟨29506546467767, 9, 0x8c5dc84dc8d82540547e141e90d11789819da0bdfebc4de5f990615c7e179010e0007f0b0d0d21bcd779⟩ (by decide +kernel),
  checkedHints ⟨29506549842871, 7, 0x120b06bfdc84dc8d80c283dc4cc4de5f06a2bf6cd0615c709d0000f09d61a1bcd779⟩ (by decide +kernel),
  checkedHints ⟨29506656928219, 9, 0x204d54eeda6d3b67d6a5f9697b66b795144006d3e19e0007e0a8971b354051ed⟩ (by decide +kernel),
  checkedHints ⟨29508579840871, 9, 0xcb1d6f8309ed30f728d646cf99adea92755ce5511b00a1617a75a756d52cb4be8922be733b0e0d806c761c20003d871342a35aea4d779⟩ (by decide +kernel),
  checkedHints ⟨29508580369771, 8, 0x246639d56d9d5bb59e5c7739bd39d8cdf77ad3184634530a96c70003cc6b0e6f6127ca35⟩ (by decide +kernel),
  checkedHints ⟨29508720083419, 9, 0x72a8adcc857c0a23ad85e9d58c5c29c1bca8000f44d0a8d405aeb354f9⟩ (by decide +kernel),
  checkedHints ⟨29736584682733, 9, 0x48bfe12eae67acaeefac0bfdcdf9e476a69d7be0d6796ab2d61cf97c3372777dc2664ba975ec7883f495e44252b3898e43f250bb60e6991d7be4fceaacce9f89797f19c000da7c33c000f0bf7e4f0cf33d5b9⟩ (by decide +kernel),
  checkedHints ⟨29747704829671, 9, 0x23506df0b8cb9c006d3f0feecda35611d0d20458063dc7c1c00f4d950a5e07b0ff581a42b0d⟩ (by decide +kernel),
  checkedHints ⟨29766563004718, 8, 0x1c52c60661f82c5ced6c19a4158585bd584828a60420fcc70003d0561c48aeef50ed⟩ (by decide +kernel),
  checkedHints ⟨29783856214381, 14, 0x3a3bd7db7fdebf6dc01756192b87ec5575db2ef5aeb3062b140260359f93896186bb5b23dc3f745c7588ec0b75419f9913187d85eabedd4ac4f873f30a026055fc73efc9617aab0973e3eddbb15d85d579963975c4fb312991a58e5d58513b0b7cbab0b74c139c0054f14bcbae250fecdfeeb7de1fb0017b89e4d88d32cf67d8585076852c282f7c7a3570d61c66a453e6b2a000e3ec768e71a8b6d408d0457167d8fc961616235d481a6e8e314c2269293690ba0bb0728fc914c36a04b8940272fd481c970e8299f241d001ce71fa3b470067cbe1105cd0ce3b47507160a9fb4f5a7f2587125d7f9dad31d4ed69d⟩ (by decide +kernel),
  checkedHints ⟨29783872975214, 8, 0x5841f0aa00eb24d1f12c25d76b7930eaeab8a3aa972edded6d3325333e09df4fec76161618253e31c532892402101e11ec3892ea2ba09⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank62 : List ProvedWord := [
  checkedHints ⟨29792339169646, 8, 0x112ffdad185c57f472ae707b515b89fd1246b3f754170b80841f98fdd419a002a781e0007f754163aef50ed⟩ (by decide +kernel),
  checkedHints ⟨29798858818343, 7, 0x2030f76c46c5aecc6bed0d94ecbe116363b0cf5273355a1b0c2b8e0007b0cf5e6adceb5⟩ (by decide +kernel),
  checkedHints ⟨29800805766887, 11, 0x102ffbc2fed4ac5b7dbf29d5b7feafe084c958abad6cbb096b07a5bfbceeca7659babb13c57c058e0b5615160a9ae38615c716a0006d3e19e00078b56184df561be37fb485⟩ (by decide +kernel),
  checkedHints ⟨29800822540007, 9, 0x214583d2dfd94ecf385b4160c2b8fdd40369e2d60007f756161bfdbe3485⟩ (by decide +kernel),
  checkedHints ⟨29800822540142, 9, 0x1cac51655ae7b7ec46fbb6fde00c7be3627bdbfbfede0fa1f62e87ca20bef50615c7e1eeaa980003fbaa0ac2c37c6ef50ed⟩ (by decide +kernel),
  checkedHints ⟨29831192555883, 6, 0x4c900d2e8e71d8407bfa9e41555ac2892402101e11e8971a09⟩ (by decide +kernel),
  checkedHints ⟨29835488401127, 10, 0x400ab2dd80f6ed6c361c8e1012c3dc35ff5834516ba6a5c27675d2152d8fc209e142b7adbd8f9dd48348e3f0f0a0d15bd6dede40438001fc3c2827e25d6f7ae3485⟩ (by decide +kernel),
  checkedHints ⟨29839690789229, 12, 0x800c3b5b0d44a92ef45c7588ec0dbb8985263e1b45d4b985d614577b5b315155d76256cbb08bd7d1ab55ee1ac38cd4e26235d481a6e8e314c2269293690ba0bb0728fc961453b8c145d3eb1f9200347d8e09df4fec7e4c8ac2c0e94c7464324b1c1287160429cb93386658fc9039725c0a67079d97ce3f472892402101e11fc991712c25d6175794ed⟩ (by decide +kernel),
  checkedHints ⟨29839707500909, 10, 0x51b1d5b67fdba3bfb01ec2861f2eac2824577b5bfacedf4e82a80f68d6ad66498587b55ee1aca40553476179201a5d1ce3e2584bab264a667c13be9fd8ec2c2c304a7c638a65124804203c23d87125d412c35794ed⟩ (by decide +kernel),
  checkedHints ⟨29839764561133, 8, 0x48ca160506c0fe5f3cb4379f77f8192ea5e4043f250bb60e6991f3bf0003f93c33cdef67a875⟩ (by decide +kernel),
  checkedHints ⟨29839774085485, 11, 0x843656bb5ba2c97623b3aa83fedd1dfd80f6c50f94755ffeac2824577b5bb6ddfbe99c67ca5752100145738fb1f24034ba39c7615846cb16fb5218253e31d8514c02a42cfb1ca249008407847b0ac209feac35794ed⟩ (by decide +kernel),
  checkedHints ⟨29839782450023, 8, 0x407fc7f2b9e3572236dce577f2a901e663fb1c12c2f24034ba39c72892402101e11e09f8b8d0edd9d⟩ (by decide +kernel),
  checkedHints ⟨29859391805159, 6, 0x814db22e13030ae38001ec3abb3c875⟩ (by decide +kernel),
  checkedHints ⟨29859609843431, 5, 0x2018571c000f61d5de5d⟩ (by decide +kernel),
  checkedHints ⟨29861723772647, 9, 0x240f8023a1a408b00c7b8f83801e9b2a14bc0f6129b7bd06d65d⟩ (by decide +kernel),
  checkedHints ⟨29863404681579, 9, 0xf66c93086feddb733b7bfe00e3d9fbf1de4806974738ef7fac3fc80f6edae5f0937f21571a1dacfdf44855aed56ba21121bfb76dccec3c75860006d3e19f67eca249008407847f8ea27f971a09⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank63 : List ProvedWord := [
  checkedHints ⟨29866403142187, 11, 0x49ceb5f22f707a5bfbceee977ed7dd017204752e7aaa1f7b5b01b3712b858e27f667b16b332c8058facf8993fa0159869cab19c2ae6cd15beb3e261293600256eb1e67b0058f8993fb22c2a5b1e67bc9b28b2a368929c526b3ac2fa406cbfa5c26802cc01a97ad3e23e69f8984c7515d19d29d⟩ (by decide +kernel),
  checkedHints ⟨29867315103274, 8, 0xa2892b8d74db00eb02e130caa0890cd956b906ae144f24f2021c000fe1a4b08759e485⟩ (by decide +kernel),
  checkedHints ⟨29867394466531, 8, 0x47ef2e744f7b7f6cbd905830ae3f7500da78b58001fdd5875b4a6d55⟩ (by decide +kernel),
  checkedHints ⟨29867444803239, 7, 0x54b48c3e684d73ddb0a765f08b1b1d86120615c70003d8679e6b7d485⟩ (by decide +kernel),
  checkedHints ⟨29867552806599, 7, 0x4490ed054b63cf3ebe89d797ffac8b0000ffeb3cfc7bb485⟩ (by decide +kernel),
  checkedHints ⟨29867700655335, 9, 0x81bbf82ad76cb7603db0d80d2aeb6f7dbec28b5d352e13b3ae90a96c7e104aaef0b3982b7adbd8f9dd48348e3f0f0a0d15bd6dede40438001fc3c2825577e2e3485⟩ (by decide +kernel),
  checkedHints ⟨29867700657389, 7, 0x467c056f5b7b1f3ba90691c7e1e141a2b7adbdbc80870003f878504d4eb8d⟩ (by decide +kernel),
  checkedHints ⟨29871674825797, 8, 0x84c60c9752f2021f9285db0734c8f9df8001fc9e184b0d0eabbd⟩ (by decide +kernel),
  checkedHints ⟨29871789966263, 8, 0x2030ba5606f86ca413d58666c7984cc3df46d96d93583b3f8d5b41af4000fcedd85859ea4d579⟩ (by decide +kernel),
  checkedHints ⟨29871876152557, 7, 0x40c681a8d54c9752f2021f9285db0734c8f9df8001fc9e19eb3c875⟩ (by decide +kernel),
  checkedHints ⟨29871976815853, 8, 0x100edec8b84e73192ea5e4043f250bb60e6991f3bf0003f93c333b3cd4e875⟩ (by decide +kernel),
  checkedHints ⟨29872776034487, 11, 0x80035ccfd3b93dcaf60b470f4ee7586d81722e13d2b53ee5c6d49fd6e80cb873ae55e9df5dc36f27c3cfb87aaa54b9c1a57aaf0973c36052c1c030a39ee3bcf727b95edaa2135d275519c0a0658abf21cb3529325512f3031da904e80c28e718f71f26f0e7503a3d260cd00153c0f79ee4f72bdfc60ba8e3f527505e638f937868a4cf80c97000af31c2a5b1c000fc9bc349ceac3d3b7d679⟩ (by decide +kernel),
  checkedHints ⟨29872863707879, 7, 0x58b143cc9a1da66dc20003d84bab0a4d579⟩ (by decide +kernel),
  checkedHints ⟨29901644367627, 8, 0x2367079722446f7283bb2ad5f00000f44b8d81a2347b485⟩ (by decide +kernel),
  checkedHints ⟨29901657738810, 7, 0x116b65502a76068b996ae55ae53a26838586f2021c000fe144c0da9d0ed⟩ (by decide +kernel),
  checkedHints ⟨29901860765998, 9, 0x100420359d05e5d9eab5745c8fbda08b80369e0d79b40841f98e0007a0b3d79756ac750ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank64 : List ProvedWord := [
  checkedHints ⟨29903985267559, 9, 0x20069b0b33522b0e26698058e0007c8ac2c2d75d6abcef5⟩ (by decide +kernel),
  checkedHints ⟨29903997841766, 10, 0x109eec8f7bd7cbb06261412edd8aef6b615401d649a3e2584baf2694ccf8277d3fb1d8587b61652002a7b08d5c3586094f8c714ca249008407847b0975c48257931d⟩ (by decide +kernel),
  checkedHints ⟨29904115298669, 13, 0x10006186b23dd6bb5a4bbd171d623b92c12562abaed97663463a06d30bcba5cbb762bbdadc36f5f89a58f94800a9ec322b0be3d1ab86b0e33538988d752069ba38c53089a4a4da42e82ec1ca3f258514ee305174fac7e4800d1f638277d3fb1f9322b0b03a531d190c92c704a1c5810a72e4ce19963f240e5c970299c1e765f38fd1ca249008407847f2645c4b0975deabceb54ed⟩ (by decide +kernel),
  checkedHints ⟨29904132075884, 11, 0x90da47ba2c9771d623b09eec8f7bd7cbb06261412edd8aef6b615401d649a3e2584baf2694ccf8277d3fb1d8587b61652002a7b08d5c3586094f8c714ca249008407847b0975c48257931d4ed⟩ (by decide +kernel),
  checkedHints ⟨29935982087397, 7, 0x20d200e3f0aafb49ab72b73552279010efbef36fd405556dda6c681a80350003daaefbef082485⟩ (by decide +kernel),
  checkedHints ⟨29936097236711, 9, 0x2d9f5fff792c56db5298f23dbfd6bff0c4d9d0b5916a2c1535c70c2b8e2d4000da7c33c000f16ac3090ea53485⟩ (by decide +kernel),
  checkedHints ⟨29936114009966, 7, 0x40aedb2b56d94417dea0c2b8fc3dd55300007f754158586875⟩ (by decide +kernel),
  checkedHints ⟨29936162271925, 9, 0x46a87e61255684a95a6deb5ab7c2df1a579b9309ee426ce76064ba3f26474459a90a59d00b3d15f63bf30907e645c26618cf9d1f9308900ad447cd3df99e79ad55b1d⟩ (by decide +kernel),
  checkedHints ⟨29936163292053, 7, 0x2a58ece022c6c77e5872418571c000f617e79aff6eb5⟩ (by decide +kernel),
  checkedHints ⟨29936163305261, 8, 0x37d61be1d9c0458d8efcb0e4830ae38001ec2fcf3561a1d485⟩ (by decide +kernel),
  checkedHints ⟨29936164287917, 8, 0x1b671f36fbbb6dfbd7ffdcfe2950b6d14ac95a6d989b2ae6bdda0d54f9457d4b9d2a6db0bccd485174708b1b1df961690348e3b08615c70003d85f9e6b7d7a7485⟩ (by decide +kernel),
  checkedHints ⟨29936164288301, 8, 0x2a59335f652b2569b605e66a428ba38458d8efcb0b481a471d8430ae38001ec2fcf35beac3485⟩ (by decide +kernel),
  checkedHints ⟨29936164304437, 7, 0x36dc1799a90a2e8e116363bf2c2d20691c7610c2b8e0007b0bf3cd679b1d⟩ (by decide +kernel),
  checkedHints ⟨29936164344373, 8, 0x12dba7a52b4db3b3808b1b1df9618483f322e13c90615c70003d85f99e79aeb59ed⟩ (by decide +kernel),
  checkedHints ⟨29936164349741, 8, 0x10cb8fc96db11d9587e3f8a569b7ad63f5d9c0458d8efcb0e4830ae38001ec2fcf350eac3485⟩ (by decide +kernel),
  checkedHints ⟨29936164352669, 8, 0x36dc58fa12a569b61d9c0458d8efcb0c241f991709e4830ae38001ec2fccf3cd486eb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank65 : List ProvedWord := [
  checkedHints ⟨29936164353581, 9, 0x35dc109e6b4dbd6b3da084d737d7ddb3b3808b1b1df961849920c2b8e0007b0bf33cf350eac3485⟩ (by decide +kernel),
  checkedHints ⟨29936164369076, 8, 0x11f3852b2569b7ad745799a9a96d40458d8efcf0c258407e50591709e442df7a830ae3f0910001e82b0bf33cf35b1d⟩ (by decide +kernel),
  checkedHints ⟨29936170571495, 5, 0x800007df59e485⟩ (by decide +kernel),
  checkedHints ⟨29936170587829, 6, 0x806d3f33cfc60348e38001efccf3cd485⟩ (by decide +kernel),
  checkedHints ⟨29936214475703, 7, 0x58988b981b29013d585611e78a11b65b64d610001ec3899ea4d579⟩ (by decide +kernel),
  checkedHints ⟨29936243776398, 10, 0x107abbaff6f4dc8b81605130c4ee4de2600d1fbaf2749dc604cd71fba806d3f2fee2765124804203c23fbab08279a98eb35⟩ (by decide +kernel),
  checkedHints ⟨29936297784229, 7, 0x8454cbe8dc6bef670116363bf2c33d4ecc8dbb9846d6ab920c2b8e0007b0bf33d79ae35⟩ (by decide +kernel),
  checkedHints ⟨29936398447015, 7, 0x995005cf55d2a11d0d20458063dc7c1c00f4d950a5e07b0f4ee35⟩ (by decide +kernel),
  checkedHints ⟨29969669470571, 10, 0x803128fd26cca552270559f7f9b9da76c0e34ef52feeeff6b501838c5c900d2e8e71d138280f7f1b0b8c1512f5b56b064298693074bfb12401b3cb380170b4f9de9449201080f08fc151393a0979d9ed⟩ (by decide +kernel),
  checkedHints ⟨29986256548173, 10, 0x1314092e488fa0c2e0d618eb11ddd4b2c2e38dd2324115f638b3b098db0bc2c68d28c8304a7c63f27068a6798b4cb2e8e0970b6cdf491c5858fccfc9039725c0a67079d97ce3f472892402101e11fc9c1ac3894ed85d⟩ (by decide +kernel),
  checkedHints ⟨29986577223286, 9, 0x100423f2fa3afdb3369bb0c2e0defd585c20a1bd2ed96b14c6c678cc97000af31c22402b511f34f417477c693565d⟩ (by decide +kernel),
  checkedHints ⟨29990832244171, 7, 0x222f67c00e6744cafa00007d0ea2605c9d1ed⟩ (by decide +kernel),
  checkedHints ⟨29992860649191, 6, 0x4000ade3afc6d7600007c75f8935⟩ (by decide +kernel),
  checkedHints ⟨29993540006971, 10, 0xd562a691f28aa6c0bcbefbbbcdefc6c39ac6eea6fcac3132cbe9f0b0633931858fcce0c9337d3818ce02c7e678de80110b68e2e0054f03c22402b511f34f8dec0bcd6aa82ebef485⟩ (by decide +kernel),
  checkedHints ⟨29993540036188, 9, 0xf2fc3492a17bdb1b4b7415f9cdec8dd55954b97c5b797d88f6fdb32409693ecc2264aa63a320c9337d3818ce02c7e67415f909cec97474169314c6c678cc97000af31c22402b511f34f415f981737be5485⟩ (by decide +kernel),
  checkedHints ⟨29993540036204, 10, 0x1a4b67fbc56aa8341e5fa425d5d6b817ff07ea0541bcbec47bcdedfb6123f3f3ddb53723755619204b49f6611325531d1906499be9c0c670163f33a0afc84e764ba3a0b498a63633c664b8005798e112015a88f9a7a0afcc0bddbe5417485⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank66 : List ProvedWord := [
  checkedHints ⟨29993540036212, 10, 0x1a4b27fbf2fd4dfad712eaeb5c1f81417ff325f9a47e26afce6f6a6e46eaac31a26b02f2fb11ef37b05d81f9963f37428b422e2efcbbf302ccddaecc9025a4fb308992a98e8c8324cdf4e063380b1f99d057e4273b25d1d05a4c531b19e3325c002bcc708900ad447cd3d057e60526afdbe5485⟩ (by decide +kernel),
  checkedHints ⟨30031969529162, 6, 0x2522a74836e6f4bff6ada21c0841f98fe3a0006d3e19e0007f8ea0a89⟩ (by decide +kernel),
  checkedHints ⟨30031969658181, 7, 0x40bf80691c77bfd3aab33a7e25e5fc67000369f0cf0003c2fddf9f8935⟩ (by decide +kernel),
  checkedHints ⟨30034231325398, 8, 0x200fbd29d79d4dde2ec9bab381e40438001fc2f3abd5f7acd74fd⟩ (by decide +kernel),
  checkedHints ⟨30101776373479, 9, 0x4391c23262639c20961ee1affaca956f4a956f412dbd945ae9a9709d9d74854b63f0827850adeb6f63e77520d238fc3c283456f5b7b79010e0007f0f0a09f8975f6d⟩ (by decide +kernel),
  checkedHints ⟨30101776381221, 9, 0x477f8004f0a5ced6c57664b732cf8278561ecc6c3a91a5c2f0c35dc61f3ba90691c7e1e17fabb442684d31f8500369fc2f0c358131ce1c1dbc80870003f8785fea09f8ad5⟩ (by decide +kernel),
  checkedHints ⟨30102241941223, 9, 0x41b8f603f7ca411d0d20458063dc7c1cbafd4007a6ca852f03cbab0f0a0db7bd⟩ (by decide +kernel),
  checkedHints ⟨30102246135527, 10, 0x801c20d15bd04fc77b6dbd945ae9a9709d9d74854b63f082587b0ea725c30d63e77520d238fc25d4098ff570c35bc80870003f84ba827e3c294df6d⟩ (by decide +kernel),
  checkedHints ⟨30102248232679, 7, 0x80152d8fc2b0f659bea0003cbaf0bf1bdef8d⟩ (by decide +kernel),
  checkedHints ⟨30104791951597, 8, 0x43ee02c8d3e0001fdbd617e7131d48fd⟩ (by decide +kernel),
  checkedHints ⟨30106921441835, 8, 0x800a6458554e5f14e261373b061645b5414571c000f14e26131d4a74f9⟩ (by decide +kernel),
  checkedHints ⟨30107767935175, 7, 0x8cfd2bf04afbddb22ca2caa00153f3b4000f21bddb091ed⟩ (by decide +kernel),
  checkedHints ⟨30110097872615, 8, 0x10a2d74d4b84eceba42a5b1f8412c3d8752d2e186b1f3ba90691c7e1fea3c80870003f87fa827e37bd⟩ (by decide +kernel),
  checkedHints ⟨30112075486405, 7, 0x2025dd5009ee426c7ceea41a471f85e40438001fc2091ed66abbd⟩ (by decide +kernel),
  checkedHints ⟨30114177585723, 6, 0x2b3f43e0ad64594c2df0000f56a8984c75⟩ (by decide +kernel),
  checkedHints ⟨30168092904811, 7, 0x259636a596b2c5c9b5d2a6dbb6e9f7c308000f6171af3a6d579⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank67 : List ProvedWord := [
  checkedHints ⟨30168335268679, 6, 0x20001b4f86786fec00885b4717002a781fe3bf1⟩ (by decide +kernel),
  checkedHints ⟨30168625780381, 8, 0xca632a8019b2acf3cd6b90dd86d574830f0cf3898d1b2ff0c8b51709cc81a571c30ae3f2784c9752f2021f9285db0734c8f9df8001fc9e1619e79a875⟩ (by decide +kernel),
  checkedHints ⟨30168750247483, 6, 0x44505124804203c23d12b55b9⟩ (by decide +kernel),
  checkedHints ⟨30169048419559, 6, 0x23503ceb093583086fecfb78400442da38b80153c0f6179d8ed⟩ (by decide +kernel),
  checkedHints ⟨30169366801645, 8, 0x805c8173a55dbb43ee0b07198545939d92e8f498615c70003d85f9814869b6e35⟩ (by decide +kernel),
  checkedHints ⟨30169400225131, 7, 0x32ffe82f55f2e50fb42e225a7e97328bf76a0b60e2980110b68e2e0054f03d8585fe579⟩ (by decide +kernel),
  checkedHints ⟨30170273239911, 9, 0x38ab6c1be0d46970b00b1f1229891890ffec8bbcc051115c0167d8ec2c2e25a7e97328bf76a0b60e2980110b68e2e0054f03d87138343aeb5⟩ (by decide +kernel),
  checkedHints ⟨30170294088046, 7, 0x61b00759268e5d7933b39e405e688fda7c359449201080f08f2ea09e5d⟩ (by decide +kernel),
  checkedHints ⟨30176487674277, 7, 0x1ae836ead5806d52605eed36de6be2f29f00b936d80007bf2b57bb613f1⟩ (by decide +kernel),
  checkedHints ⟨30176488247479, 6, 0xe0e0002a7e768001e43613f1⟩ (by decide +kernel),
  checkedHints ⟨30176500255973, 6, 0xde659f0fa821c1abc8087e6dbcda9a8a99ca200369f0cf0003c1afc209⟩ (by decide +kernel),
  checkedHints ⟨30176500810679, 6, 0x25672a6002a7f0e76bc80870003f8486f35⟩ (by decide +kernel),
  checkedHints ⟨30176518293307, 9, 0xad6db7d6ac3e8a29a0aa8d78253e1c5d65f38fc99449201080f08fa4b0b8d5e4daeb5⟩ (by decide +kernel),
  checkedHints ⟨30176552748603, 10, 0x819570b2b226b90eb0c254c0054fe144f8f46ac1ab8513c93c80870003f8692c24367936babd⟩ (by decide +kernel),
  checkedHints ⟨30176605505383, 4, 0x80001fddbf1⟩ (by decide +kernel),
  checkedHints ⟨30176634998215, 7, 0x12f32cf87d410e0d5e4043f36de6d4d454ce51001b4f8678001e0d7e104b35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank68 : List ProvedWord := [
  checkedHints ⟨30176635061710, 10, 0x3a7f0179813f3b556d76dd6111dc8247b6136427d2fcc48b7c0052f0686a835e6d038c05779010e354000da7c33c000f1abc3f3a09aaba7eb35⟩ (by decide +kernel),
  checkedHints ⟨30176682448615, 6, 0x118b833b7fac30ae38001ec2437bb679⟩ (by decide +kernel),
  checkedHints ⟨30176682456493, 7, 0x400b9ae4ca8b9eede6a00d7b779a8144fc88de6a5ce9501844698d8173481a471d8430ae38001ec2fcf76f3536d⟩ (by decide +kernel),
  checkedHints ⟨30176682456877, 7, 0x10eed56dd95b8d80c2234c6c0b9a40d238ec218571c000f617e7bb79ab0d⟩ (by decide +kernel),
  checkedHints ⟨30176682517405, 7, 0x43ab07a766c1e8b6f777b3d86d236f0f60c3f3a63665116f8340d51b787bc90615c70003d85f9f9de6b9bd⟩ (by decide +kernel),
  checkedHints ⟨30176682521245, 8, 0x11981939fb978d638fc1ad83d16d9e7bbbd9ec018612434c6c07e645c27920c2b8e0007b0bf33cff5e6b9bd⟩ (by decide +kernel),
  checkedHints ⟨30178594739047, 9, 0x1315158c1dbbf75342f6cacd361666a4561c4cc20003d8706b0a8d5976ba935⟩ (by decide +kernel),
  checkedHints ⟨30178740579607, 9, 0x1206ae6c7d9aecdac46f8a13000c7c49b273e8dbcdaddb0a96c731bc9b78ecfaa487cea98e112015a88f9a7f0e265ab350ed⟩ (by decide +kernel),
  checkedHints ⟨30249039484573, 12, 0x192f1fef81cd3547b551d9aa4e8f521bb7fbeeee77ec45805a63cd729d73e97e733ff5d9f51a8f51df7c7fb9e63b6ced86ba1dff5c6fb76fb770ace7ef8417007b9fb08900ad447cd3c2752747a94ebb521acd79acd5⟩ (by decide +kernel),
  checkedHints ⟨30249933931757, 9, 0x108576f6576dce7bfcfbc6006a1bdf9dce6325d4bc8087e4a176c1cd323e77e0007f27866767acf303abbd⟩ (by decide +kernel),
  checkedHints ⟨30251392965869, 7, 0x40037a6340d41293bc900d2e8e71ca2490084078478267a90abbd⟩ (by decide +kernel),
  checkedHints ⟨30251846540525, 8, 0x125b572ed6050b5ce5595d92d95ac2742c00decb5992ea5e4043f250bb60e6991f3bf0003f93c3f3ae367981d⟩ (by decide +kernel),
  checkedHints ⟨30251850733283, 6, 0xa5708981120d4491838001e89a1aed679⟩ (by decide +kernel),
  checkedHints ⟨30251913644261, 8, 0xcb60ae6856e72bb00f3035e5da165ac0e9ecf7647b0c9752f2021f9285db0734c8f9df8001fc9e184f2ecf581d⟩ (by decide +kernel),
  checkedHints ⟨30252509239015, 10, 0x2025470cf253a93b53eea6c26c029dfebc7fb84e8580ad1c20ba0d67ad276074f5752f1d9f5490f9d531f9305b4be1b9d4cf920eb3a38fd1c22402b511f34fe4f082ed0dfeb3cf95⟩ (by decide +kernel),
  checkedHints ⟨30257159638646, 8, 0x25a633f40fee640d2b3e0056f65ba0bdd5bbb4ddbd425c0054f53f417b8bf743bce967ca40316ff182bf31ccfd14c6c678cc97000af31fbad1004b3e3380056694bf69e67e8448056a23e69fdd505dde935⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank69 : List ProvedWord := [
  checkedHints ⟨30259148619943, 8, 0x8013c4d56aaf56178989d2e72f55aad7fbbe64d60c00007e0abd63af0d26bf1⟩ (by decide +kernel),
  checkedHints ⟨30260297653339, 11, 0x87cfc29dad9f5b262ef0c866e7529157f44fe96fb0337d2bfda5ec3ce14c169e73ac4e9b6c358eb9ed84c636d91f6a7d8cd810d0157e90d2e76b61b59425be35c97cd29d569a73d97f0ae29cdf4869b6ef25bee97973e105d13a7d7b9a9f6336abce9f55f173b5b36d80a717ed57b86b0da03ceb8e31c28ae3c4ed2f66d1340d4e5c0369f57f419a002a781f13a00d133957f4000f89dcea2921a7d7799e405⟩ (by decide +kernel),
  checkedHints ⟨30260679555862, 8, 0x8d5c0288f653bf6b12ad685389b9f71d602c2ea6a413be9fd8e2961606c5c02cb8171c639449201080f08f14e265aa76f8d⟩ (by decide +kernel),
  checkedHints ⟨30260689241015, 7, 0x4003ccc7f6380d29d61605124804203c23fc6b8df8bd5⟩ (by decide +kernel),
  checkedHints ⟨30261509238222, 8, 0x20f21b7e26df6e5aef7dfcec19a3f2e9bb89b3e35533a04fa263fd4c01554d381d5565f11eb4f8ed86da1abbd⟩ (by decide +kernel),
  checkedHints ⟨30262834562285, 8, 0x81177f5d6db5dc76cece017a3565d71203ac9347e4ca2490084078478267aff521479⟩ (by decide +kernel),
  checkedHints ⟨30271708665575, 7, 0x17cc0c342e13b4c18571fd7b698319c000da7c33c000f9deec33cb0d⟩ (by decide +kernel),
  checkedHints ⟨30271926703847, 6, 0x21662bb56760615c7f5ea67e9f277a000784eb0b0d05d⟩ (by decide +kernel),
  checkedHints ⟨30276220627161, 7, 0x82cabb5676095c69498c2c761dde80da2f6367c30ae38001ec2b3a4359acd5⟩ (by decide +kernel),
  checkedHints ⟨30276220631499, 6, 0x2a3c0cdaa3b2ebfa48f8615c70003d8567486b35⟩ (by decide +kernel),
  checkedHints ⟨30276220631514, 7, 0x102ebd362987a830ae3a0a0420fcc70003d056159dddeb35⟩ (by decide +kernel),
  checkedHints ⟨30279759631075, 7, 0x40cd55613a166d594997dc6f721379445be0626da7d76cd6c22402b511f34f71b55679⟩ (by decide +kernel),
  checkedHints ⟨30280430736103, 5, 0x4022402b511f34f9eb09⟩ (by decide +kernel),
  checkedHints ⟨30280514541287, 6, 0x6f3652f77cdaaed59de5265f08900ad447cd3eaab0d05d⟩ (by decide +kernel),
  checkedHints ⟨30280514561849, 6, 0x764474459a90a59d00b3d15f63a35868aed46b08900ad447cd3c06f35⟩ (by decide +kernel),
  checkedHints ⟨30284025534647, 9, 0x21fcc0b84e79852b57d76d9d20dcdacfc9f8ff3c3685d1689809a84e952e7c7df0d82b5fc88bc885be04d0297bb6de40438001fc3fcd27e33cad54ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank70 : List ProvedWord := [
  checkedHints ⟨30284042246327, 7, 0x1d199baaf973e3ed6ac357d76d9160dcdacff1fe7458adb97dc7a22c09a052f76dbc80870003f87f9f8a76f0d⟩ (by decide +kernel),
  checkedHints ⟨30284058795245, 7, 0x21956fae57615daad6c36192ea5e4043f250bb60e6991f3bf0003f93c33cb8d81d⟩ (by decide +kernel),
  checkedHints ⟨30284106826679, 9, 0x8b961f2e606f86e5b8c20df03541ecb6c307a0526052fc1ee36f7764d610001ec389bab3d49abd5⟩ (by decide +kernel),
  checkedHints ⟨30284125896933, 8, 0x323e28581dcaec84c4c1cf86f4212d54325d4bc8087e4a176c1cd323e77e0007f2786133d7975b9⟩ (by decide +kernel),
  checkedHints ⟨30284541097529, 6, 0x29988e88b35214b3a0167a2bec746be983ad56b08900ad447cd3d1af35⟩ (by decide +kernel),
  checkedHints ⟨30284788602599, 9, 0x4018dc5c8c87a658e02c7e4f0d0b0e9eaea5e3b3ea921f3aa63f260b697c373a99f241d67471fa38448056a23e69fc9e184f9505de5d⟩ (by decide +kernel),
  checkedHints ⟨30284808472121, 7, 0x9b223a22cd4852ce8059e8afb1d1ac34576a358448056a23e69e0379a90d⟩ (by decide +kernel),
  checkedHints ⟨30284808483937, 9, 0x81d653e105967486e9504836cdb7445e4f2f8448056a23e69efc90d59de9d31d⟩ (by decide +kernel),
  checkedHints ⟨30284918425319, 7, 0x2000001f82e8ec75f8935⟩ (by decide +kernel),
  checkedHints ⟨30285099210935, 11, 0x875557ef822a7697207c7dba1cff553b9e54b4f9f3f114b9d2b7bfbf1f7c370a3aa4fa341a9b59c45f483736b3d27e33cff39d74589d149fe727b95ec0a4ff39d605c26367a9f1e394f8151c59f87f9c9ec45fa603a3ff349806d3cfb60cd00153c0ffe5e7b2bde4be9f2fd25db67db325d485e638fc2f2021c000fe1a4ff39d7e33ca76ad5⟩ (by decide +kernel),
  checkedHints ⟨30288166390983, 8, 0x2018d0a47abd59ab02ca22e5eacdb6cdecfd11840007b08f59aa4d4fab35⟩ (by decide +kernel),
  checkedHints ⟨30288472966044, 7, 0x1353006d3d7b65bb7df618d46603f0765124804203c23f3a80d11d⟩ (by decide +kernel),
  checkedHints ⟨30289213392519, 9, 0x10009aad55ea3dac2f13fa8f3d57eeb000007af55aa0293566a3dbf1⟩ (by decide +kernel),
  checkedHints ⟨30289530489715, 9, 0x34a0e2d99fba58b0f1ca7c0a8e2ce89e1a1a22c990183f0a2664ba90bcc71f85e40438001fc34961a1bf1e1d⟩ (by decide +kernel),
  checkedHints ⟨30292499497366, 7, 0x7e52dfc7ea4f22892402101e11f437e37cbd5⟩ (by decide +kernel),
  checkedHints ⟨30292767932698, 8, 0x373e07b9574098c83a8955dae5b9f97089de683b02892402101e11e8955d1ed0ed8ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank71 : List ProvedWord := [
  checkedHints ⟨30292767935347, 8, 0x472e1e35cf6b99eb2bb6e60548aab63b0ececf5c4c02892402101e11e899ebb3bf10ed⟩ (by decide +kernel),
  checkedHints ⟨30292767936653, 8, 0x82b4e2fcc818b8e3d265124804203c23c12e367911d69d⟩ (by decide +kernel),
  checkedHints ⟨30292792883546, 7, 0x10d4ddcb4f6a7da2ed0762560f8d40bd61db402f59b41335c72892402101e11ec25d787779⟩ (by decide +kernel),
  checkedHints ⟨30293507870407, 8, 0x73ba4df0c6be202e77702c00000f017e24d57ab351ed⟩ (by decide +kernel),
  checkedHints ⟨30293508392678, 8, 0x461b47546c9ac000841f98e0007a0ba3abd63afc6f9⟩ (by decide +kernel),
  checkedHints ⟨30293571928759, 9, 0x10f8cb71720bed6acbcdf196de8eca200d8fc382c75c4c330f2021f050000fc17863afc686f0d⟩ (by decide +kernel),
  checkedHints ⟨30293572223719, 8, 0x226fbe32dbd1d860ad369362b04efbc80874dec0003f05e104fc63ad0d⟩ (by decide +kernel),
  checkedHints ⟨30293574058727, 7, 0x3c5a6f7c6ce1f3ba90691c7e109d79010e9bd80007e0bc209f8d0d⟩ (by decide +kernel),
  checkedHints ⟨30293627283687, 9, 0x103e37bf7ebb86dcaec3cef8f17275f1815aff64d63e659f81445fd5f51ccf82c0e675df4a200369f0cf0003f05817e37cf76af5⟩ (by decide +kernel),
  checkedHints ⟨30293637893575, 10, 0x230c01137e3495df7a6e05801f97f8825aff6a3713792e9fba812c2c45f1703171c709da4c000da7f66f09d9449201080f08fc1413f1be59aaf5⟩ (by decide +kernel),
  checkedHints ⟨30293641956982, 7, 0x80ad01083f31c000f417e3e36f9d9d⟩ (by decide +kernel),
  checkedHints ⟨30296820157324, 8, 0x8357350013cd46b73a127a4bddeeda7b62d1d5461a1738125dad22902507ad4b4801a976a17117675d2116363f0d2507ac21177520566e0533867471fa3f0d26184f510e949480c218f71f860b04250bb898e4380001ed57e16104f35a9d⟩ (by decide +kernel),
  checkedHints ⟨30296996584685, 8, 0x80f9dd48348e3f080f60bea62f8131c87044c533af6e17006d3d7b4000faedf84131d485⟩ (by decide +kernel),
  checkedHints ⟨30297021750509, 6, 0x48e8325838c51f3ba90691c7e161990615c7e179010e0007f0b082485⟩ (by decide +kernel),
  checkedHints ⟨30297021757803, 7, 0x40ee517683b8e8325838c51f3ba90691c7e161990615c7e179010e0007f0b082779a9d⟩ (by decide +kernel),
  checkedHints ⟨30297063169261, 7, 0x82c604cf54eef45b4d84f588d57c5edaed01ec1f3ba90691c7e179010e0007f08267ab8d11d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank72 : List ProvedWord := [
  checkedHints ⟨30297079946477, 8, 0x19e8e4416d1f060cbe0256fccfc33d613696486aa5daf3a3fd501d131c8712404d3814273e297fa5fc33d67981d⟩ (by decide +kernel),
  checkedHints ⟨30297088333543, 7, 0x200351aacf5c74192c1c628f9dd48348e3f0b0cc830ae3f0bc80870003f85841343485⟩ (by decide +kernel),
  checkedHints ⟨30297088335079, 7, 0xcf60bbb4a972f566db006a3559eb8e8325838c51f3ba90691c7e161990615c7e179010e0007f0b0826869f5⟩ (by decide +kernel),
  checkedHints ⟨30297088335085, 6, 0x23500d4dcc0352ed6ab1d064b0718a3e77520d238fc2c3320c2b8fc2f2021c000fe16104cf5⟩ (by decide +kernel),
  checkedHints ⟨30297088590631, 9, 0x8035a1b9eb12aa88d229025a7ad481efeef7685c45d9d748458d8fc34969eb0a0f727b78c24f425ec5ff7bddb4f783d33e3d81a817680d5aacf5a6642de9f052497f25d1f847ad2619a6418571f85e40438001fc2c3c282686aaef35⟩ (by decide +kernel),
  checkedHints ⟨30297088596779, 9, 0x46a89f86b6a8990749e3582adfcf4fe4bddeeda7b55d831861ee627dc8da2ec8eb8fb48a4096a50b88bb3ae908b1b1f8692c283d006a3559eb42de9f052497f25d1f8693990615c7e179010e0007f0b082686f3541da9d⟩ (by decide +kernel),
  checkedHints ⟨30297088596871, 9, 0x9444be093d25ec5ff7bddb4f6abb309aa80d686e3ae3ed229025a942e22eceba422c6c7e1a4b0a0f727b307912ca606a180f5f0497680c25da0d5aaa6642de9f052497f25d1f847ad2619a6418571f85e40438001fc2c3c282686f35a9d⟩ (by decide +kernel),
  checkedHints ⟨30297088596875, 11, 0x103b969ec4fb91b09b45d851459f04d4ed0dd671555559db49a9dc3fadbed67bce8127a4bddeeda7b309aa80d686e3ae3ed229025a942e22eceba422c6c7e1a4b0a0f6a748692f86dfb8b8bb5aab490b7a7c14925fc9747e121b436930002a7d0dced6df6b3dc75799aacc830ae3f0bc80870003f85868690d04d4ef3541d⟩ (by decide +kernel),
  checkedHints ⟨30297797035751, 7, 0xd5ff81ac4c3e5cc0d84d610001ec389baaf56f9⟩ (by decide +kernel),
  checkedHints ⟨30297851986838, 10, 0x15ae5ae93fa5606d6ae9b1eef87c5aab76e86c1b3d4f8f1ca7c0a8e2cfc29be88b325d485e638fc23dd8f2021d37d0000f4df78693f183ee8ebd5⟩ (by decide +kernel),
  checkedHints ⟨30297851988851, 11, 0xe7527c02e2edd1da0f6ddb006902ce31c8b5498ae97c59d129bd9c5b33f74b161e394f8151c59d13c3829ef68688b3245db4a0612ed6aba3b6ed874f47bb4df7324eb24c528f8c70307c178513325d4a6f6626a238e1798e3e0bc2f2021d37b28800da7c33c000fc178692c27bda1bf1e1d⟩ (by decide +kernel),
  checkedHints ⟨30297852004919, 12, 0x1000e8a4b0ee8ebd5e1d1df702e133478c621f2edf9355d1db76c3a7a3dda6fba8c57ea5b9967ec696f5b3d4fae772ff0e0a22f2401238f82d8dbb4f2021f0528800da7c33c000fc178693f161da1af5787679⟩ (by decide +kernel),
  checkedHints ⟨30297852004966, 11, 0x23bf007452587747477dc0b84c3e23dda6fb61da6f8f8b76f476d9ea7c288e380c197c0d8e2cf637844581171c70091c74ded8dbc80874dec00885b4717002a781fc349f8d0d3decf3fbd⟩ (by decide +kernel),
  checkedHints ⟨30297852004979, 12, 0x200525874fbbc3a3bee05c26163aa46e659f44d8d4dece2d99fba4a4b9dcbe89e1c1686b0e88b137d92290048e3a2705b1b03870561bc80874deca200369f0cf0003f05e144d2686b0efc787679⟩ (by decide +kernel),
  checkedHints ⟨30297852005078, 8, 0x5dab1c1d14981709b67a9f5cee5fe111601238f636f2021c000fe1a4fc679a1a7bd⟩ (by decide +kernel),
  checkedHints ⟨30297852019099, 9, 0x6946d49f45766e9e8f769bed140d5c289e49e40438001fc34961a1bfdb07d41d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank73 : List ProvedWord := [
  checkedHints ⟨30297866666935, 8, 0x1ece6ee3e49374a9737bfb5ab15a022fec1fdceb82cf2021c000fe149bc2fc686c0d⟩ (by decide +kernel),
  checkedHints ⟨30297866668859, 10, 0x1000bb5aae8edbb610992694b054a4018e936636c5f096863dc7d1412460fa2e0bc23b4934b7b84c84395e4043a4dc15da28800da7c33c000fc1526f0a2686c0da9d⟩ (by decide +kernel),
  checkedHints ⟨30297866668951, 9, 0x13ab0ad09d45fdceb94cf2021c000fe149bc2fc686c0d1ed⟩ (by decide +kernel),
  checkedHints ⟨30297868469141, 8, 0x21a5606d6aca23b3ae90a96c7e141ecefd8576e4ec79010e0007f0e8eb8df888ebd5⟩ (by decide +kernel),
  checkedHints ⟨30297868732819, 8, 0x21160545435a9f663f3ff3aaff06c523b3ae90a96c7e16141ea2914d5438586f2021c000fe144d0df8bd51ed⟩ (by decide +kernel),
  checkedHints ⟨30297868733243, 8, 0x100e10e1c1586ed3c8087c14a200369f0cf0003f05e144d0da9d⟩ (by decide +kernel),
  checkedHints ⟨30297868733299, 9, 0x88a0a4c0340b3915d129bd948eceba42a5b1f85870541e8070e0ac379010e9bd944006d3e19e0007e0bc289a1bf1a9d⟩ (by decide +kernel),
  checkedHints ⟨30298112035699, 11, 0xee4a3e0d6b112f5577bddf0eff7b293466ee5eac4fb91b8dda2ece104560bbab95a39fc9661f2e74ac0d9f58d5109ae93aa8ce05032c55f90e59a9499059f24a04c58afae5c6904ea8fba5c0074b965cce8694168e7b8e31f07e1f8c1751c7ea462d798e3f0909367ee901a059f85e40438001fc222d258686bd541da9d⟩ (by decide +kernel),
  checkedHints ⟨30298120162163, 10, 0x4038b667ee962c3c729f02a38b3a27868688b264060fc2c379d1fea80e898e438920269c0a139f14bfd2fe144d0df880de1d⟩ (by decide +kernel),
  checkedHints ⟨30323717836007, 9, 0x49b2e62e5eacdb63109d30c0a17fbbe6a98a40006d3e19e00078b5618149af769f5⟩ (by decide +kernel),
  checkedHints ⟨30323922748275, 11, 0x206fd27c6b5a7b55ddcf71bedcf8183d44c3da8df486b0d261b6dcef2b3df19ae5eacf6072f7c7a1cbd21a1bee0f637d8089f1eacf65d6520091c744d8d85124804203c23d134921afdb5d60fbfbd⟩ (by decide +kernel),
  checkedHints ⟨30325871087054, 7, 0x26f581e6816f7dcb5ce602107e638001e82c0bf3bdda7bd⟩ (by decide +kernel),
  checkedHints ⟨30325879643254, 9, 0x18e8e2eeeaddda6ef17600153c17b8bf70d743bce967ca40316ff182bf31ccfd14c6c678cc97000af31fbad1004b3e3380056694bf69e67e8448056a23e69fdd505dde93536d⟩ (by decide +kernel),
  checkedHints ⟨30331119633335, 6, 0x1079010fcda00d13385da0007b76f0f35⟩ (by decide +kernel),
  checkedHints ⟨30331171537847, 7, 0x1066bb370d36d0d117f1e34f9bcbe5da53db76cfef29524a992ea42f31c7e179010e0007f0d269b686f35⟩ (by decide +kernel),
  checkedHints ⟨30331171555943, 7, 0x8001238f82d8dbc80874def730001f82f0d2679a9d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank74 : List ProvedWord := [
  checkedHints ⟨30333213561703, 10, 0xa3446f8abf957f1735d606f6b62bb6a82b9eed88d814542c2f4eb4eacd3145b8b6c76161601e658e29c20003d8685c4a35aea4d5eaef5⟩ (by decide +kernel),
  checkedHints ⟨30333230875319, 9, 0x9ed185f75fc1ee36f776fdb6ce29274291ab33d88b02e3e2fd94bba8a60cd00153c0fc5fbdcc00078d5eeac2c294ebd5⟩ (by decide +kernel),
  checkedHints ⟨30339761505323, 8, 0x10a7c030a9592b4db0c6a92c227452585aa94f60d5c289e49e40438001fc34961a1bad679⟩ (by decide +kernel),
  checkedHints ⟨30340818174615, 9, 0x931d694b96b66f54a788ad417dffbd5813c0adb97f05a1a22c1e4043e0a0001f82f0d0df8b35d6d71d⟩ (by decide +kernel),
  checkedHints ⟨30340870879415, 10, 0x1015a84fc4b95ab71d87ddf1ceed7ac0a20d67ecd82fc613fce8d83e659f71e88bfa7cbe51001b4f8678001f82ff3f184a76f8de9d⟩ (by decide +kernel),
  checkedHints ⟨30341207174606, 5, 0x100841f98e9bd80110b68e2e0054f03d05e5d⟩ (by decide +kernel),
  checkedHints ⟨30348299011301, 7, 0x156e001acb4f2021df7de6dc681aaeadbb4d8d035006a0007b55df7de104eb5⟩ (by decide +kernel),
  checkedHints ⟨30348334616123, 8, 0x209d24f467bbdddcf639835f006ad5457eca7b0e10e1c1586ed3c8087c14a200369f0cf0003f05e144d0da9d⟩ (by decide +kernel),
  checkedHints ⟨30348450039975, 9, 0x4295abef8fb09cef8ad5fe685d17a3605cc4f9f2e81eaf27af87fd2be3ed6ac15afe445e442df000ae04d0297f0bc80870003f87f9a4fc67971d4ed⟩ (by decide +kernel),
  checkedHints ⟨30348487448245, 5, 0x206d3f33cfc600007bf33cf35⟩ (by decide +kernel),
  checkedHints ⟨30348531336119, 9, 0x1eac030b3d479df3041e8afdcb6c0363b3413ac2c2e1a082e00f0003c27587133d49abd5⟩ (by decide +kernel),
  checkedHints ⟨30348560636814, 11, 0x1073febbfd0275a7bd3742e05e1fe0b3aea66d6a4d90458d8c115f63cef60b5d435427412c353b89812f77bb69ed5760cda3560747bbfd80d1c277c7bc9d26440c5d69733a2e3e0e03175a5ca58384e8d5829b040b0d267400c7b8f3bd04cd71c2759b66225f99116338d585954be00065d69c1e402e68cbf69ef17cef449010ce04e7153d69e5124804203c23c6a84eb0826a779ab35⟩ (by decide +kernel),
  checkedHints ⟨30348622698215, 7, 0x10f4c1ccfc94e7f0521aa2cdcc0007e0a43679eed⟩ (by decide +kernel),
  checkedHints ⟨30348863098427, 9, 0x43629d44bd097d9fdf49e845c4bd1ad19eef7753b0098ff570fcf7d7f7d7fb21db54a982ea21cb7a949d59fdf00a431c6904ea8fcd3d10165ca431f07e122016887ba5e4043d9fda2933e0325c002bcc72de9c6f4d951d54ce0346d717e8afb1c00885b4717002a781e007a6ca852f03ecfefc2c333a07d⟩ (by decide +kernel),
  checkedHints ⟨30356855620533, 8, 0x21e6d2b551720bed6ac107a22f131cc4b4f2021f05e6d00003e5b705e18ebf171d⟩ (by decide +kernel),
  checkedHints ⟨30356891110855, 6, 0x456e8f913c8087c140003f05e104b35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank75 : List ProvedWord := [
  checkedHints ⟨30356941365974, 9, 0x201c363be7f605c26001c74dec02471dcfdb1b79010e9bd8001b4f8678001ee7ef0d25876c7679⟩ (by decide +kernel),
  checkedHints ⟨30356943930295, 5, 0x173f80000fc1686f35⟩ (by decide +kernel),
  checkedHints ⟨30356950006106, 8, 0x8d3db7df6dfa6418571f85b7d8f087ee33d3bc808705e80110b68e2e0054f03f8587877798ed⟩ (by decide +kernel),
  checkedHints ⟨30356953367479, 7, 0x401a7ac283dc4cd8cc2998bb457ee5b633418571c275a7a0000784eb4f58686f35⟩ (by decide +kernel),
  checkedHints ⟨30356953373582, 7, 0x4bcc7bfa0c2d3dc4c2df0cd4ef430ae384ea0ad3d1ea02107e6384e9efd133f4f93bd0003c275a7a82b0f35⟩ (by decide +kernel),
  checkedHints ⟨30356978116791, 9, 0x8d5c15f38bae327582fc60526b1f32cfc0a22c058f6d60b02ca200369f0cf0003f05a17e37cf8de9d⟩ (by decide +kernel),
  checkedHints ⟨30357022215623, 8, 0x151c007e5c1213aa3713603171c709da4fe932f93bd09d9449201080f08fc14137cb35⟩ (by decide +kernel),
  checkedHints ⟨30357192442772, 7, 0x434a84752e56ac3cbe5fa91556c741ee261449201080f08f96df888ebd5⟩ (by decide +kernel),
  checkedHints ⟨30357192444379, 7, 0x89107d8ff626ef98f300bab0c21a369eb3d9449201080f08f2ea891ed8ed⟩ (by decide +kernel),
  checkedHints ⟨30357192444731, 7, 0x82ae80e7225576b96e6337179927a33d3dfb73d8336b0c00885b4717002a781e5124804203c23d67a8955d0ed⟩ (by decide +kernel),
  checkedHints ⟨30357192444787, 8, 0x10cae0eeaae9758626e7b44e5be0e7227e2abb5cb73450548aab63b0dcf4bae264163dfb73d81756184346d3d67b2892402101e11e5d512abbf10ed⟩ (by decide +kernel),
  checkedHints ⟨30357192444827, 6, 0x20336b0c00885b4717002a781e5124804203c23d67a891ed⟩ (by decide +kernel),
  checkedHints ⟨30357217392986, 8, 0xe97184052c1c17ac3b8c059b3e4c70868da782f59b41335c72892402101e11ec25d787779⟩ (by decide +kernel),
  checkedHints ⟨30357217608631, 7, 0x2510c5cd4dd4c2d3d41ee265672dbe12f4f7eb4f60266b8e5124804203c23d867aaaef35⟩ (by decide +kernel),
  checkedHints ⟨30357217614734, 7, 0x73a2cf63ed4d17550fdd40969eb0e2604bd69ec018a610d1f23d26099ae39449201080f08f6104aaef35⟩ (by decide +kernel),
  checkedHints ⟨30357909810413, 9, 0x100cc071b12c2a2d8b5499aa4b0b0bc9610001ec2fce2605eedfdec75⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank76 : List ProvedWord := [
  checkedHints ⟨30357916543159, 10, 0x100bb43469f7477de77702cd1c1768afdcb483d5ea22e0b5b5ed16fd69b28800da7c33c57eeaafa8bb40003daaf82e8d5ebf1849f5⟩ (by decide +kernel),
  checkedHints ⟨30357917533421, 8, 0x1eae1f35af4397d6bd11dc6dceec3dba3e0001efbebf30288eaf5eed⟩ (by decide +kernel),
  checkedHints ⟨30357917699783, 7, 0x1e5f655520e30001f02935f8f76af5⟩ (by decide +kernel),
  checkedHints ⟨30357933687527, 5, 0x400003f058ebf1⟩ (by decide +kernel),
  checkedHints ⟨30357979972327, 11, 0x401a92ecb7eb5f14af27ff8c2457ee5b7a3b0a4925437ee9b6b5b02931d477dc0b84cb1d82b4da4d97560a22f13c90048e3e0b636f2021d37b28800da7c33c000fc178693f18eb3cd8ed0d⟩ (by decide +kernel),
  checkedHints ⟨30357981528983, 10, 0x694045baac1f68694a83ee955ab7aba52d749f6aa2bf653de8eca8c57c8b5498ae97c59cb7ad9ea7c78e53e0547167e1c144596fb25d4989a88e385e638f82f0bb4f2021f0528800da7c33c000fc178693f183ed0d71d⟩ (by decide +kernel),
  checkedHints ⟨30357981530995, 9, 0x94a3dfb4a19edcf7fbd80d2059c63916a9315d2f8b3a2537b38b667ee962c3c729f02a38b3a278705117324eb24c528f8c70307c178513325d4a6f6626a238e1798e3e0bc2f2021d37b28800da7c33c000fc178692c3f1e1d⟩ (by decide +kernel),
  checkedHints ⟨30357981545174, 10, 0x41df83a2923bee05c26d9ea7c288e380c197c0d8e2cf637844581171c70091c74ded8dbc80874dec00885b4717002a781fc349f8cf27bdb1d⟩ (by decide +kernel),
  checkedHints ⟨30357981546598, 11, 0x1e49d1efd278cf1ad37c46c63bfc3dcfbe7ff29402d7d5f184d2787cfec76ef98efc1d1491df702e136cf53e14471c060cbe06c7167b1bc222c08b8e38048e3a6f6c6de4043a6f600442da38b80153c0fe1a4fc6793dee9fbfbd⟩ (by decide +kernel),
  checkedHints ⟨30357981547063, 11, 0x6c65cfd2c7fefe9571dad59f5d8eaa2edf19edcf7fbd9f78b335515fb29ef4761d1491df702e13a8c57ea5b9967ec696f5b3d4fae772ff0e0a22f2401238f82d8dbb4f2021f0528800da7c33c000fc178693f19e686f0ebd5⟩ (by decide +kernel),
  checkedHints ⟨30357981547123, 10, 0x8149e1d1df702e13b1d523732cfa26c6a6f6716ccfdd2525cee5f44f0e0a22f24520091c744e0b636070e0ac379010e9bd944006d3e19e0007e0bc289a4fc787679⟩ (by decide +kernel),
  checkedHints ⟨30357981554822, 12, 0x280efbe0efd4a016beaf8c2693c3e7f4a7b1dbbe601d1493eef9fd1df702e132db62fa0f6da6aa2bf653dbb45462bf748511c701832f81b1c59ec6f088b022e38f636f2021de404396f400885b4717002a781fc349f8b0ed0d9e74fd71d⟩ (by decide +kernel),
  checkedHints ⟨30357998046067, 8, 0x43732cfa2537b17370e0a22c0e1c1586f2021d37b28800da7c33c000fc178513f1e1d⟩ (by decide +kernel),
  checkedHints ⟨30357998568167, 7, 0x1092a1bf6b5ba6d8d9c3e77520d238fc213af2021d37b0000fc178413f1d6d⟩ (by decide +kernel),
  checkedHints ⟨30358043501709, 10, 0x9f475be42f557d41c083617abdb3bf6fbed3b97be6d022539f7e58545de6bcee5f6145300299ea5b1c000f615f961817bb57ab0d⟩ (by decide +kernel),
  checkedHints ⟨30358043503751, 10, 0x9d433e9d83dfc6dceed7aeeaefa0052a377cc44a73e295165200a67a96c761c20003d85858149af76f4ef8d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank77 : List ProvedWord := [
  checkedHints ⟨30358047722951, 11, 0xa7527fe45b7be37c852667e05be72afaed06c13a1e4b3ff1a4f1fd4e667c03f2ff1a4e0b02a8dc4dc24d8aa930e0843f1b37c577de9b516cd0c521f1670ba859f0561622cecc63033e09d43ec570e738e0498935174738f828713cdf4e831a992cfc47ad3ca249008407847e0b49f8c0b7cc36af5⟩ (by decide +kernel),
  checkedHints ⟨30358049525198, 8, 0x4c9ef1bebb86da0d810bd61b0e6b67d1902107e63f4db68000f515053dee4eaf5eed⟩ (by decide +kernel),
  checkedHints ⟨30358049653959, 9, 0xad745686e92ab5b03b98ddd55e54054b63c0a718000f817e24d47b7bb66af8d⟩ (by decide +kernel),
  checkedHints ⟨30358049686758, 9, 0x16aeecc74f7cfefda041546c9ac56a051173980841f98e0007a0b02fc6f9eed3deaf5⟩ (by decide +kernel),
  checkedHints ⟨30358051620301, 8, 0x431f5dbe05371b73bbbab0690348e3a8b6d0001ea2bf253586af5eed⟩ (by decide +kernel),
  checkedHints ⟨30358051630535, 9, 0x44c9ef7d85ceeeead7ac0f7c3347bd6165b40007a8a537e24d7bb586f8d⟩ (by decide +kernel),
  checkedHints ⟨30358051693931, 7, 0x73bc075a75600001e89a17c6e4e94d⟩ (by decide +kernel),
  checkedHints ⟨30358051782887, 9, 0x44ebe39ddbf6fc6c3e37bf70dbf5d9e60f3be2bbef175c64eb05f8c0a4d63e659f81445fd5f51ccf82c0e675df4a200369f0cf0003f05817e37cf76af5⟩ (by decide +kernel),
  checkedHints ⟨30358051793079, 9, 0x8ad1e60f3be2bbef175c64eb05f8c0a4d63e659f81445fd5f51ccf82c0e675df4a200369f0cf0003f05817e37cf8de9d⟩ (by decide +kernel),
  checkedHints ⟨30358051794038, 8, 0x4e5f636e77623df8df663a7be7f6082a8d9358ad40a22e7301083f31c000f41605f8df27bd7ed⟩ (by decide +kernel),
  checkedHints ⟨30358051858611, 11, 0x106adbbbf83dceedfb7e365238bae327582fc60544b7764d7ebec4ccda1b9967fd7ab9b0581777a22c19b498c89dded0b66fd7bec302680c4db4f2a78105d11f82944006d3e19e0007e0bbbd44c0bf1be57aad5⟩ (by decide +kernel),
  checkedHints ⟨30358051892427, 8, 0x11886a8cc0cd00153c0f0003e8760544f76af5⟩ (by decide +kernel),
  checkedHints ⟨30358051892430, 7, 0x1027301083f31c000f416053deaf5eed⟩ (by decide +kernel),
  checkedHints ⟨30358051917253, 9, 0x11cf2bcbdfb3bdd5fb4ef8fbf13c6dffa5145d5200003df9817e24d586f76af5⟩ (by decide +kernel),
  checkedHints ⟨30358051947531, 10, 0x67398ff004d04b380e800ee36a2797b75600cd00153c0f0003e8751203be36851ed⟩ (by decide +kernel),
  checkedHints ⟨30358066335431, 9, 0x207b44d7e2c373bb51600576c2f57b527dcefdfc267c066800a9e078001f43bf126ac37c6b35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank78 : List ProvedWord := [
  checkedHints ⟨30358248917875, 10, 0x122a27f3a59f308cf6e7b55df0ed2a2ce6a43aaecce5bacf512dccea06a69ab37c968267ba836b638b3a24bac3688b4e818c396ecdac3f1f7b56dd5aaa7c66b2b7421cef69cb759ed25130db00e8f4984346d3fc7acdab3d93569a62f4f8d260e89812624d45d1ce39449201080f08fa4b09756e7e3fbd⟩ (by decide +kernel),
  checkedHints ⟨30358316191115, 8, 0x1018546e26ef9c4b04a7c38bacbe71f932892402101e11f4961a1479a5d⟩ (by decide +kernel),
  checkedHints ⟨30358382849486, 8, 0x807e5cf7adddc4da8dc76c668f8d54ce813e898ff530055534e0755597c47ad3ffa9ef479⟩ (by decide +kernel),
  checkedHints ⟨30358383102427, 8, 0x11a93a52d07e930dadddc4dc76ef9a740c61cb766d61f8fbdab6ead553e33595ba10e77b4e5bacf6928986d8336acf65d64d5a698bd3e34983a260498935174738e5124804203c23e92c3bbd6e479⟩ (by decide +kernel),
  checkedHints ⟨30358383135091, 11, 0x2521a7d3a14b41ff8d261b58feb7771377ce3b74a32b5cbff144d8606571c7a4c00cd11fe3df8b36acf65d60d49d576672dd1222c18c396ec3e916dd421cef69cb7a4a27e30db06a69ab37c968267ba836b638b3a244593569a62f4f8d260e89812624d45d1ce39449201080f08fa4b0fc5b9ddefef479⟩ (by decide +kernel),
  checkedHints ⟨30358383135122, 10, 0x34af9f1e86dfd2aeddad59f5bd5d21a7d3a14b41ff8d261b5bbb89b8eddf34a8b39a90eabb3396eb3d4488b4e818c396ecdac3f1f7b56dd5aaa7c66b2b7421cef69cb759ed2513f186d8336acf60d4d3566f92d04cf7506d6c716744eef4458d273ead0105d11fe3d66d59ec9ab4d317a7c6930744c093126a2e8e71ca249008407847d258777bf16e47971d⟩ (by decide +kernel),
  checkedHints ⟨30846662743719, 8, 0x4a536518f23aed21f8a5647649569d82d9532f6b8d9482475fba63b66830ae3c8e80007c8eb094d61b55485⟩ (by decide +kernel),
  checkedHints ⟨30980443661020, 9, 0x206c41a94a7eaefbf7ece7f8667d7ede1d99b7eb1fa419067e6eae97627482926f50448056a23e69fc2fcbf6a4e8ef479⟩ (by decide +kernel),
  checkedHints ⟨31003643703662, 11, 0x305882dbd64b4042da93b0509cedfe9682c604a76b246aef5ee466ce77098086dcbff9a85e25f04b261a98ee8b25d8af86be02bd9eeef5f2ec018ac98f9d8940c67f690405a067ea525922eaa67c9000739c7e8ed1d84ba80054f6161ec6ae1acba9a902e3a7564c0ba4a901457167d8e5124804203c23d3ab09750498ea76d55⟩ (by decide +kernel),
  checkedHints ⟨31018995877655, 11, 0xef7e57e17e4cc0c985f723755611730ef6cc8c3fd4b4801a38ec9e1cea537b7de952f806d3f877b6f2021c000fe1ceac249f2afbd5e485⟩ (by decide +kernel),
  checkedHints ⟨31023424013239, 11, 0x402770dd6a1bb0eb2ab11b000ece32df4564d4dc8d84d8426063e65173d968943273bf030728fa2b0c0c4c1d215f59f459f1aa99d027d131fea600aaa69c0eaab2f88f5a7b4d64f9585d5e5b9⟩ (by decide +kernel),
  checkedHints ⟨31031232630331, 6, 0x9432df2e8f370f73536f50d5c2c980131c87acd95255284e7cb90003f4afc28945d⟩ (by decide +kernel),
  checkedHints ⟨31039853167543, 6, 0x1006a0003d8606c2e88d⟩ (by decide +kernel),
  checkedHints ⟨31113504364167, 7, 0x9f56aec8df958018571fdb68fd00003fbafb6b0eaed55⟩ (by decide +kernel),
  checkedHints ⟨31121944348359, 8, 0x12bb9aa80d627dd0d9b41e570fb06d814b328615c769a0001e93587cac0d59d49d⟩ (by decide +kernel),
  checkedHints ⟨31155857917223, 6, 0xfd72b7c3ceee506c1624c152d8ff5506d55fac7d6ee40003fead5541bf1⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank79 : List ProvedWord := [
  checkedHints ⟨31155922928401, 7, 0x64b3165511b44d55f2ab30ee6aafc9552a430f9dcc8d8d4f2021c000fe144d55d5e955⟩ (by decide +kernel),
  checkedHints ⟨31156258080615, 9, 0x10bff00e6d680d67f2a0981a837db745a8f81b80e191bf2b8ccf2021c000fe1049f303407506d35⟩ (by decide +kernel),
  checkedHints ⟨31157986462997, 7, 0x42bae7f6aa2eeaaeefd177e5d454ddc4d8c9ba92d32cba3803471d45e139ad9f465e4043a8a0599638001ea2f0925ba9b5⟩ (by decide +kernel),
  checkedHints ⟨31170096247243, 11, 0x1ea2bfbe7bf1ef92fbf829efd006b7fb6eb7876abb66af30171cafe96fb3df62d609813857d6385c31519fc2a00c7c1cd28125e951652016eaad2e3480cd525c18b5c718f83f4d89d4bfb38ce6ffb44cbd3015c871f300054f86795fd2df67bec5ac012f4d9320c67c8f54b5113479deaefb8d2353bde9b12401b3cb380170b4f9deaefb77fa01954e5da23260422679cb825e698f82354ce159c1cce95be15d639f1aa99d027d131fea600aaa69c0eaab2f88f5a7f4dc16275127bd01d⟩ (by decide +kernel),
  checkedHints ⟨31172235342283, 11, 0xe2f92fbef9e2fbf75b03df0ed5777bd83c84be32026390e16600369f0cf2bfa5becf7d8b59a52b7f9ac4a064899d29032a9cbb4464c0844cf39704a6949871f03d2f6971631e7125046ad2f4ce8d0c8f388e0e7f99d2b7c2bac70dba9f9a5b379d187d3f9d7a5eb34cea726cf9251a60fe74e5ff4bcd3f49242e743fa9a19cdcc920054bca9eb4f38bfa6c4eef5a5d01d⟩ (by decide +kernel),
  checkedHints ⟨31179363779035, 9, 0x213980a200369f0cf0003e27512dd6da88d65d⟩ (by decide +kernel),
  checkedHints ⟨31183785561549, 7, 0x815c9b5966030ae38001ec2fca8d41b7bd⟩ (by decide +kernel),
  checkedHints ⟨31207462018284, 7, 0x12a77fd91f016a123bc3fcdea79010f23a0001f23bc333a09f6d⟩ (by decide +kernel),
  checkedHints ⟨31214239240220, 8, 0x27d70af9b591755bc1b12bd6f86555c9aed73397ca249008407847ab536b8d7eab35⟩ (by decide +kernel),
  checkedHints ⟨31216819508967, 8, 0x276f9b991bf2bdabf6801ad51efdb60c25d618571c000f6121aabaf3adcd55⟩ (by decide +kernel),
  checkedHints ⟨31218722817851, 9, 0x10044d95b8d8183d2f6c362e00369f257dedfb40001ea57cea8976abcef5⟩ (by decide +kernel),
  checkedHints ⟨31220416020535, 8, 0x431ad4d9f36e800a96c76ad6e47902b96e60001efda6d479f8e3519d⟩ (by decide +kernel),
  checkedHints ⟨31220961829596, 9, 0x81b106a529fabbefdfb39fe17ed99f767666dfac1f9d9da8f607d8d4b5236f0f77dbbdf620ee6fa2f697627482926f50448056a23e69fc2fcbf6a4e8ef479⟩ (by decide +kernel),
  checkedHints ⟨31224460215015, 7, 0x9f512cf97ed74bbff5aed73954020ba23ed74ca800adecb70003ed75e74daed5⟩ (by decide +kernel),
  checkedHints ⟨31224527061811, 8, 0x165f038fa06d22597babd2abcd6c9938cafe5511b44ccbe52a797c8c1a65397ee7e00f179cf60007b2f513abd2abf1⟩ (by decide +kernel),
  checkedHints ⟨31224533484999, 6, 0x589a57dd24e6452e164cf397385b5e4043ecf40003f67bc2c209⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank80 : List ProvedWord := [
  checkedHints ⟨31224566910068, 7, 0x19ab8b6ad389caf8649d3f38986b9caa054b63b0e4d949e40438001fc2c29d506b95⟩ (by decide +kernel),
  checkedHints ⟨31224594437420, 7, 0x28bf195506c46c01a3a0b5bec932bbd8d94f965ba2fb026814bc000ffe626a0afc9b5⟩ (by decide +kernel),
  checkedHints ⟨31224626300683, 8, 0x12cb69572b81b46d6580491838001e8971a534853e579⟩ (by decide +kernel),
  checkedHints ⟨31224634148387, 7, 0x488ee646eaac69149e40438001fc2c209214f9⟩ (by decide +kernel),
  checkedHints ⟨31224660756070, 7, 0x43b991bdab1ea4cc48ea0bfcdeac6833f4000f91d415e7606d55⟩ (by decide +kernel),
  checkedHints ⟨31224969496295, 9, 0x2123ab906d0dda0d9b5834a64520c2b8fa2f0a043ef2021da680007b4de161049f2bc875⟩ (by decide +kernel),
  checkedHints ⟨31225107580711, 9, 0x8a5f3a5aac4d809f81b970f836ffd8809a87fe830a8ec4d8a982930297b0e768615c70003d85477ea88d3e579⟩ (by decide +kernel),
  checkedHints ⟨31225170499126, 6, 0x5da8e767c16b85a92a0b3f74854b63f0b0cc830ae3f0bc80870003f85853ad55⟩ (by decide +kernel),
  checkedHints ⟨31226768024939, 7, 0x20ed6d77136fd600d40007b0bb53e4858ed⟩ (by decide +kernel),
  checkedHints ⟨31227103630183, 9, 0x1b484fbf1369bbb5db758065406b38001fa2b254756775743abf5⟩ (by decide +kernel),
  checkedHints ⟨31227177027427, 7, 0x1000a96c7448d40007a27e34d48559d⟩ (by decide +kernel),
  checkedHints ⟨31227178534715, 7, 0x965913b5fdcbb5f92a00007a25da90bbd579⟩ (by decide +kernel),
  checkedHints ⟨31247018230711, 6, 0x80350001ec3f5446e35⟩ (by decide +kernel),
  checkedHints ⟨31250910811879, 6, 0x151f1ed035aa3d8615c70003d87db6aadf5⟩ (by decide +kernel),
  checkedHints ⟨31250927605299, 9, 0x810f32f706e45db5815db6569d00c7364e7d8487618571c000f61fe5c6bef679b1d⟩ (by decide +kernel),
  checkedHints ⟨31251026600668, 9, 0xa8f83620d4a570fd5dcfca4654596e4941667de1d7ed7eb024f0ed47b03ec41bdf7df9baba5d827482926f50448056a23e69fc2fca4ebf68ef479⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank81 : List ProvedWord := [
  checkedHints ⟨31251177150183, 7, 0x102f308bd91a8345b41760035aa3d8448056a23e69eabb55506f8d⟩ (by decide +kernel),
  checkedHints ⟨31252873433959, 9, 0x89de13bcdd6b909f61bbbeb21b0052c1d9b5930d939f49b0d606b38001e93547585675fa875b1d⟩ (by decide +kernel),
  checkedHints ⟨31253090802925, 8, 0x82953bfeda77abb0101fbe27523a098615c743f60001f23ac2fcf0b7bd65d⟩ (by decide +kernel),
  checkedHints ⟨31254759121564, 9, 0x5fa2eb477be1d8466b382f9733224b3f2f320bdcc8d8927e666c220003d057e47919de9da5dd9d⟩ (by decide +kernel),
  checkedHints ⟨31254759509703, 10, 0x805d56e787646d1767cc1ea6bf757676abbb4d05da595d2793e19f49b1e7fe85c150f37d3a0003c79f8d3541bed579e1d19d⟩ (by decide +kernel),
  checkedHints ⟨31254775238343, 10, 0x8536baa8bbb3b55d8ce4dbe0dca2ee46cf980cd37393600007fb541bf1a6b8d467579e1d⟩ (by decide +kernel),
  checkedHints ⟨31254775759591, 8, 0x4dafadbaec002a5b1dab5b900003dfb4dafc69a8cee35⟩ (by decide +kernel),
  checkedHints ⟨31254784697052, 11, 0x793a57c387ccd17233ba552af0df4ec22ebab13ee46cf98cee67e0d8835294fd5df7efd9cff0ccfafdbc3b336fd6e7fb3abadd9df0ec419f9baba5d89d20bc3d927d99ea08900ad447cd3f86fb5f97ed1de8f3b5579⟩ (by decide +kernel),
  checkedHints ⟨31258834243015, 8, 0x9e70002c7049f536bedbd36095b4aaf32333c80870003f841353a7d4dab35⟩ (by decide +kernel),
  checkedHints ⟨31258963875559, 7, 0x498d05830ae3f7500da78b58001fdd586faed5⟩ (by decide +kernel),
  checkedHints ⟨31259014223419, 8, 0x2fbfd55f2db7f3237b560f3b83722edad3a87d9a0c2b8f13a0001f13ac2f3b3cd55b1d⟩ (by decide +kernel),
  checkedHints ⟨31259014223475, 8, 0x2fbfbe6f81dcff3237b5652679dc1b9176d6f942df4cc48efcf7f98615c70c2b8f23b8d067e8001f23ac2f3b3cd55b1d⟩ (by decide +kernel),
  checkedHints ⟨31259315884903, 10, 0x194c5660a40526052f49a3572d0001e93547585faaced8e875⟩ (by decide +kernel),
  checkedHints ⟨31259332380391, 10, 0x1608ff7da700d34df290615c7d168fd019a002a781e0007f7549ac27c87521579⟩ (by decide +kernel),
  checkedHints ⟨31259332970151, 8, 0x3e5af77d6330c8d84d8c49570fb06dc1493f5f5d10eed93f1a7f57eb9caa1bb69c520c2b8fa280007a4d61faa83606f95⟩ (by decide +kernel),
  checkedHints ⟨31259391248227, 8, 0x10028800da7c33c000f21d44aced35b1d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank82 : List ProvedWord := [
  checkedHints ⟨31259399100135, 8, 0x108ff9a734e290615c7d168fd00003fbaa4d61f2b03485⟩ (by decide +kernel),
  checkedHints ⟨31259450558267, 9, 0x88e0ae437683639646aa3713600615c70003d851adb55e5fa88db1d⟩ (by decide +kernel),
  checkedHints ⟨31259450803558, 9, 0x31336be0ed28d11be567cc0a8870b520152d8ea3785841a830ae3c4de1088000f41546b0a7536b55579⟩ (by decide +kernel),
  checkedHints ⟨31259456755357, 8, 0xbf410ffd66b77a8bed46c696cfeef4930259c21d002a7843b9da51001b4f8678001e43bbbd7e5faa0d⟩ (by decide +kernel),
  checkedHints ⟨31259524876091, 8, 0x2bdc73db0f657cca98fb2165961c6d3a0000f44ff28d4a6c0db1d⟩ (by decide +kernel),
  checkedHints ⟨31259530106599, 7, 0x13da0048d6ef76a3d955320c2b8fc2f2021c000fe16104fb6d55⟩ (by decide +kernel),
  checkedHints ⟨31259537448173, 6, 0x1def19201a5d1ce39449201080f08f0481f485⟩ (by decide +kernel),
  checkedHints ⟨31276710627127, 7, 0x487cb3e149ea79010e13a105c01e000784ef0b09f2fbd⟩ (by decide +kernel),
  checkedHints ⟨31276710627175, 8, 0x105797c869fba1b553e43dc5eb2f632b8cc249949e4043a6f6105c01e000784ef0b0824a6f95⟩ (by decide +kernel),
  checkedHints ⟨31282934010727, 12, 0x10d1a97f5722555acaec3762361d735a2fe480aa93eeab6b3b46b18cb202aea2df06b253778bbb5dbf59952c4fcc72fe650307d14d28426063e65173d968943273bf030728fa2e0d64e53002c7d6739a163e8b22e730214b38258e5f42967fcd0023959c1339571e7115ba15f59cf8d54ce813e898ff530055534e0755597c47ad3f45c1ac2dd55ac2ed75⟩ (by decide +kernel),
  checkedHints ⟨31285038853575, 7, 0x6aaca8052aee952e5c76e57f5dfde0a7dc900d2e8e71feb42892402101e11eeba091de9f5⟩ (by decide +kernel),
  checkedHints ⟨31293193981383, 8, 0x10011b3e6d4fa80ea8b02333c80870003f84127d6a74dab35⟩ (by decide +kernel),
  checkedHints ⟨31293252962779, 8, 0x13632bfd5d95446c3cd2d0b68070b099592aa542919fd64c79010e0007f099fd61d5e955⟩ (by decide +kernel),
  checkedHints ⟨31293252963559, 6, 0x10ee426f6ada45279010e0007f0b0824f9⟩ (by decide +kernel),
  checkedHints ⟨31293280634631, 9, 0x70baab194b2f9a55cac61e32a00001efd6aab0e90b0358688d⟩ (by decide +kernel),
  checkedHints ⟨31293305573559, 7, 0x219d3f532a9b5d4864116363b25fa8327176171ae38001ec97ebcd6bad55⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank83 : List ProvedWord := [
  checkedHints ⟨31293326494951, 5, 0x20a8ccf2021c000fe1049b5⟩ (by decide +kernel),
  checkedHints ⟨31293326495175, 8, 0x20a24c08d9feeaa2c93466eea49bd2a5f00da7f08b5bc80870003f87ba8259a9b5⟩ (by decide +kernel),
  checkedHints ⟨31293336848185, 7, 0x911dcc8dd5586461fea5a400d1c764f0949e40438001fc2c249214f9⟩ (by decide +kernel),
  checkedHints ⟨31293339993379, 8, 0x273e188184a6d5521527dc4d9658ca9ed59652a6564ade62cb0af4e7b06a0003d85c694d3e4858ed⟩ (by decide +kernel),
  checkedHints ⟨31293353626483, 7, 0x42da2ababdd17a3729cabedbf8a4f2021c000fe161d5e9554ed⟩ (by decide +kernel),
  checkedHints ⟨31293361882657, 8, 0x1def0224caef7832b254858430f91fa02248fdee646c690d4f2021c000fe1448248fdaababd⟩ (by decide +kernel),
  checkedHints ⟨31293361882990, 6, 0x1aac557673c80870003f86aa8278fd⟩ (by decide +kernel),
  checkedHints ⟨31293361884355, 8, 0x11ea046cff75d5ea8b66b16c34bba926523a8abfa2d6f2021c000fe1eea8904eaf679⟩ (by decide +kernel),
  checkedHints ⟨31293363062583, 5, 0x100a96c70003fe355485⟩ (by decide +kernel),
  checkedHints ⟨31293363062631, 5, 0x100a96c70003fe355485⟩ (by decide +kernel),
  checkedHints ⟨31293373945575, 6, 0x845e25f091df9eff366830ae3c8e80007c8eb0bced55⟩ (by decide +kernel),
  checkedHints ⟨31293373961843, 7, 0x136b0998f9eff30c2b8e0007b0bced5521679⟩ (by decide +kernel),
  checkedHints ⟨31293380773603, 6, 0x401a8000f4490b3ced5⟩ (by decide +kernel),
  checkedHints ⟨31293697032759, 7, 0x40aaecb33f954098e226f6acb7e10dd1e40438001fc21bbf57cac0d⟩ (by decide +kernel),
  checkedHints ⟨31293697296103, 9, 0x81e58daaf3edad37a2c023379536a03abc9267d00f2021c000fe101d36be557904d35⟩ (by decide +kernel),
  checkedHints ⟨31293697361127, 8, 0x415a58adf3d346679010e0007f0824f95e69a875⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank84 : List ProvedWord := [
  checkedHints ⟨31293697361523, 8, 0x1000e161bc80870003f85127c87521579⟩ (by decide +kernel),
  checkedHints ⟨31293697361635, 10, 0x201b9bca875c6a0dad37a2d883b01541c2c379010e0007f0a24127c8755e75ad35⟩ (by decide +kernel),
  checkedHints ⟨31293739501365, 8, 0x7e3796c5ef0c1fba5b4b3e7ce2f487a3ddb2f65b41c3a2b0c8df958d2ca893c2c303b3a63f5315d15df9a00d1c7d17840192e0015e6381ace0007e8bc249649f2fbd⟩ (by decide +kernel),
  checkedHints ⟨31293739566007, 9, 0xe491be15ce550dd88d955a1149896b67dfbb8bd3e487a3ddb2f6d386965449e1618f5752003471da6f0a043ef2021da680007b4de124b24f97de875⟩ (by decide +kernel),
  checkedHints ⟨31293805845559, 11, 0x865705739548546a1bb41b36b49fad7e13342f45ed09ea4fb46b02e18ca5ac302129d5131d6aecc0516f65bfe5d4564e2ef080c1cd28b9ecb44a1939df8183947c1ac980b1d45c8b3e35533a04fa263fd4c01554d381d5565f11eb4fc1ac2fd586b4ed75⟩ (by decide +kernel),
  checkedHints ⟨31293814164759, 11, 0x146c145ccd5177e5d4569f713693edfaf071541b47996394f54587268a2600e38352ed5cc00d133835bcc5dba3d3e35533a04fa263fd4c01554d381d5565f11eb4f29ee0d61add75ad75⟩ (by decide +kernel),
  checkedHints ⟨31293873215027, 8, 0x8726d5ea8bc1b916192ea432583803471d87866418571f85e40438001fc2c2492167961d⟩ (by decide +kernel),
  checkedHints ⟨31293873719143, 8, 0x58810b17a3ddb2f66461fea5a400d1c764f0949e40438001fc2c24929a7cb0d⟩ (by decide +kernel),
  checkedHints ⟨31293873719150, 9, 0x2c71fbe0798e16191bf2b3e659cc7da5f1893c2c9d48a82cfdd2152d8fc249325d4803471f85e40438001fc2494eac35557959d⟩ (by decide +kernel),
  checkedHints ⟨31293880551227, 9, 0x1569782afae710f717a3ddbef653622c8fc0d0085c3e855114428bda13d46bd2cc5f0426181a654324a55790113034cac95e913569a62f4f8d260ec33e35533a04fa263fd4c01554d381d5565f11eb4f44af242b8d61d⟩ (by decide +kernel),
  checkedHints ⟨31293889971751, 8, 0x84982aa6418571f85e40438001fc2c2093e407579⟩ (by decide +kernel),
  checkedHints ⟨31293897311781, 8, 0x137bd256aa0dbe6575774d557eab6e6c900d2e8e71ca249008407847824f95e407485⟩ (by decide +kernel),
  checkedHints ⟨31295286236007, 9, 0x40caa2375d606b546a08d7b991b0ca80d670003f4564a3565d3e43abf5⟩ (by decide +kernel),
  checkedHints ⟨31295286764843, 11, 0x212f4ffef9c98ce885ee5790eaed466cf98001d4855e5daa8bc1b49f828b4be018571c000f6125d6eabc90aed43adb539d⟩ (by decide +kernel),
  checkedHints ⟨31295291198877, 8, 0x5089405bb919b09bdaa8bbaabbbf45df97515377136326ea4b4cb2e8e00d1c751784e6b67d1979010ea2816658e0007a8bc2496ea7c9b5⟩ (by decide +kernel),
  checkedHints ⟨31295294525805, 9, 0x1ca800ee466c0691c746a0001e8d5f919dd6b4d5ba875⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank85 : List ProvedWord := [
  checkedHints ⟨31295359633195, 8, 0x42cafddf91b4d4e7b61dbe7fdccb4d65ad52a35b32eeff006a0003d134d4f976a42ef5⟩ (by decide +kernel),
  checkedHints ⟨31295420392811, 9, 0x149f80330fd51a90b55545e0d8ce19d25597600350001ec2fd5dad55aea42db5⟩ (by decide +kernel),
  checkedHints ⟨31295425285533, 8, 0x26d545dd55ddfa2efcba8a9bb69f71360c9ba92d32cba3803471d45e139ad9f465e4043a8a0599638001ea2f0927e75ba9b5⟩ (by decide +kernel),
  checkedHints ⟨31295425289373, 10, 0xe2f19299126450bfdb4fb4dde2ec0bb4a7b96b1eaea40e8e0b5916316068e3803471c5aa8bc3398058e4985af0a8b038c05779010e2d4000da7c33c000f16bc322927e75ba9b5⟩ (by decide +kernel),
  checkedHints ⟨31295425420317, 7, 0x1c5e3253224c8a9bbc5d99245fea40068e3a8bc2899e40438001fc322925ba9b5⟩ (by decide +kernel),
  checkedHints ⟨31295428249403, 11, 0x200c3aed6aa9aed06c46c2f36f546a33723755603f5b6a73d94db0ec00855e51aa8bc1b00612157949f713622b7349500003d12ed4855e5fadb5dea7cd75⟩ (by decide +kernel),
  checkedHints ⟨31295428575579, 10, 0xd967ec05708dee6da8cdd55a4fc0165bdaed27dc4db7586266146b83600007a251adb57eb5d5974f9⟩ (by decide +kernel),
  checkedHints ⟨31295485404523, 9, 0x414af17eaa99fdb5da4fb89b7eb011ad9593f2559760000c7b8e152d8e000798d64bb5aaa42f8d8ed⟩ (by decide +kernel),
  checkedHints ⟨31295818912615, 12, 0x8068d957178cab5ceb561d3aa1bb11b0eb022e52a8d492acbb69deaee4745f36d17f17a3ddef598ec269931369bbb5da4fbc5dbf5b1397cca9627e6397f328183e8a694213031f328b9ecb44a1939df8183947d1706b272980163eb39cd0b1f4591739810a59c12c72fa14b3fe68011cace099cab8f388add0aface7c6aa67409f44c7fa9802aa9a703aaacbe23d69fa2e0d6146add58775ad75⟩ (by decide +kernel),
  checkedHints ⟨31295828067783, 11, 0x815c9d50dd88d9b58759b1b5a1cad2093c2dd426c1f344a15f3ccbf0f6ba3fe69cd0257456face49e16ebe553bb69b5695b81937525a6597470068e3a8bc2735b3e8cbc80875140b32c70003d45e124ace9f2dd69aa0d⟩ (by decide +kernel),
  checkedHints ⟨31371411068647, 7, 0x12f31e55ab7c6c0aed0c1586fc7cac0a96c759ddbfdd013be0001f82b0df8d5505d⟩ (by decide +kernel),
  checkedHints ⟨31385264332005, 14, 0x102edbf5753f7b59f57e19afc26dd7d95fd70dffff6c6582dec4bc33deada1f7aa6137ffcad1764300eff0eff1af4009cbf0df8f66f9af4139db43b2eb1ead2aad79501259dd2a9541b624ad7d56bc900d2e8e71d6742bb55aca249008407847ace8278690d21577bc2ed586d⟩ (by decide +kernel),
  checkedHints ⟨31387810798689, 6, 0x52573e0d464724c132b7f13435a4bd08b86b422402b511f34fbaddf981d⟩ (by decide +kernel),
  checkedHints ⟨31392065194135, 7, 0xdf416bd04b5f38dbed66571f5056f3363a6ae7abbdaae4000fcabdf3357c6f0d⟩ (by decide +kernel),
  checkedHints ⟨31422229257453, 8, 0x8018d57770a6fce81fd7e71762d81a0bb547d8002d3e477a7a0001f13a537e75f98ed⟩ (by decide +kernel),
  checkedHints ⟨31424175801795, 6, 0x1ca852a350a564acd5892be54580a5bc4d8923070003d137cdb565d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank86 : List ProvedWord := [
  checkedHints ⟨31457563321707, 10, 0x7fb927e00eb4a6a4fb3ab54ca3915e5f1a851ac34e8000f51a89f1a536aae4edb501d⟩ (by decide +kernel),
  checkedHints ⟨31487284413367, 8, 0x1082ce837836d7f3da1a36037f253795d160615c70003d87ca80a93abc875⟩ (by decide +kernel),
  checkedHints ⟨31489104364307, 9, 0x1a186b2af80aa912fd547685876730a8eccd80001e8951d7eb6d446c0d85d⟩ (by decide +kernel),
  checkedHints ⟨31489444416413, 12, 0x335c00e3402aeeaddc6d734ba6bb0dd88d95581a5a0f9ace198cb8d2dc0501a53a336136158c6dd9ee977ed68405559f735b71b6684a8042b8c7ccb8d62620b8d6742bb080d0112eb982acd6c06c1335c72892402101e11ec2e340529df2adce35a9d⟩ (by decide +kernel),
  checkedHints ⟨31495119571345, 9, 0x489c954fadeaf86c08fd99b89bfab01ae061ae72a935d9aeb46a0000fe15848fd2ab3563b579⟩ (by decide +kernel),
  checkedHints ⟨31503706228960, 9, 0x15895657d5927af0c15657de23f7fc8fedef0d2293c80870003f85841353bbc9f581d⟩ (by decide +kernel),
  checkedHints ⟨31503877538743, 9, 0x8d3b07819aae446c6a0000fe1585b9be405de579⟩ (by decide +kernel),
  checkedHints ⟨31508659246823, 7, 0x2169830ae3faf6d306338001b4f8678001f3bdd84a6ed5⟩ (by decide +kernel),
  checkedHints ⟨31529637121565, 9, 0x607b24bd0022ec0eaf3b3a3cd2e9260275a55469727d604d22f6eae97600001fb3a8ba3cfb581d5e5f9⟩ (by decide +kernel),
  checkedHints ⟨31529649472439, 13, 0x105ebeb5fb6a6f79c8d809d70dbab6ad80e70e5b8898d8edcf0dc1daf41c36b9a22a5750b3af2dcf0afda3c88b2fa1e8b94aabce5aca803e9f29117adc837222f71b6eac12493304c74cc195bb96e8439ded396f83b5c9d9d29a67c0223f69f83b2892402101e11fc2b72fdb7cf0df8e3519d⟩ (by decide +kernel),
  checkedHints ⟨31529653404341, 8, 0x2003e772faf2dcb568f222caa2e7d2af0d9d5c85d5c80007bf6b723caf3f119d⟩ (by decide +kernel),
  checkedHints ⟨31529653633975, 8, 0x1de4abe1d5e56fef2bc826ff70dde6b9c6e00a96c76adde5796e4792ba91973e95786f2a9690bab90000fbaadcef2bcdf3f1⟩ (by decide +kernel),
  checkedHints ⟨31529653635989, 9, 0x21bd4d52e4faf86c03739b96ad1e726cbadd5dd5ded5720007b73ed779be7e38d579⟩ (by decide +kernel),
  checkedHints ⟨31529653635995, 10, 0x10ca8b99aa7d7c37b9e1567d77b3bdb7a78d65ccdcff800353737cd2eef2c981d5ded5720007b723cef34ba89c6acd579⟩ (by decide +kernel),
  checkedHints ⟨31529653666717, 8, 0x80198eaef6ab90003db91e57985da5d19d⟩ (by decide +kernel),
  checkedHints ⟨31549030861723, 7, 0x103b079769689230719a1dc8001e335121d7dae35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank87 : List ProvedWord := [
  checkedHints ⟨31561716295019, 12, 0x44559611715f76b556e7bbd545d0b81f1d6bafbf774ffb29b61d800d55543a8ef5dad2f6c31fb655aeb41b0eb03dfee466eaacb3fe0a200369f0cf0003db7aed5fa8ef4e743aa277adb5⟩ (by decide +kernel),
  checkedHints ⟨31562782164779, 8, 0x9f49dd3c57b1431361ca7bcff0064c4d8d40007b0bf5b6bbcef5c9d⟩ (by decide +kernel),
  checkedHints ⟨31564065434446, 7, 0x41132c6000af31c0841f98f83a105c01e0007e0ea0b4d779⟩ (by decide +kernel),
  checkedHints ⟨31564098571165, 6, 0x83dbdaae5b980d238ef3d0000f1eafc95585d⟩ (by decide +kernel),
  checkedHints ⟨31565886496999, 8, 0x81cf5d6c0f63bd80eef3653e5f0313031ee39b4b1a67c53f4000f35eec2029cedef579⟩ (by decide +kernel),
  checkedHints ⟨31565886497005, 12, 0xad273f5765406078cec4af7bf09f7fe07753839dfffdf7e6eb607b1dec076a7f1dc8cdd4d8cef2a06a0172e29fab18690318b2fee5ee300c7b8f838189818f71c275733a5b37c05cbd338001b4fecde105c01ea7ee6d2c699f14fd0003cd7b84eb09240539dbde875⟩ (by decide +kernel),
  checkedHints ⟨31565890920667, 7, 0xacf962b3df0058fc273a89a16b5007fdc3dc8cd852e161bc808759ecda58d33e29fa00079af7e1449ceb35⟩ (by decide +kernel),
  checkedHints ⟨31565890922653, 7, 0x13eb5726bb0eb03cc73bf5685c16bebb919b1e40438001fc37c9ceb3581d⟩ (by decide +kernel),
  checkedHints ⟨31565959277390, 10, 0x102adb5ded655bdfb95d9445ced6d7983cab370d8cc5b8005798e9bd8417007bafec00885b4717002a781e13a829f52ab4d77985d⟩ (by decide +kernel),
  checkedHints ⟨31576848160951, 8, 0x9fd1dbffdb937cd600129799d7f9803c5f9d600078f579d8ed29bf1⟩ (by decide +kernel),
  checkedHints ⟨31576948542219, 8, 0x815cb732ab34b6f3a369376d0d559b2a4aa509cf9720007e95d128bb4d43acd5⟩ (by decide +kernel),
  checkedHints ⟨31623014194571, 9, 0x101a8a5a5f52d19bf2fa26a2dd1343b93edf36eb1aee6ff6700153d130d635743b024bd2a2ca402dd55a5c69019aa4b8316b8e31f073e35533a04fa263fd4c01554d381d5565f11eb4f4490dc9d8ed⟩ (by decide +kernel),
  checkedHints ⟨31623874216039, 7, 0x297fc1dcfc6a6cf9812bb82e8ba6b09ea9054b63e0b2bb6d00007e0b2bbf101779⟩ (by decide +kernel),
  checkedHints ⟨31630514193644, 7, 0xaa79265834976bfdace8fe179857413dc8cd8d272a4980d05daf2021c000fe1f9d15d04d55⟩ (by decide +kernel),
  checkedHints ⟨31632480945565, 8, 0x44a6cf829512b9abcdfdf5573698ca9f9ae72ae1791f02e026814bc000f1eb135f941b0babbd⟩ (by decide +kernel),
  checkedHints ⟨31636923877575, 7, 0x430b77504a099ed708b582324c6163f0f75249268cddd4937a54be01b4fe116b79010e0007f0f7504b35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank88 : List ProvedWord := [
  checkedHints ⟨31650062868945, 9, 0x1000b6963a2479e9ba16352740d238e8912460e0007a25f91e6dac2ef0d⟩ (by decide +kernel),
  checkedHints ⟨31650828290231, 8, 0x129a96824436b0dcec1a830ae3ccd86d7ce0d8d65b8001f3361b5853b5eaf8d⟩ (by decide +kernel),
  checkedHints ⟨31651149175702, 8, 0x2193b1bf7ebb6e70db000b0f5e6bd378362b43d445fc7f4f97ca2490084078478f5e6acd586df5⟩ (by decide +kernel),
  checkedHints ⟨31655613974073, 8, 0x44e899d618660689cb86174c7064c6d3c1931b4f2def27e90ede45110e51001b4f86796f4a249008407847e0b33a89b1d⟩ (by decide +kernel),
  checkedHints ⟨31655614745915, 10, 0x20195227caad6d0edf351bfabf2c028ee0b1bbde68bb51e001e2fced65fba1dbc8a221ca200369f0cf2de9449201080f08fc1547513e54858ed⟩ (by decide +kernel),
  checkedHints ⟨31655614746041, 10, 0x4032a44f955ada1dbe6a37f57e59db05f51e001e2fced65fba1dbc8a221ca200369f0cf2de9449201080f08fc1547513e54858ed⟩ (by decide +kernel),
  checkedHints ⟨31662559070661, 7, 0x100135cc0ec273173a540163827a6e333c80870003f8412cd4fa9b5⟩ (by decide +kernel),
  checkedHints ⟨31662674021479, 6, 0x124ffc350615c751bedbed0165bfb69260003fdb546b0bd5⟩ (by decide +kernel),
  checkedHints ⟨31662674023975, 8, 0x9cf8e7d3507b6e3428de9ebf74e7b93ff0d418571d46fb6fb40596feda498000ff6d51ac2537c6d55⟩ (by decide +kernel),
  checkedHints ⟨31662680574148, 7, 0x42b981dfb782e4fac4207392415ba0a49088000f415f9be5ca9b5⟩ (by decide +kernel),
  checkedHints ⟨31662738001507, 6, 0x677f8ca8e6772b8376d689767cf38ef94f9b8afc6bb4a972e562d4112015a88f9a7dd6e7d679⟩ (by decide +kernel),
  checkedHints ⟨31662741134403, 7, 0x800c3edb3cb4ea8d9cd066619ab6d6012f5da1ad0c2b8e0007b0fb6eaf6798ed⟩ (by decide +kernel),
  checkedHints ⟨31662741134405, 6, 0x10bad0a2d06124fb6a8d8fd12f42cd75a35a0615c70003d85f9f6d8ed⟩ (by decide +kernel),
  checkedHints ⟨31662741144115, 8, 0x2a944db7b8e7a76e5dac8d82eeffe7a09e8a6e952e5cae8ccbf7980c2b8e0007b094d9e67b5ead55⟩ (by decide +kernel),
  checkedHints ⟨31662780875447, 8, 0x42ba3b33723c9f2d5a22e9a08b822ee5d6e6ea8f396b2ab9f0000f7ed36bcbb7c9f3f1⟩ (by decide +kernel),
  checkedHints ⟨31662827766173, 7, 0x8f400b1c796e48fefa6c1eab98dfb6e7350f2021c000fe1e17eac0eb35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank89 : List ProvedWord := [
  checkedHints ⟨31662915487830, 8, 0x1a65cc6b114173f8f1f49bbfdcf6abb082e72afda22c7a022ee11e6440007a0b7c9f5f1bf1e1d⟩ (by decide +kernel),
  checkedHints ⟨31662927781037, 8, 0x111318da6ffec9b7928cdc29266d0131ce1adebc80870003f878504d2edf5⟩ (by decide +kernel),
  checkedHints ⟨31662931217510, 8, 0x455d80ad1b572afda22c3aecbe5cb95801083f31c000f414daf8d3ebf1e1d⟩ (by decide +kernel),
  checkedHints ⟨31662948747350, 7, 0x2c5d9502aee952e5cac032a2cb7e1dde802f4bac88000f41777a3caae9f5⟩ (by decide +kernel),
  checkedHints ⟨31662949009478, 7, 0x47a07a72b73da6b9ed9951a54b972b1e822ee11e6440007a0b7caae9f54ed⟩ (by decide +kernel),
  checkedHints ⟨31666822645787, 8, 0x40ee647d45d81e644fd53e73bba165a60ee51761c2c379010e0007f0a24f9f6b7cb35⟩ (by decide +kernel),
  checkedHints ⟨31667092325145, 9, 0x400a40d5f55b9d9dde66ab3564cb9f4d5e9bb6b00eaef6ab90003db91e76777985d66a89⟩ (by decide +kernel),
  checkedHints ⟨31667121553821, 9, 0x23d800163b73f5b9be8f3d363e4f2f82421cef69cb7ae637ec0223f0763d65124804203c23f856e7eac2eb35⟩ (by decide +kernel),
  checkedHints ⟨31683143736715, 9, 0x1009e9e61afc2f527dcd6f276ed62d40516e89a1dc5ddf36eb0d80b7d1200153d13e3d86ba1d8125e951652016eaad2e3480cd525c18b5c718f839f1aa99d027d131fea600aaa69c0eaab2f88f5a7a2486c76b8d⟩ (by decide +kernel),
  checkedHints ⟨31683147607502, 6, 0x8020ae5686a6ed73cdbe01083f31c000f415cad0d8ed⟩ (by decide +kernel),
  checkedHints ⟨31687639765385, 8, 0x71a04c4a729f4a56204e70d3854c93670c7c1cd28751c590899c12d5565f3a439d697468038ae95be15d63a24092f4a8b2900b7556971a4066a92e0c5ae38c7c1cf8d54ce813e898ff530055534e0755597c47ad3d1342ef5⟩ (by decide +kernel),
  checkedHints ⟨31699152342429, 9, 0x1be844856f95ddc8fec4bacff53771377cc2da24f091fda8b22e0c94c7ea462c9244c0d74738fc23c41fa4af2212959c4c721c00885b4717002a781fc249a15ba9b5⟩ (by decide +kernel),
  checkedHints ⟨31699181637069, 7, 0x2192030ae38001ec2fcdf303b7bd⟩ (by decide +kernel),
  checkedHints ⟨31699187928525, 5, 0x800007bf37ca0d⟩ (by decide +kernel),
  checkedHints ⟨31699253734862, 8, 0x126b8cfb954ddc4d84959ab6df397e5a4e367c0841f98e0007a0a3d6869f565d8ed⟩ (by decide +kernel),
  checkedHints ⟨31714287147667, 7, 0x43b37f688be6b012460e0007a24a6cf3f1b1d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank90 : List ProvedWord := [
  checkedHints ⟨31715260410038, 8, 0x24dc8bf038f44598da1039c920add0545f67d3e5f0003ff9416f9f8af571d⟩ (by decide +kernel),
  checkedHints ⟨31715561055531, 8, 0x9cf839f414f2f9493a44a8d8923070003d123c94db6bd3bfbd⟩ (by decide +kernel),
  checkedHints ⟨31718479706267, 8, 0x103004be948c5c67cd28183d0bc2c3c2c64868e094e4c8c81e658fc249325d4803471f85e40438001fc249a15137cfb5⟩ (by decide +kernel),
  checkedHints ⟨31718523390615, 7, 0x13dfe097bb3bf9f86a8f6aa3fd5117350448056a23e69edd79af0de1d⟩ (by decide +kernel),
  checkedHints ⟨31719551187127, 10, 0x42e300577724fc78517dccde2ec82efe44598d807674c7ea401ae4be498b6554ce316068e3f47e1fe7e9f2fbc8212959c4c721c0038b6d3e19fc3fc927e37caf5⟩ (by decide +kernel),
  checkedHints ⟨31719553280183, 8, 0x21cde325c345a5c6fca4c65ce59f0adf849333607674c7ea401ae4be498b6554ce316068e3f47e17904252b3898e43800716da7c33f84937cb8eaf5⟩ (by decide +kernel),
  checkedHints ⟨31719851863495, 9, 0x8b58f3e0737545d176359294d65b853565bfe5fa6c2ea8da8c65422519f14d85758fd367c6aa67409f44c7fa9802aa9a703aaacbe23d69ea2c2e8f2e3a7bd⟩ (by decide +kernel),
  checkedHints ⟨31719851866567, 8, 0x112d4401954e5da23260422679cb825e698f82354ce159c1cce95be15d639f1aa99d027d131fea600aaa69c0eaab2f88f5a7f4d85de5d⟩ (by decide +kernel),
  checkedHints ⟨31719851875222, 8, 0x1d1f83134f77e2013dde9efc717a2beea56982bf63445fc665616f8c5467c4bb0aeb1fa6c01e5d1ce39449201080f08fb1b8379af2ed75⟩ (by decide +kernel),
  checkedHints ⟨31719852020105, 7, 0x43a317a4bec57d94d809962060e694ca9e98af88d733ac744f4d8125e951652016eaad2e3480cd525c18b5c718f839f1aa99d027d131fea600aaa69c0eaab2f88f5a7a2685fed⟩ (by decide +kernel),
  checkedHints ⟨31719852055939, 8, 0x14e81303527480b6c744d0a22f9ac0d286e658e89e9b5160497a54594805baab4b8d20335497062d71c63e0e7c6aa67409f44c7fa9802aa9a703aaacbe23d69e89a17e2bbd⟩ (by decide +kernel),
  checkedHints ⟨31719856021702, 8, 0x2a9aee5dccbee72c6ffd75539e377fe0085f94ca8b2dd0502107e638001e828f3357a757aed5⟩ (by decide +kernel),
  checkedHints ⟨31719856021915, 8, 0x400d8c8929a3cf4d8898491838001e891e4a6db5e1b07d⟩ (by decide +kernel),
  checkedHints ⟨31719856023685, 8, 0x49ac2583db8b7e8b4ca8b2ddf90691c70003df91e66af2ef35e9d⟩ (by decide +kernel),
  checkedHints ⟨31719856025035, 7, 0x100a49d22546c491838001e891e6daf0d85d⟩ (by decide +kernel),
  checkedHints ⟨31719856049863, 6, 0x44b027400078f2dccd571d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank91 : List ProvedWord := [
  checkedHints ⟨31731275926727, 8, 0xfb700f59ab0ae72a9b580327858d40007b08f59aa03a83779⟩ (by decide +kernel),
  checkedHints ⟨31731314361271, 6, 0x3c3655dcc4fb91b30b8e1ceb79010e0007f0f0b43779⟩ (by decide +kernel),
  checkedHints ⟨31731339540826, 6, 0x2f9c149e40438001fc2c3abd9ed⟩ (by decide +kernel),
  checkedHints ⟨31731364564423, 7, 0x11091370a8dc4d8c9ba9c9003471d45e139ad9f465e4043a8b6d0001ea2f0926f971d⟩ (by decide +kernel),
  checkedHints ⟨31731364597149, 8, 0x214297d50b5ca0dc0ec2da2491fdf4da8b22e0c94c7ea462c9244c0d74738fc23c41fa4af2212959c4c721c00885b4717002a781fc249a15ba9b5⟩ (by decide +kernel),
  checkedHints ⟨31731379244487, 7, 0x3d3a3295be466f8926adb97de40438001fc3f104b3571d⟩ (by decide +kernel),
  checkedHints ⟨31731380948423, 7, 0x411378f414c0995f7a6d4583c21fb8cf4ef2021c17a00442da38b80153c0fe104b3571d⟩ (by decide +kernel),
  checkedHints ⟨31731383176903, 6, 0x411338eb5688b0002216d1c5c00a9e079f5f1bf1⟩ (by decide +kernel),
  checkedHints ⟨31731393498435, 8, 0x27506af545f4d80d418571e26fb689d7b6c4d9260003fdb546b0eaf6da9f5⟩ (by decide +kernel),
  checkedHints ⟨31731393891405, 8, 0x233529af91ce1adf6de486a002b76124a8d818571c000f617e6f901d81d⟩ (by decide +kernel),
  checkedHints ⟨31731393891790, 6, 0x47cc03aa37136ed3d418571f8488000f41584076f9⟩ (by decide +kernel),
  checkedHints ⟨31731400183243, 8, 0x5729df3e5da544a2e5be9abfc0052df57aa371360923070003d13abdbe6da9f5⟩ (by decide +kernel),
  checkedHints ⟨31731410405851, 5, 0x66b335818571c000f61d5edb5⟩ (by decide +kernel),
  checkedHints ⟨31731410406301, 5, 0x17cfd5f06189b0c2b8e0007b0fd581d⟩ (by decide +kernel),
  checkedHints ⟨31731411750343, 10, 0x152e33e1972b7ce653e835452899ae952e5c76e560009442163824dae6fbd36a2eb3a8804e55e162260123d4f6bda048f5cab5ca0de48036a4ae71db7b1eb13ac4a0a540eba992a058be5122629fba39c768fc28009d447c95db7b1eb98bd3ef4897e4a985c654f68cac952892402101e11ea57e14126d59a9f5⟩ (by decide +kernel),
  checkedHints ⟨31731466947283, 6, 0xb962f30923070003d133c9f5b1d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank92 : List ProvedWord := [
  checkedHints ⟨31749395453671, 9, 0x80308f555d4dfbdabf2b01ad33fef6ffb51efdb62750f830b2fd975818571fd7a99fa7c9de8001e13ac2435e747aaaed55⟩ (by decide +kernel),
  checkedHints ⟨31751043816685, 7, 0x423370bf3a77fb24c2781a2b7aebfb6dede4043a6f60001f82f0f0bf3a09⟩ (by decide +kernel),
  checkedHints ⟨31751164544819, 9, 0x12caf9bf83001b4f75fdef6ca200369f0cf0003f05cea8976bbd579⟩ (by decide +kernel),
  checkedHints ⟨31751515682215, 10, 0x200028eaefd49dc14a6fc7caf7bdebecbf876f67c9a002a7a8ee0bc2a4ec364e7c0003f0551de167aef5f8d55⟩ (by decide +kernel),
  checkedHints ⟨31751515682221, 8, 0x21795dfbf82bf2337557bdcf176f6dee1b3d49f7309efe1b273e0001f82a8ef0bf3afcf95⟩ (by decide +kernel),
  checkedHints ⟨31753526646967, 9, 0x3e5c04b493aad6a6f79de602c0054f0dea4eca249008407847cf501be571a875⟩ (by decide +kernel),
  checkedHints ⟨31757182983335, 8, 0x67bc02aea79dfab937f1a101c3fcde40438001fc2f3b7c8279a94d⟩ (by decide +kernel),
  checkedHints ⟨31759754351155, 10, 0x20063a8d706e45cf339f596028800da7c33c000fc1512e35f7a556dabd5⟩ (by decide +kernel),
  checkedHints ⟨31760819299694, 10, 0x9f42973551daa3a3371bb3e7e56caf8cd522559f64a0b43a9bbb5d8f9c29fa02d0effaf8bbea4174592ec04184c32a2c43bd3f0c0018f71c2a5b1c000f31ac94140551d8edde579⟩ (by decide +kernel),
  checkedHints ⟨31761848146103, 8, 0x10d4dabb5c86ec3ac273d729512bd5dbd700155eb65124804203c23d5aef2dd71a9b5⟩ (by decide +kernel),
  checkedHints ⟨31765767919815, 6, 0x142e26897a00056694bf69f75b8b58b50448056a23e69f75bf75⟩ (by decide +kernel),
  checkedHints ⟨31765807762668, 6, 0x23e77ce9260d05daa3edea79010f23a0001f23bc3f3a09⟩ (by decide +kernel),
  checkedHints ⟨31765942502163, 8, 0x8f5b0f99530f730bee46f0786a1e40438001fc3c2a25c6ef3abd⟩ (by decide +kernel),
  checkedHints ⟨31765967801245, 6, 0x10293c80870003f85878581d⟩ (by decide +kernel),
  checkedHints ⟨31766038451943, 8, 0x154c773237b56b583e51d9f0eeac25d705830ae3f7500da78b58001fdd58486aaed55⟩ (by decide +kernel),
  checkedHints ⟨31766038453485, 7, 0x10186b96e68369d012f45ac1a2eb46b4a418571e2740003e27587db5f981d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank93 : List ProvedWord := [
  checkedHints ⟨31766076231111, 5, 0x48ccf2021c000fe1049f5⟩ (by decide +kernel),
  checkedHints ⟨31767941760827, 8, 0x185f9876003340054f03c000fcea8976a7cef5⟩ (by decide +kernel),
  checkedHints ⟨31769886755542, 8, 0x1019e3ebed726c4584796f9f5f6b038786f73236b926df2131f9887e186c6b2dc000f99a82fb53ea33bf1⟩ (by decide +kernel),
  checkedHints ⟨31769897435283, 9, 0x1fac09559abd5f0d8123e87cecfb42edaf67c00615c70003d85fb4056ea33acd579⟩ (by decide +kernel),
  checkedHints ⟨31769897435683, 8, 0x905768ef73fd4b92a359fcf4fb6fdcee957ab0bad25f0d6fb6c769badcec0c2b8e0007b0b750176757919d⟩ (by decide +kernel),
  checkedHints ⟨31769899896347, 8, 0xb760c6beaa27dad0b032e448a6ee646c2985bef2021c000fe144fd5de7dab35⟩ (by decide +kernel),
  checkedHints ⟨31769903366455, 7, 0x737f06d6a6cf9e57246cdd289becdfea4ffe21ed7c6b9caa054b63854b63f0a10d1b4f0003f85f8df26d779⟩ (by decide +kernel),
  checkedHints ⟨31769904152803, 7, 0x10c2e02a5b1d134d7796ad0de5a6c0583500007936a24f9a6bf1⟩ (by decide +kernel),
  checkedHints ⟨31769904185411, 8, 0x21e7227799f307edb9d80b3936cfb6d62b4d5a22c6a0000f7ed44fc59ad3519d⟩ (by decide +kernel),
  checkedHints ⟨31769926699227, 6, 0x3e590f9dced582322571a52630b1d87866418571f85e40438001fc2c2cd4f9⟩ (by decide +kernel),
  checkedHints ⟨31770153693421, 9, 0x92804b815a85dba3da14676fb603479bb956a33ba9b9cc89b0b82a84f6ab675792b4c4991664ba90068e3f0bc80870003f849342ab5de67ad35⟩ (by decide +kernel),
  checkedHints ⟨31770169422061, 10, 0x4012ede6fb7eb53bb69bb9d92ec03cd3d7eb55ad4d8cedeb83d3176cf5df6f24034ba39c7d1e9d51932b500369ead4bb6fb61449201080f08f56b3d412d3bbcd35⟩ (by decide +kernel),
  checkedHints ⟨31770171310741, 9, 0x84d591b3e6bd155255e1b7cc0f9dcbedcb5688b0ae5b980007bf69b5f8df2bce3519d⟩ (by decide +kernel),
  checkedHints ⟨31774194797805, 7, 0x4379d16d36ec658379725e175c7e1e641bdc84d9199e40438001fc20941bbcd35⟩ (by decide +kernel),
  checkedHints ⟨31774230318535, 6, 0x21e6046498c2c7e124c6679010e0007f08259a9f5⟩ (by decide +kernel),
  checkedHints ⟨31774248420649, 9, 0x8af8c9fa9a9cf626dfac0449bcb0ea777a2c05f66f9a70afe9e7d6539e3dd13fc046bdcef330bc8f8d40007a25f971a7cb0ed358ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank94 : List ProvedWord := [
  checkedHints ⟨31774255743207, 8, 0xb102bb909b3e601604a777a2da6d73348a4f2021c000fe16104b8d01779⟩ (by decide +kernel),
  checkedHints ⟨31774258956007, 5, 0x101a8000f6101779⟩ (by decide +kernel),
  checkedHints ⟨31774289299931, 5, 0x5b7f149e40438001fc2c3abd⟩ (by decide +kernel),
  checkedHints ⟨31774333339447, 6, 0xb0f893054b63fd561eeda377b13705c0007eef7eafc779⟩ (by decide +kernel),
  checkedHints ⟨31774333339495, 6, 0x2054b63b0f606338001b4f8678001f9dbfc779⟩ (by decide +kernel),
  checkedHints ⟨31774341910711, 8, 0x82746d169993cd5facda0b8d71c000f64f35be7c698ed55⟩ (by decide +kernel),
  checkedHints ⟨31774350247790, 5, 0x20440007a0b7cc0d⟩ (by decide +kernel),
  checkedHints ⟨31774350262747, 9, 0x1257ef6c4be1bbd2edb6aa3eda7dd1fd80b621b837b98a40001f13a8921b6d5fafcee35⟩ (by decide +kernel),
  checkedHints ⟨31774358378215, 7, 0x4016d8df7f5057c64e100153d939da171ae38001ec921be3779⟩ (by decide +kernel),
  checkedHints ⟨31774362830702, 5, 0x246679010e0007f08278fd⟩ (by decide +kernel),
  checkedHints ⟨31774362834349, 6, 0x25b43c80870003f86f9049b5⟩ (by decide +kernel),
  checkedHints ⟨31774417110755, 5, 0x4bcc350001e899e779⟩ (by decide +kernel),
  checkedHints ⟨31776322573159, 9, 0x108ae86a8d6d769bb89b6eb027e46a8dbb991b3e7299b3dc957158d584efa329bf8520000f86ac28d4050ebbcbf5⟩ (by decide +kernel),
  checkedHints ⟨31776323102059, 9, 0x806973f5016da802c61ab6d5fa80bdcbb519b007eb2bebb5c1ba16c4126290615c71abb98000f1aac202bf576b6d4f9⟩ (by decide +kernel),
  checkedHints ⟨31776327536029, 9, 0x1cac4a251d5e2262197ef976bdc8cd84d825ced53771377cc0a153a79f89215427a757858c90d1c129c991903ccb1f849264ba90068e3f0bc80870003f849342bb56ea7c9b5⟩ (by decide +kernel),
  checkedHints ⟨31776395970403, 7, 0x86f3a2d3bba6b002a5b1d12350001e89f8ef28d405⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank95 : List ProvedWord := [
  checkedHints ⟨31776395970410, 8, 0x4000c1d9302107e638001e82a25da9f34d579⟩ (by decide +kernel),
  checkedHints ⟨31776410967277, 6, 0x3b98aaecfb9f79010e0007f084d04d35⟩ (by decide +kernel),
  checkedHints ⟨31778483153075, 10, 0x5eb4abe3d76977735361361320c2b8fc275a034633806d3c2abd6de40438001fc275587ea9f202bd5⟩ (by decide +kernel),
  checkedHints ⟨31778485765863, 7, 0x99983336b3f77745b4d9c600063dc7eee8007a6ca852f03fbbac901779⟩ (by decide +kernel),
  checkedHints ⟨31778487010231, 7, 0x80c4350001ec2236f901779⟩ (by decide +kernel),
  checkedHints ⟨31778491796123, 9, 0x3e5c079913f54f9aadd0b7ae00e13ad6180d18ce01b4f0aaf5b79010e0007f09d544df27cb35⟩ (by decide +kernel),
  checkedHints ⟨31783006591643, 6, 0x10049183e0a0001f82a2679b1d⟩ (by decide +kernel),
  checkedHints ⟨31783056442293, 7, 0x83d317fb93e765dd99b9fab02a5b1db91e5f358be572373f57d5ded5720007b723cfc779⟩ (by decide +kernel),
  checkedHints ⟨31783056444309, 8, 0xf740334dc8f3936f9ac5f2b91b9fabeaef6ab90003db91e7e335779⟩ (by decide +kernel),
  checkedHints ⟨31783357007419, 10, 0x983057c38561bb033e00cecf815e739cfd002a780153dcfde1e151243b2901c382f0ac31da79010f8280007e0bc3c2a25e76f9b1d⟩ (by decide +kernel),
  checkedHints ⟨31783357011511, 9, 0xdf531e17c8789ce09d000a9e13bc243b1e4043e0a0001f82f0bcef0b7cbd5⟩ (by decide +kernel),
  checkedHints ⟨31783402936039, 7, 0x4a6b6a836f0fb061dab078d71ed306338001b4f8678001f3bdd87cabd5⟩ (by decide +kernel),
  checkedHints ⟨31783415731771, 10, 0x1036339fa950e55ce269da42bfd147ca4ad215dcfde183fb4bed26c06179d75fde75ef6dda2df83e0a9ae38615c773f78489e404396f4000da7c33c000f73f78585e77859edb1d⟩ (by decide +kernel),
  checkedHints ⟨31783418664679, 8, 0x129adaa0bec1b787dbe75e7b2f81feb2fd83090ddab000a9ecdacbf7fd63353bd0c2b8e13a99fa7c9de8001e13ac2437cabd5⟩ (by decide +kernel),
  checkedHints ⟨31783418925751, 9, 0x429adaa0bec1b787dbe75e7b2f81feb2fd83090ddab000a9ecdacbf7fd6cd0615c709d0000f09d6121be55ea875⟩ (by decide +kernel),
  checkedHints ⟨31783419121003, 7, 0x19ce296656185c606706898d0570e351456e85764bafb02535c7e15865a60c67000369f0cf0003e77bf0ac99ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank96 : List ProvedWord := [
  checkedHints ⟨31783419383179, 9, 0x78ff00c932b0c45ff732b153dd7fdc9fe4acd5804a6b8fc2bf7586073d75fdef6c057b53dda60c67000369f0cf0003e77b9cf78564e358ed⟩ (by decide +kernel),
  checkedHints ⟨31783486756583, 6, 0x6f2b17c030ae3faf7db45cc35aa3da67e9f277a000784efb6b0d55⟩ (by decide +kernel),
  checkedHints ⟨31783486768691, 8, 0x406145f6a37f56b9c99830ae3faf4000da7c33c000f73f585e75fabd5⟩ (by decide +kernel),
  checkedHints ⟨31783537088231, 7, 0x830ed5f95969830ae3faf7db45cc35aa3dda60c67000369f0cf0003e77bfb6b0d55⟩ (by decide +kernel),
  checkedHints ⟨31783537104443, 8, 0x5b32e7004a99c0219f5db35bb2b4cc18571fd7a0006d3e19e0007b9fac2e35e7679⟩ (by decide +kernel),
  checkedHints ⟨31783537104499, 8, 0x1c68f6abb66b7656e36b9c99830ae3faf4000da7c33c000f73f585e7567679⟩ (by decide +kernel),
  checkedHints ⟨31783537153735, 7, 0xb6fc0054f65fb6df7fd769830ae3faf6d306338001b4f8678001f3bdd8486d55⟩ (by decide +kernel),
  checkedHints ⟨31783537349558, 8, 0x1e9efddf061dbfda75bd418571f852fec88000da7c33c000f73f50561e6afbd⟩ (by decide +kernel),
  checkedHints ⟨31783537350458, 8, 0x41876ff7d7fb4eb1ea0c2b8fc297f6440006d3e19e0007b9fa82b0bcef35⟩ (by decide +kernel),
  checkedHints ⟨31783593515191, 8, 0x201374f5fedc9b000003e7aef20bafbdf8875⟩ (by decide +kernel),
  checkedHints ⟨31783753094887, 7, 0x12ab0b6c6fbf1b002755776afcac12e54d3bd4cfd3e4ef7d7a112015a88f9a784eaaed5505d⟩ (by decide +kernel),
  checkedHints ⟨31783955990721, 9, 0x93d32652fb266aef345d84374d523f6dad9ac0130fa730f8d40007b0bf25548fd9ab3ced5⟩ (by decide +kernel),
  checkedHints ⟨31784488421179, 9, 0x805264b910e55ce269da42b96f4313033a051face000aead0e5d0aee7ed2fb49b01a73f493f487733b07a887054d71cb7a099ae3b9faed004c721c000da7c33cb7a5124804203c23dcfd6179d9edb1d⟩ (by decide +kernel),
  checkedHints ⟨31784492860689, 8, 0x4027b546b36d6fee876a3ba9f3154f614806842bb08d40007b0cf6cd57dec7690d⟩ (by decide +kernel),
  checkedHints ⟨31784492862926, 5, 0x20171d9302107e638001e82b0cd5⟩ (by decide +kernel),
  checkedHints ⟨31787351573031, 8, 0x3e5c14d7b9a9bde76bf92f92d7c7eac7983e772fb72d5a22c2b96e60001e4da6d7e37cd3519d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank97 : List ProvedWord := [
  checkedHints ⟨31788416993851, 8, 0x107a10b3b4c949b02e35c7c9aed0001e22b26e76f9a5d19d⟩ (by decide +kernel),
  checkedHints ⟨31799968271047, 7, 0x102d31f56ada6b9365af9175a6d26c1ab4d25f12a97200007936a2e9f5a6bf1⟩ (by decide +kernel),
  checkedHints ⟨31799993044167, 8, 0x10dceae66ae4b00f5ae72a816d057f39c64f0b0b8d71c000f648f59aa83779⟩ (by decide +kernel),
  checkedHints ⟨31800033904078, 6, 0x94932f8b06f2e4bdf9dc8cee333c80870003f8413bcd35⟩ (by decide +kernel),
  checkedHints ⟨31800052702425, 8, 0x85b6daaa36fd6fd089de68bb01a8000f44bf33ced58edb1d⟩ (by decide +kernel),
  checkedHints ⟨31800113368427, 6, 0x4caf67fdb546e26cdcab3fedbd3604bd7686b430ae38001ec3edb6d6f9⟩ (by decide +kernel),
  checkedHints ⟨31800152825033, 7, 0x205228b59a24cf3abd51b4ae6af89d0923070003d12fceaf6798ed⟩ (by decide +kernel),
  checkedHints ⟨31800165436612, 7, 0x1e2e20b9d2ae56076770fc4133ceea8ccf2021c000fe104fc59a9f5⟩ (by decide +kernel),
  checkedHints ⟨31800180104251, 7, 0x12bbb33f3ca8dbf5801851cf71c30ae3e75066800a9e078001f9d586798ed⟩ (by decide +kernel),
  checkedHints ⟨31800186392123, 6, 0x85e672b73dc1bb6b034a972e57058bad12460e0007a26e7a7d679⟩ (by decide +kernel),
  checkedHints ⟨31800186395833, 9, 0x819d67951b7eb2880001e2fce7b8e248c1f3a83340054f03c000fcea897e6798ed⟩ (by decide +kernel),
  checkedHints ⟨31800228219427, 9, 0x47abadf580be6b936bcad4be05c6b8f935da0003c4564df2dcdd501779⟩ (by decide +kernel),
  checkedHints ⟨31800233198519, 9, 0x15df9777cc9fbe2f5b056dcbfc28f222f07b67c098e70e0ede40438001fc3c2fd5f880d19d⟩ (by decide +kernel),
  checkedHints ⟨31800236573337, 9, 0x800f2c7db9449f38d73bbb6b01e87cd5c9b58350001e89be5b9a5dde71ab35⟩ (by decide +kernel),
  checkedHints ⟨31800237359891, 9, 0x3bd006d1f3abd01a89e9bb6b07a3e664fdf1b2bb2e02a5b1d123c8350001e891e7e203779d5eb35⟩ (by decide +kernel),
  checkedHints ⟨31800237392397, 10, 0x406e6fba49826dd7170757105bead72dcf27efab0000fb2a3cc0ef0ed2ed35de5f9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank98 : List ProvedWord := [
  checkedHints ⟨31800237392567, 6, 0x1082e6ad11600007bf68f3f119d⟩ (by decide +kernel),
  checkedHints ⟨31800252572429, 9, 0x23de5e4e7d7abadb9ee6a9cf864a633f31360d238e0007bf23ccd5e9de5d1ded35⟩ (by decide +kernel),
  checkedHints ⟨31800253484261, 8, 0x1007e6077b989f68bbc2d39f62d45a0f3c3d9264cfd33f35544c9d1729d0001e3c9f59eb03afced5⟩ (by decide +kernel),
  checkedHints ⟨31800371053079, 9, 0x218da4dbbab78ee6abfc5edcb93e03b2f7125ffdcf87ac2f4af972e567660a96c71e40003c79f8aaeaf355586f8d⟩ (by decide +kernel),
  checkedHints ⟨31800387968173, 4, 0x80001efca0d⟩ (by decide +kernel),
  checkedHints ⟨31800388010710, 7, 0x100220003d0572b7cf8d19d⟩ (by decide +kernel),
  checkedHints ⟨31800396093159, 6, 0x26d6b5ec6fbd2ec208900ad447cd3d576aaf8d⟩ (by decide +kernel),
  checkedHints ⟨31800400284868, 7, 0x16e8d2ae561e6046498c2c7e124c6679010e0007f08259ac0e9f5⟩ (by decide +kernel),
  checkedHints ⟨31800400317335, 8, 0x2070ae5726c45f35800b1c7972a47f7d3689834a972e57350f2021c000fe1e17ea9f566bf1⟩ (by decide +kernel),
  checkedHints ⟨31800400547438, 6, 0x41a0d2a5cb95ab39fdf8ccf2021c000fe104aae9f5⟩ (by decide +kernel),
  checkedHints ⟨31800421289671, 4, 0x40000f3ebf1⟩ (by decide +kernel),
  checkedHints ⟨31804244732087, 9, 0x8695e1b7abe9d88bc4899fe1bed99b6eb668387b989f753633b39ad1e868f69ffb858c90d1c129c991903ccb1f84937da534355d1e992ea401a38fc2f2021c000fe124df6d0a8bb7c9f5⟩ (by decide +kernel),
  checkedHints ⟨31804244996333, 10, 0x42b12f7575727560772bbbebfce25de4fc49c9f7f27eaed19daad9d5b345a6e1ee6a6f7981c3cdd91792c9516885f94c6b63596fc249a17256989322cc975200d1c7e179010e0007f0926856ea33aad69a875⟩ (by decide +kernel),
  checkedHints ⟨31804246493895, 8, 0x802b6e5f19d3eb4d7dae4d88b09b6fdb0fb4d565d65c9201529cfed3c23f868ced35f6bf1⟩ (by decide +kernel),
  checkedHints ⟨31804246632134, 9, 0x81523e7a75fb4c6c45883000596e82910001e82a8d7ede9d19da6bf1⟩ (by decide +kernel),
  checkedHints ⟨31804247248077, 9, 0x126f2af863688bd26dc16c93b449ee517792000add46c000fbe69abf3bcfb581d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank99 : List ProvedWord := [
  checkedHints ⟨31804247771931, 8, 0x401a8be4dadb59aac3036acbe6d7a6c1f30001e6d5176f9b6b0ba89⟩ (by decide +kernel),
  checkedHints ⟨31804247877815, 7, 0x8dd800003efb5ba8ce875e9d⟩ (by decide +kernel),
  checkedHints ⟨31804247951894, 11, 0x482b56fcd5c9b1169d633cfd9777c3ea5e52b21682fd7395403f2f336fd60420fcc70003d05be4fa9b5f6a33b63bf1⟩ (by decide +kernel),
  checkedHints ⟨31804254752374, 11, 0x5075cf1ddf25b8054aa229f5f1fb0b1f9ab7daeeac654b6a4ddceca4083d96ddefb0a4d4e4d80440c7b8e22a3692db97d07b936f501083f31ef7d0000fbdf505115926d4057edde579⟩ (by decide +kernel),
  checkedHints ⟨31804255569639, 7, 0x1e4b56f8032d67baa936d360970b680b6e3680031ee3801e9b2a14bc0f64dd501779⟩ (by decide +kernel),
  checkedHints ⟨31804255601159, 8, 0x4373766fab75526ee76005c6b8e2280d02ce000788ac96eb7540519d⟩ (by decide +kernel),
  checkedHints ⟨31804255603259, 8, 0x201f5526ee764d593666feac0b8d71f26bb4000788ac96ea02fb519d⟩ (by decide +kernel),
  checkedHints ⟨31804256813603, 8, 0x4ccc85894cc9faa6d526c2b9262c3f5ce55000add93f56350001ec37c9b501779⟩ (by decide +kernel),
  checkedHints ⟨31804256815579, 10, 0x1069dc2cd5ceefa6d9ae5b729378cbb3dd7e17c689591b5ff69cc3afbfed4f9a2ed5987c98c6d5d7db4db10d410d1b4f0003f856136a02fb5de66adb5⟩ (by decide +kernel),
  checkedHints ⟨31804256816017, 10, 0x2001b5649f33573bbe9bb6b2277732367cd17604b5f57daa4db4d90d5d599b89bfab3ea7cd9546a0003d84dafb5be4059abbcb35⟩ (by decide +kernel),
  checkedHints ⟨31804256823667, 7, 0x40969926d5d7d92ed886a0868da78001fc2b09b501779⟩ (by decide +kernel),
  checkedHints ⟨31804258943927, 10, 0x438591ba9bde67cfda3cc655e17f5f1f04cc33595b99bf6f9f8e55ae7d305342e5c16822bec72a5750b3f0a22cece0899343380cc9cfc47ed3ca249008407847f0bf1be4dae3519d⟩ (by decide +kernel),
  checkedHints ⟨31804259471047, 10, 0x1cef7102309d02524c046498c2c7e1f8826ea8ccf2021c000fe104fc59a9f27d7dad35⟩ (by decide +kernel),
  checkedHints ⟨31804259568877, 8, 0x88bd95657683618da4db45e0ee5177537199e40438001fc209de69afb581d⟩ (by decide +kernel),
  checkedHints ⟨31804260945977, 9, 0x26f4897df67b50dbf32ef30ad6e9fefaa9512bc6b3d959cba9e5580adf7cff5c8759b582d50f92d30f72ad6a6c0a249008407847a255aef37cdf569d⟩ (by decide +kernel),
  checkedHints ⟨31804261376219, 8, 0x805bb90f3224f9ceeeab742ca4d75400eaa26eaf727cc0384eb5863c80870003f84eaa26ea8ceb35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank100 : List ProvedWord := [
  checkedHints ⟨31804261542107, 7, 0x43b945d808c931858fc2893e73bb03b945d870b0de40438001fc2893e7dab35⟩ (by decide +kernel),
  checkedHints ⟨31804261605595, 7, 0x805bb90f3224f9ceee8591005de6cdd86ea8bde186eaf72070b0de40438001fc289baa7cb35⟩ (by decide +kernel),
  checkedHints ⟨31804262222535, 9, 0x8007d69acd56adc9b11615d5125519d2e4fac12c16d0001f2bb3546769afb5e1bf1⟩ (by decide +kernel),
  checkedHints ⟨31804262854227, 9, 0x81356eae4d98d807b7d3f2ba899aa7ce776cd72385a81a8000f44cd541bbcfb5b6bf1⟩ (by decide +kernel),
  checkedHints ⟨31804263042285, 7, 0x101409d0001efcd35de7da875⟩ (by decide +kernel),
  checkedHints ⟨31804263105095, 8, 0x9446544ae6ac2eac8d9f3098c6d6eaa4dd358054b639b56adb680003eea9b5f880bbce35⟩ (by decide +kernel),
  checkedHints ⟨31804263105173, 9, 0x12b319512b9ab0bab2367cc02a38015bfc6eaccdfd58054b639b56adca80003eea9b5f8df3bce35⟩ (by decide +kernel),
  checkedHints ⟨31804263107035, 8, 0x26db37eb6b337e11f1a821a369e0007f0a8936bbcb3585d⟩ (by decide +kernel),
  checkedHints ⟨31804263107483, 8, 0x401a81a8dadf2cd77964f7a07cc00079b5be77966a8985d⟩ (by decide +kernel),
  checkedHints ⟨31804263108039, 8, 0x4db0bbf4e7cdaa2ecf9bafc3660868da78001fc2fc40541bbce35⟩ (by decide +kernel),
  checkedHints ⟨31804263138934, 8, 0x10056b7936afdbc7e88b082c95579801083f31c000f415fb4daf1fa33bf1⟩ (by decide +kernel),
  checkedHints ⟨31804263139046, 9, 0x800ad535de4dab56f1fa22c09b800841f98e0007a0afda6d78fd19da6bf1⟩ (by decide +kernel),
  checkedHints ⟨31804263440539, 8, 0x434cbce77742edac9b826e17bc226eaf720923070003d13754f96eabcb35⟩ (by decide +kernel),
  checkedHints ⟨31804263465690, 8, 0x283c97c9b906012460fc2440007a0a89baa33abcb35⟩ (by decide +kernel),
  checkedHints ⟨31804263473875, 8, 0x40b9e9df0de5400923070003d13757e233acd579⟩ (by decide +kernel),
  checkedHints ⟨31804263924243, 8, 0x139ac4fd5ff8e7776d60ad7d51160d40007a27eafc6eab3519d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank101 : List ProvedWord := [
  checkedHints ⟨31804263959195, 7, 0x389801a8000f44b753e7dab35⟩ (by decide +kernel),
  checkedHints ⟨31804263989431, 6, 0x203e772fb5688b0000f7edf8b7519d⟩ (by decide +kernel),
  checkedHints ⟨31804263989485, 7, 0x6ea02fdd609b80003dfb5f9de69a875⟩ (by decide +kernel),
  checkedHints ⟨31804279153565, 8, 0x23f607ea3dd9cf789810b8e3d8d8e9ab9eaef6ab90003f2aefcbf561de9db1d⟩ (by decide +kernel),
  checkedHints ⟨31804279154461, 9, 0xc342be0179b1b0334c60003d06f4ebf57e6c7577a3bd⟩ (by decide +kernel),
  checkedHints ⟨31804280671772, 9, 0x8660f7f065551d5cc0ecf6c8fa0a498440007a0aa35f941bb3bb578fd⟩ (by decide +kernel),
  checkedHints ⟨31804290107867, 7, 0x4368b249caeb98cdf9fdb66fdfcaa3504346d3c000fe15865766adb5⟩ (by decide +kernel),
  checkedHints ⟨31804290108317, 6, 0x2030ccdc4d8d43a6ae7abbdaae4000fcabb27eacd5⟩ (by decide +kernel),
  checkedHints ⟨31804507343470, 10, 0x41e117dfb65f1cfbfc45ca553eb02e75057eb1e68590bc3f99476b8592936135749108a82c0b8d71f26bb4000788ac9e1b9dbe78fda5d19d⟩ (by decide +kernel),
  checkedHints ⟨31804507351142, 11, 0x497f73be0fda17dc33a954b91178fd9f588c08c082bf6ccfafd63cc4611b9df4288be23324976135749108bc302e35c7c9a0001e22b2505b9d9ebed6f919de9d⟩ (by decide +kernel),
  checkedHints ⟨31804511303917, 9, 0x28bcad917b9dd936e976226de5a6d3bb25da4aedf28729fee517753792b4c4991664ba90068e3f0bc80870003f849342ef2ad69afb5⟩ (by decide +kernel),
  checkedHints ⟨31804511334637, 9, 0x7f3b7a496be13eab3a8642a0d5def3fc1a3cddc8ceea6f256989322cc975200d1c7e179010e0007f092685de55ad2ed35⟩ (by decide +kernel),
  checkedHints ⟨31804515320503, 8, 0x4007cee5f5e7975ab479116137255e1b39f00001efdbcbb7caf3f119d⟩ (by decide +kernel),
  checkedHints ⟨31804515321501, 8, 0x20dd01f2bc8f34ba499b63e610580003ef95e6076974675f9⟩ (by decide +kernel),
  checkedHints ⟨31804515322375, 10, 0x865575787646d1767cc7a769978f3e2e60738000fbe7974fafb5f8d35e1d19d⟩ (by decide +kernel),
  checkedHints ⟨31804515323419, 10, 0x24ddb5f0293e71727d602c40c1cd29955e559f58e8912460e0007a26dadf2bcf0edd519d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank102 : List ProvedWord := [
  checkedHints ⟨31804515323541, 10, 0x102eab732368bb3e6374fdc000007bf3f181df6a3caf2bbd19d⟩ (by decide +kernel),
  checkedHints ⟨31804515451559, 8, 0x20105ccbdecc3cb5688b26e0ca8b2ddfb40003dfb479e5df8d3519d⟩ (by decide +kernel),
  checkedHints ⟨31804515680910, 8, 0x357fe41b1b49b705841822ee11e6440007a0b7cef34d78fda5d⟩ (by decide +kernel),
  checkedHints ⟨31804518799923, 11, 0x4082ede5b9baa9369dddcedebb52f5be2dbf5d8dafdbbab00608be149a98cc148b52eaf3bf64e4d80440c7b8e5124804203c23d9222df569d01a33bed405⟩ (by decide +kernel),
  checkedHints ⟨31804518938683, 9, 0x88c856bdb9c45fc6d7edd2ec11806911b32816d215cc6b2497611d6c7c9b31b008818f71ca249008407847b2445b9dde71afb5⟩ (by decide +kernel),
  checkedHints ⟨31804523184823, 9, 0x12ba2f3aeab72936d3773b0c6d7ed8f980b8d71c4501a059c000f11592dcdf37540519d⟩ (by decide +kernel),
  checkedHints ⟨31804527117239, 11, 0x1031985e44a29727dff88555ee5eef8d768cebd6dda010dcfc666e26c79802f888439ded396ff1ae637ec44c6c7c1d952ba859f851167674a699f0088fda7e0eca249008407847f0bf16e6177ea8ce80d⟩ (by decide +kernel),
  checkedHints ⟨31804527379127, 9, 0xbb4dd1e632a2a5750b388b2892402101e11ff136afdb7ce3519d⟩ (by decide +kernel),
  checkedHints ⟨31804530658918, 10, 0x93703f6a0d9a5bdab7293773b01b97edc9b116089aba6e5cbe954b900841f98e0007a0a834fafb519df8d35e1d⟩ (by decide +kernel),
  checkedHints ⟨31804531052055, 10, 0xf75f5c13764d88b13a00003d068f2bcfb5f8e35e1d19d⟩ (by decide +kernel),
  checkedHints ⟨31804531052167, 10, 0x9dd3732368bb3e6194a97697da25c98f34cfbc36e7feeb01520000fbe7e26d7da80b8d57919d⟩ (by decide +kernel),
  checkedHints ⟨31804531573430, 9, 0x11e3095786d799e61f32b40420fcc70003d05f89b57edbe78fd19d⟩ (by decide +kernel),
  checkedHints ⟨31804547425052, 8, 0x5592a7bf1ad87b9e3bceac6fdbadff80255c2f23e0420fcc70003d057e7a7797479d9d⟩ (by decide +kernel),
  checkedHints ⟨31909956727149, 9, 0x2074b13025fb477bfca7774d6bdc2b572f82467aad83dfb75b03d987ef97d7b407b61b56b82cf9b24034ba39c72892402101e11e09a5d99d71a3bd4ed⟩ (by decide +kernel),
  checkedHints ⟨31911834553453, 8, 0x13fa327f3ec36a7493019eef76131b3ebdac363c80870003f86675c6d4e82485⟩ (by decide +kernel),
  checkedHints ⟨31914409855450, 8, 0x807d5d7ee6760278ecfaa487cea98e112015a88f9a7f09553eaf3a07d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank103 : List ProvedWord := [
  checkedHints ⟨31915466955203, 8, 0x1172237c18cf575218559b8657b3f4ce316968e3f47e178ecfaa487cea98e112015a88f9a7f0924aa9f5a9d⟩ (by decide +kernel),
  checkedHints ⟨31915483740523, 9, 0x80c5a0bbf34930092e095015cf38a599767d0ae39704e8b7aa883a3f0926f1d9f5490f9d531c22402b511f34fe104cf69553ea3bd⟩ (by decide +kernel),
  checkedHints ⟨31933460454629, 7, 0x99501bd09e5aabe60eab4d39ecbf857e124e49e40438001fc2499e67aed5⟩ (by decide +kernel),
  checkedHints ⟨31946662151911, 10, 0x1eeebb7eeb295d6deaed06f97e6309d416eeb036eafc6c030ae3d1fa01b4f16b0003fbab0c0d05d41ac3485⟩ (by decide +kernel),
  checkedHints ⟨31949474904427, 11, 0x40cb86164b7277ad15ff807ec7c4e892c2f0c75ee466e37616655bff9a49f671458abb63de681571acec9614129dde8b2eaea46a8a647f079ccc9e101ec931900b4c9e15ed022a33e9fc2e39fe1616a46d56672ff0b0abdb5da45bb3ae912e00a67a96c764f0cc82e35c7e179010e0007f0b2585c9d04c7545de9d⟩ (by decide +kernel),
  checkedHints ⟨31965592420718, 7, 0x40deadce8b8ebc68ca889e90f77ac02107e638cd0ee4000f19a82f2ef76d35⟩ (by decide +kernel),
  checkedHints ⟨31981779979719, 6, 0x22a58af9ef626ed771db0f8d54ce813e898ff530055534e0755597c47ad3f97479⟩ (by decide +kernel),
  checkedHints ⟨31982620183965, 8, 0x181ea2f903d45fb6d92a42c108cbf31b8545e49e40438001fc2498150680eeb5⟩ (by decide +kernel),
  checkedHints ⟨31982896230766, 9, 0x821730c35d171d60c83aad8e0759268ec2b0975e4dd30000b3ec76161605c764ca249008407847b0a752ea094ed⟩ (by decide +kernel),
  checkedHints ⟨31984186440043, 9, 0x400e84a863425cfa8ccb8e5e1b745e8d8319eaea430ab370caf67e99c62d2d1c7e8fc2f1d9f5490f9d531c22402b511f34fe1249559ed3ea3bd⟩ (by decide +kernel),
  checkedHints ⟨31989158728372, 8, 0x9fde52bad6fd9cf834f5853ac1ea0c2b8fc2d3d220000f69ea0ac2fcf35b1d⟩ (by decide +kernel),
  checkedHints ⟨31989681888156, 7, 0x174c058ae72a95580cf547b313576bd400297d76c2f4a249008407847b0d03edf5⟩ (by decide +kernel),
  checkedHints ⟨31997748641941, 8, 0x4b6e066a7bafdd4df65360477430ae3b9544c1720007b95617e7fb75aff5⟩ (by decide +kernel),
  checkedHints ⟨31998135780922, 8, 0x837bddf2f308906b77bb51edfbab3e0c8530d260e5124804203c23d12fbd03ec0db1d⟩ (by decide +kernel),
  checkedHints ⟨32006558092743, 8, 0x4f376678c840656e09ae5b9e4806974738e5124804203c23c12837c6b35⟩ (by decide +kernel),
  checkedHints ⟨32007918775581, 9, 0x8495aaadb7576b5b83ec7ba4fbe145ccd1f9789b51b3e35533a04fa263fd4c01554d381d5565f11eb4f8ed61d71a3bdb1d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank104 : List ProvedWord := [
  checkedHints ⟨32008419282381, 6, 0x1eee3dacaa8360615c70003d85f9eed65d⟩ (by decide +kernel),
  checkedHints ⟨32034508512493, 9, 0xc0f803ac956f5b7bc900d2e8e71f850272e0c98da7d6f5b7b2892402101e11fc2825c6def485⟩ (by decide +kernel),
  checkedHints ⟨32058380457639, 7, 0x7735c600da7c8ec0002a7ed3c5ab36ee60c2b8f47e80007c8eb0ff5d5d⟩ (by decide +kernel),
  checkedHints ⟨32059537635691, 12, 0x247fc00bac7fdcb7765687f21fc87f022633fde163ab0a0bab3b1bb45d80bd1d58ffb96eecaf276030a22f4976eae9760c309fd66f67fbab25d7d92ec66876993dd785c9b7ce0b8d71d0fd83340054f03c000feeac9e15858ea0bab3be5579⟩ (by decide +kernel),
  checkedHints ⟨32066464913127, 7, 0x807f3dc84ded5e10676b36ff5ca63e7bfcc22402b511f34f79d21b55485⟩ (by decide +kernel),
  checkedHints ⟨32067195770599, 9, 0x2011982a5b1fba806d3c5ac000feebf131dbeb55485⟩ (by decide +kernel),
  checkedHints ⟨32068123375979, 12, 0x10e170fb5e687d836c653213f7d17a49eeec1777574bb3eb077cb395bb93616d34913027863af0ac2acec6ed1760055c30a0964acef0ba2c97615da0c285596ec07bc9ddc62eaea5a5c3c2926b98ba9a903cdb1d93937320b8d71f85e40438001fc2c96178504acec75f2b9bde9d⟩ (by decide +kernel),
  checkedHints ⟨32068127560551, 12, 0x1004cb27f977277bb63ae1f60db81b02cb30b7d63a9ef6cbdf2ec650cac9d19593a8bd8ebddddd59e5967745a4de115db6566972b740f2dd8559d8ddd77397c4b80299ea5b1d92171ae38001ec9615677cac7505d6e4c7579⟩ (by decide +kernel),
  checkedHints ⟨32068127568235, 11, 0x70799595f308aed8eb2ddd9589177efab7400f2df858eac2acec6ee8b1d7ca909700533d4b63b27b7d7cc171ae38001ec9e15858eab3be5417579⟩ (by decide +kernel),
  checkedHints ⟨32072417294699, 12, 0x22029cde03d9695852ba263bffcae1f6bcd0fb06dd4e005347559d31da9b8dda2ec27bb3de89e8afb25f67bd8055c30a0964acee8b25d8e7015407b56bc9d875259b013ab8f93462d4b24034ba39c7615925d4d481e6d8ec9c9b008818f71ca249008407847b258504acec7531df2b9bde9d⟩ (by decide +kernel),
  checkedHints ⟨32094573277550, 9, 0x121b554f77daffb55189b925d77a80ed3592ec145d6c0f6abb09eeef580759268e5d7933b39e405e688fda7c359449201080f08f2ea09e5d01d4ed⟩ (by decide +kernel),
  checkedHints ⟨32103021097252, 11, 0x2013dddad7eeef5f2ec82c27664c35d164bbea8641d56c703ac9347615861af260002cfb1d8587b6165202e3c3564c00b85a78d59449201080f08f86ac29d4131d57931d⟩ (by decide +kernel),
  checkedHints ⟨32103025299822, 10, 0x1064ef5f2ec20b27515ded6c1080d674153ab0e8b2a4c2c2c0b8ec981083f31c000f415853ac755e5b931d⟩ (by decide +kernel),
  checkedHints ⟨32103159497582, 9, 0x113b2f3a2e3ac1fbc43d057bcbb0a930b0b02e3b260420fcc70003d05614ea1d77ac0d4ed⟩ (by decide +kernel),
  checkedHints ⟨32126415736044, 8, 0x8a5a4b4003aeb6927b945d8295d6d8655caa16fd739200aaf2021d5b40003d5b784121d75aed5⟩ (by decide +kernel),
  checkedHints ⟨32126417568998, 9, 0x8495d6de358655f3fb0b3655ae7b7ec0ace263bc8087eea0cd00153c0f0003fbaf0827fb43aeb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank105 : List ProvedWord := [
  checkedHints ⟨32126468884267, 7, 0x200b564aa9544c89a9a84d275a569a9720248c1e2740003e275134d56ae35⟩ (by decide +kernel),
  checkedHints ⟨32126530557095, 8, 0x27f75f514a8f981535c70c2b8e2d4000da7c33c000f16ac2536faeb5⟩ (by decide +kernel),
  checkedHints ⟨32126549691493, 8, 0x447cfbf4b08f7f2a80c343872a926b9c90f2021c47b0b5ed10001e8bdf85868243aeb5⟩ (by decide +kernel),
  checkedHints ⟨32128801395054, 9, 0x2a7fc43edab5aaa866f75fed8ebe4d85c01083f31c66f750ee54ff60cd00153c0f0003fba8cd4179769ad75⟩ (by decide +kernel),
  checkedHints ⟨32135007571399, 6, 0x846611a49ca679010e0007f088d04b35⟩ (by decide +kernel),
  checkedHints ⟨32135041011259, 8, 0xef7a62997d078bad19eef7683c1dca2ec38586f2021c000fe144a0ead5a9db1d⟩ (by decide +kernel),
  checkedHints ⟨32135057835835, 7, 0x44503570b0f24f2021c000fe124a256aeb5⟩ (by decide +kernel),
  checkedHints ⟨32135057839675, 9, 0x1095b5545c0b9161b544fe9581b0cb58bf25a77283b06ae161e49e40438001fc24944ed55abad679⟩ (by decide +kernel),
  checkedHints ⟨32135137265383, 9, 0x99624aeb6f5ac07eec4f7b7f6cbdff6c20b0615c7eea01b4f16b0003fbab0c0d0ea53485⟩ (by decide +kernel),
  checkedHints ⟨32135137265518, 9, 0x7faeed88d85960afe952e70ff6e56113a65f415860775417e7bfcca20bef50615c7e1eeaa980003fbaa0ac2f3ac3606875⟩ (by decide +kernel),
  checkedHints ⟨32135185527477, 8, 0x1b6e56e997f24474459a90a59d00b3d15f63bf385e47c22402b511f34f7e79ad55b1d⟩ (by decide +kernel),
  checkedHints ⟨32135186560813, 6, 0x21920c2b8e0007b0bf2c3485⟩ (by decide +kernel),
  checkedHints ⟨32135187538981, 8, 0x6db8b986fc951133f26fbe5cb9580615c70003d85f929bd3ac3485⟩ (by decide +kernel),
  checkedHints ⟨32135187624501, 6, 0x26b580615c70003d85f99edb1d⟩ (by decide +kernel),
  checkedHints ⟨32135193843381, 6, 0x40369f9f8c0003df9e6bb5485⟩ (by decide +kernel),
  checkedHints ⟨32135243845998, 7, 0x421e5ddf42f2e414c7745c7583c5eef9ed6e7c97c877a72da0f2dc000fee74179769ad75⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank106 : List ProvedWord := [
  checkedHints ⟨32135501532727, 11, 0x87d539d9541b43775d61a570fb06dc0d8197faeffd43f6068d61eeaa36fd6115d99b59ddffba2d26c1335c743f618d0134153c0f2892402101e11fdd58746fd55e43ae35⟩ (by decide +kernel),
  checkedHints ⟨32135502825191, 11, 0x1006bfecf7597b032bb2ad2fd82c16f87506dfedd6ba2d26c015b72ad3656ad82e3fbe2c60377f32ad721bb3945b40989eb2f7920a4f2021c000fe16159d04ff6af21d75ac75⟩ (by decide +kernel),
  checkedHints ⟨32135510771515, 9, 0x43319aecaa8fe3bb5d0dc696affc8ff85a88b86b467bbdda8f6070f7561959c4c779010fdd419a002a781e0007f75e14481f60688d⟩ (by decide +kernel),
  checkedHints ⟨32135510773307, 8, 0x2001c2c379010e0007f0a26bad4ec0db1d⟩ (by decide +kernel),
  checkedHints ⟨32135569493563, 10, 0x2009570fb06d8457666d677dfba2d26c0263fd5c3f3d21dcc830ae3f0bc80870003f858667746c0da9db1d⟩ (by decide +kernel),
  checkedHints ⟨32442514742509, 8, 0x10025397f87faccefced0b96d33c649e40438001fc24999d9ebfd679⟩ (by decide +kernel),
  checkedHints ⟨32447647915403, 10, 0x81f9c8fa268b42bbc7e5d4b50803f2e15ba279393ad3edbbbbe603c4f3d4355cd7e35b92e341aa265afe76358002a790d55f66b6e36ed60583a91a45323f838c506429869307e481cb92e053383cecbe71fa39449201080f08fe4a2486e4ed0d8ed⟩ (by decide +kernel),
  checkedHints ⟨32450416221421, 12, 0x1056dada137e57537bcd6b800272eb51af4139db43b2ebc900d2e8e71c07b000152f2a7ab59449201080f08f59d0490dd6d86ddaabbd⟩ (by decide +kernel),
  checkedHints ⟨32450869796077, 9, 0x812ca7c25397f86677e7486d56e85844a0b06f65ace3416d9f63f7f9e49e40438001fc24999df9d71a43679⟩ (by decide +kernel),
  checkedHints ⟨32451004013805, 9, 0x835bb919ba9b09b091f77c094e5fe19ebdbda1601bd96b11312663f60fdedef24f2021c000fe124ccecf59e7faed5⟩ (by decide +kernel),
  checkedHints ⟨32451071122669, 10, 0x3038d5f09ea5d72d86b50b5cbafdcaedb981af54be49a165afe7655ff0025e4ce4c8c81e658fc249ede979b67e0fdfe79279010e0007f0927b7b4290d9eb03abbd⟩ (by decide +kernel),
  checkedHints ⟨32452954687685, 8, 0x6aa94bf3ead00006d3e19e00078b57e4a6f76cd5⟩ (by decide +kernel),
  checkedHints ⟨32455284231397, 8, 0x92db5b53bb69b096c1353d57b5daed33c80870003f867ab8d04b2ed35⟩ (by decide +kernel),
  checkedHints ⟨32459712496533, 8, 0x58701ae80db0dbb400153f1b447b2892402101e11e53a555c6bd5⟩ (by decide +kernel),
  checkedHints ⟨32460478385782, 8, 0x594ca2e76b62bb72b269f31af5058c5c6bd05ed0ec09327571ccfd008818f71fba96d19fa0420fcc7eebed006d3ccfd0003fbaa0ac9dde9f5⟩ (by decide +kernel),
  checkedHints ⟨32460532493774, 8, 0x100668fcbb6f686a6ee26caae2e369e7adbd9f1aa99d027d131fea600aaa69c0eaab2f88f5a78f5a1b1dabbd⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank107 : List ProvedWord := [
  checkedHints ⟨32461842094317, 9, 0x103eb5b9d16d374d73d9d77f5b9e8094e5fe1f9da16649e40438001fc2499eb3c95569d4ed⟩ (by decide +kernel),
  checkedHints ⟨32461857819757, 8, 0x401e471db7b03ac9347e17930272e0c98da7d6f5b7b2892402101e11fc2826a7485⟩ (by decide +kernel),
  checkedHints ⟨32464828389613, 8, 0x843692a4aad6d9761859a4096c6c3aad34e7b2fe15f8493f3a0348e3d8dbc80870003f8493f3b3c95569d⟩ (by decide +kernel),
  checkedHints ⟨32466974969287, 7, 0x10107cbe59bf2e3d6d77137c5c6d3cf5b7b3e35533a04fa263fd4c01554d381d5565f11eb4f1eb1dabbd⟩ (by decide +kernel),
  checkedHints ⟨32470194984165, 7, 0x131a55f65bb9adb8d80f524d3a018e6c9cfb0b6f618571c000f611eafcb0d⟩ (by decide +kernel),
  checkedHints ⟨32470729758310, 8, 0x1419adfdabf2b30bfe7ebb66b6b3b009a052f414877fcdea08900ad447cd3f85e7586d55⟩ (by decide +kernel),
  checkedHints ⟨32471862753643, 10, 0xf085ff7c0a427f70d8da898ebbcd2ee9b536bb7ea7b1bb45df9581ad326a7ab3aebee9acf6abb65bbc9d8351ef59300003f853dea256763aef20ba07d⟩ (by decide +kernel),
  checkedHints ⟨32474458561709, 7, 0x24b29f094e5fe199daadd0b0aed56b61b009307eff3c93c80870003f849333ae3679⟩ (by decide +kernel),
  checkedHints ⟨32479521416503, 9, 0x8735c3edcac1b60067551f6394dc9efbbb616184112015a88f9a78f505d7def35e9d⟩ (by decide +kernel),
  checkedHints ⟨32479537796839, 6, 0x42daf2faced558df7e3759ed5fa36afd76acec08900ad447cd3eaab0d05d⟩ (by decide +kernel),
  checkedHints ⟨32480247957307, 8, 0x810f28ea2606651d01931b4f51d93f4876003c5f9db43b2892402101e11ea3b33ac207d⟩ (by decide +kernel),
  checkedHints ⟨32480247959099, 9, 0x20050ecceb0c064c6d3e874fb643b99416319c0002a781f9da5124804203c23e8766751207db1d⟩ (by decide +kernel),
  checkedHints ⟨32483048790199, 7, 0x40e1fe605d0b15afe445e4809a052f76dbc80870003f87f924fc679⟩ (by decide +kernel),
  checkedHints ⟨32483283377389, 7, 0x20009793393232079963f092724f2021c000fe124d0b03abbd⟩ (by decide +kernel),
  checkedHints ⟨32483702217965, 11, 0x76aab3b89e43c27f5ab4c7a9fcbb74f77ff01f015c86ee576dcce3c5fc91af4baf24034ba39c721a03d8b50f9a72f9da005c455dbe769af4bac2bb55aca249008407847ace90d04df5d6ddaabbd⟩ (by decide +kernel),
  checkedHints ⟨32483811858151, 9, 0x20e75b464a12804c704a8c8675d1f9300d28726e6758e49e106aca8aae8fc3c9bc767d5243e754c708900ad447cd3f84934282ef95e5d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank108 : List ProvedWord := [
  checkedHints ⟨32484122466487, 9, 0xfa607cee67da4e7c93fce4f72bd80d08b7f9312787e3fce758160adb97c93fce4f622c44c898e8ffccaf6f3d864ba90068e3f0ff39d40369ff4f97f3abb6cfb6f2021e57b066800a9e078001f9d787f924fc679⟩ (by decide +kernel),
  checkedHints ⟨32484742405357, 13, 0x21afe64c025c0277959d1dfbd171d6c9808b819c0e8e6bda1de4806974738e5d407b009cbe76a12cea26996769af687615daad65124804203c23d674ba82779a6a42b72bbd⟩ (by decide +kernel),
  checkedHints ⟨32487192791366, 8, 0x83980249f769ab4f7a6e05804969e80ba6bc90035b75ad3dbd4f2021ef7dfa86aa0007defbc373d04cf6b35⟩ (by decide +kernel),
  checkedHints ⟨32487381143701, 8, 0x47e9fa0da7e47ad559abf1803f3dcd55e4801e2fceb0003c7abf3b566af35⟩ (by decide +kernel),
  checkedHints ⟨32488302347191, 6, 0x496e1e40438001fc3435c6ad5⟩ (by decide +kernel),
  checkedHints ⟨32488355637427, 8, 0x200d40e72482b744b7760105d11ecda0001e89ddedf3e36da9f5⟩ (by decide +kernel),
  checkedHints ⟨32488501838775, 9, 0x4b5f00adb97f85de56aaf59ea22ccbb4b8dbfdcc4fb8ddc8d825504aa5cdefec2d7b2db31b5fb6045fdc1dbc80870003f87859eabd56aef3f1⟩ (by decide +kernel),
  checkedHints ⟨32491523015335, 8, 0x201be05006f5c6db45dad54017b6bb5e40438001fc2e34134356ad35⟩ (by decide +kernel),
  checkedHints ⟨32491722146743, 9, 0x8174ccfad56ad1e445b0bf680379be52a973c365d698ddcc8dd4d8210873bda72deead739518db7565124804203c23dfb5b9de6f95abf1⟩ (by decide +kernel),
  checkedHints ⟨32492596265911, 7, 0x65ba5ba5bb2afaee1b6132aedc9d9449201080f08f71b434aaad5⟩ (by decide +kernel),
  checkedHints ⟨32496176995747, 8, 0x139259bf74948033aa8fb1c13c393db0b5a22df7aa883a3f0f0a49bb41843278f31c0f308f9b4fe1c1dbc767d5243e754c708900ad447cd3f878504f35⟩ (by decide +kernel),
  checkedHints ⟨32497275536279, 11, 0x10997d6e4ec6ec26e46c19ad2b7bfb5ab81b0056dcbe49cea22c44be5f09317f707664ba90068e3f0bc80870003f84939d7e25360fae55c6d55⟩ (by decide +kernel),
  checkedHints ⟨32497275538291, 10, 0x407bc76617370924458c67aba90c2acdc32bd9fa6718b4b471fa3f0e1092307e179010e0007f0a2493f129b07d71bfbd⟩ (by decide +kernel),
  checkedHints ⟨32507911675275, 7, 0x8ca5a9a21fe4a240ce7096b39f921c944f36cb58752348a647f0718a0c8530d260fc9039725c0a67079d97ce3f472892402101e11fc944d0d⟩ (by decide +kernel),
  checkedHints ⟨32508012338571, 7, 0x844736cb5fcec3a91a45323f838c506429869307e481cb92e053383cecbe71fa39449201080f08fe4a2686af5⟩ (by decide +kernel),
  checkedHints ⟨32521667742917, 9, 0x3dbfbb7f4957cc00a9ae38615c716a0006d3e19e00078b5617e4fac0ecd5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank109 : List ProvedWord := [
  checkedHints ⟨32523786063261, 7, 0x92d5fbef2db2542a562ccbfde07bfc9513ac93c80870003f849342c0eeb5⟩ (by decide +kernel),
  checkedHints ⟨32523821649358, 7, 0x65b00440007a0bf3bbd6f965d⟩ (by decide +kernel),
  checkedHints ⟨32523862903351, 8, 0x10accc28aea77735b3ab71b04e80b8d71fba80007f7564b0a028aeb0d⟩ (by decide +kernel),
  checkedHints ⟨32523888385205, 5, 0x10da7e597dfc6555f4f97cbb4000f96afcf35⟩ (by decide +kernel),
  checkedHints ⟨32524957003214, 7, 0x203347e5cf7b4353771367983e35533a04fa263fd4c01554d381d5565f11eb4f3ded0d8ed⟩ (by decide +kernel),
  checkedHints ⟨32538820106421, 6, 0x426a7ba074f67bb13de3fec26893fcc0a96c724b8f4026814bc000ffe5f9f894d⟩ (by decide +kernel),
  checkedHints ⟨32538847612163, 8, 0x1092a63eca28e99a02e38c7020ba23d8430ae38001ec2f3af56dacd5⟩ (by decide +kernel),
  checkedHints ⟨32538887197861, 6, 0x22267e55b6e36fd01f17e7b902a5b1c920001efcfc6aab0d⟩ (by decide +kernel),
  checkedHints ⟨32539894134967, 5, 0x2d5c3e772fb8f445fd3e5f0003ff9f8f8d⟩ (by decide +kernel),
  checkedHints ⟨32555908730055, 7, 0xeb702552e5dbb7ab09f83a800a9ecda18571c000f6121a8366a9f5⟩ (by decide +kernel),
  checkedHints ⟨32555948082103, 5, 0x1079010e0007f0d0d71d⟩ (by decide +kernel),
  checkedHints ⟨32555998285255, 7, 0x98584216392545f4d801c7ea5a408983374738fc319810898e43cc60000f52bf0926057ed⟩ (by decide +kernel),
  checkedHints ⟨32555998317981, 9, 0x414b50a0d957edb4caf2f8e5f50b6db03656b6d32b2551a32b8dbf5cc0ec0e5e9253a99fc6d11ef24f2021c000fe124dd541b42eb5⟩ (by decide +kernel),
  checkedHints ⟨32556001372343, 5, 0x24e607392415b8001f7cf8de9d⟩ (by decide +kernel),
  checkedHints ⟨32556010569895, 8, 0x5cb0396f1a75abda9ddab6c72d755a6d3b6ad6172f6eac6b80c2b8e0007b080ebd5f1a02b0d⟩ (by decide +kernel),
  checkedHints ⟨32556012965319, 7, 0xfc9ab88ccf2021c000fe104fc7c6b35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank110 : List ProvedWord := [
  checkedHints ⟨32556014800327, 8, 0x10500b1963925e7dceefa6d4589d12447bbab7ed830d24f1a0aed5ed56d8f087ee33d3bc808705e80110b68e2e0054f03f8586827c6b35⟩ (by decide +kernel),
  checkedHints ⟨32556016897735, 7, 0x1022cd5b35445b0b9cc72f6eadfb66346575bb5babb57b55b600110b68e2e0054f03e6ab0df1bf1⟩ (by decide +kernel),
  checkedHints ⟨32556027612622, 7, 0x88320c43e87e27af50615c7e1220003d0561f3fb3574fd⟩ (by decide +kernel),
  checkedHints ⟨32556033904075, 5, 0x1012460e0007a266adb5⟩ (by decide +kernel),
  checkedHints ⟨32556033904078, 6, 0x88320dc5a0bf13d220003d05f3fb3574fd⟩ (by decide +kernel),
  checkedHints ⟨32556044126593, 8, 0x200a01d72bd376d795957fbb3a7df2fcf818571c000f617e6074074fab35⟩ (by decide +kernel),
  checkedHints ⟨32556045471175, 7, 0x8170f19080cadc135ce55c900d2e8e71ca24900840784782506b35⟩ (by decide +kernel),
  checkedHints ⟨32556081778119, 5, 0x48ccf2021c000fe104b8d⟩ (by decide +kernel),
  checkedHints ⟨32556146656183, 8, 0x77a0379d2bf1078e9ff8972b565d333e3c88b6160f4dc9ed573ec3cfb73dcc8d9e6048439ded396f5c9449201080f08f6e7eaef3f171d⟩ (by decide +kernel),
  checkedHints ⟨32556180210589, 7, 0x7da668b95ab07a6e7a6e059e6048439ded396f5c9449201080f08f6e7eab3571d⟩ (by decide +kernel),
  checkedHints ⟨32556313775559, 7, 0x13ccf19080cadc135cb73c900d2e8e71ca24900840784782506b35⟩ (by decide +kernel),
  checkedHints ⟨32556313906567, 10, 0x438b879e9b51702cba879116c2fe31e3210195b826b96e79201a5d1ce39449201080f08f04a0d1e79ab3571d⟩ (by decide +kernel),
  checkedHints ⟨32556939798711, 7, 0x200f9dcbe83d39d5eab544581557d45da0001ed575ea8bbd3bf1⟩ (by decide +kernel),
  checkedHints ⟨32557005046711, 8, 0x2017694f72dbd1d864ba90068e3f08f76f2021c57dd263a7a0007a6fbc24983ed0d71d⟩ (by decide +kernel),
  checkedHints ⟨32557071960499, 9, 0x116b831a44f4dc0b06ae161e49e40438001fc24944d0bad57aad5⟩ (by decide +kernel),
  checkedHints ⟨32557074875845, 8, 0x4061a5361b7ebb41b2fbe4efc4d4eb1b6eac32a28b41a471e26a740007a8d7e4a6e4eaf5eed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank111 : List ProvedWord := [
  checkedHints ⟨32557074886094, 8, 0x2998086e51bd3dc9d00e9ea0d61b13d15f611202107e638001e82a8deedc9d3deaf5⟩ (by decide +kernel),
  checkedHints ⟨32557075205515, 6, 0x125300001e89f1b7cdb5⟩ (by decide +kernel),
  checkedHints ⟨32573811136231, 9, 0x411b547dbb0e6fab5fd68690eff98350f56184170f521a8daa3ee86c01eb47e800153c5a8f561feb56b730615c7a3f40003e475847a90d49d79d⟩ (by decide +kernel),
  checkedHints ⟨32574029174503, 9, 0x94273fc290efb7bfe60d5c2b0c000a9e4378546d51f693b0a3b3e1dd584bac0c2b8f47e806d3c5ac000feeac24347acf579d⟩ (by decide +kernel),
  checkedHints ⟨32575677537517, 8, 0x196c0466e17e749301a2b7adbdbc80870003f8785f9d04b8dd6d⟩ (by decide +kernel),
  checkedHints ⟨32579059714243, 9, 0x125f66be07181b679db580171ae38001ec93def0d2aacd66af95⟩ (by decide +kernel),
  checkedHints ⟨32579825044381, 6, 0x800d238ef3d0000fceafcfb585d⟩ (by decide +kernel),
  checkedHints ⟨32579837627293, 7, 0x12136a6ae4d76dcc044bae60aa0365124804203c23dc6955a5d⟩ (by decide +kernel),
  checkedHints ⟨32581972263478, 8, 0x200e015ea6fb84f16f882cb776563c6094c702107e63e750000fcea8280de5df8c0d⟩ (by decide +kernel),
  checkedHints ⟨32582011329955, 9, 0x10ea0480e3412a97209d2af57922ab8501ec932b370aa602636d3f842acb7735b02638d5c204c738587077320c2b8fc2f2021c000fe161e15c682579⟩ (by decide +kernel),
  checkedHints ⟨32582502056235, 7, 0x21299c6f95d160c283b02636d3e6b765618571c000f6171be5405⟩ (by decide +kernel),
  checkedHints ⟨32582514641195, 10, 0x88445833e15407b9adb8dee620b003976104f9559f74599d1318cb4e16124f95954566e154c04c6da7f08559adcc830ae3f0bc80870003f8585c682507405a9d⟩ (by decide +kernel),
  checkedHints ⟨32582591846119, 9, 0x1076977efc537ec26fcac233054b63f75fe7b7d61ec2456f77b6dbd8006d3ceeb9da01b4f16b0003fba975fe785f8d55⟩ (by decide +kernel),
  checkedHints ⟨32582591973175, 7, 0x1007194d9be036aab0b1e300007f0b55586fc579⟩ (by decide +kernel),
  checkedHints ⟨32584133254381, 9, 0x2045701ace09e15dae8b32519b8524cda02639c35bd79010e0007f0f0a0971b4d485⟩ (by decide +kernel),
  checkedHints ⟨32584248663277, 9, 0x43ffe5af813d7fac8ba160491ab86b2eb3cc1d155c3c9913c80876de83456f4000f6def09267aff59e485⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank112 : List ProvedWord := [
  checkedHints ⟨32584265374951, 8, 0x65bdc40152d8e09e1726c8cdc29260d15bd6dede40438001fc3c2827e2e3485⟩ (by decide +kernel),
  checkedHints ⟨32584388073011, 9, 0x20698bcd9d61abb59176d60010cf00da7c35ded80007c35cea8976b3cad5⟩ (by decide +kernel),
  checkedHints ⟨32584388200247, 8, 0x8a3c0a3b00da7ef6c000fcebfd5c6bef579⟩ (by decide +kernel),
  checkedHints ⟨32584388203367, 8, 0x80b3a55745d3587d44d676c35a8ee8819d9f9ab19c000da7c33c000f13f7feab3a55405⟩ (by decide +kernel),
  checkedHints ⟨32584396456497, 8, 0x208d689b0b64be27ed2f79d6117f4fe650313031ee3e8a05c06b389fefd5b98000fcedf4561e15c6bd5⟩ (by decide +kernel),
  checkedHints ⟨32584396587815, 9, 0x100769c6ff5d16030e76a8ec0c2b8f4bd809fa0007f0ac2e37fa80a55579⟩ (by decide +kernel),
  checkedHints ⟨32584400786279, 10, 0x4d7f03df0d4d73d32ab8da6a1bb11b003ce013c2dcf44ff567dd1602c3aa14c079c71f85feb73d55f6c6c790d7c2acb76b3b46b272ecfe76c35a8ecfa82aa369e27e9449201080f08fe16e7bfd5c68269a955⟩ (by decide +kernel),
  checkedHints ⟨32584402747953, 8, 0x40233352152d8e89edf5c6ad561ec06a12e307a5edf37d5b98000fcedf8544b8d81bf1⟩ (by decide +kernel),
  checkedHints ⟨32584402883431, 8, 0x10a9d97fbb567587b61602ce955d174d60009fa0007f0bfd5674aa80bf1⟩ (by decide +kernel),
  checkedHints ⟨32584656492263, 5, 0x204d15bd0003f7b7fad35⟩ (by decide +kernel),
  checkedHints ⟨32584656618298, 8, 0x1ced9d887a9bedf7b044c2fb19b41d8d60efc278b7c4165bbb2b00841f98e0007a0b9d406a27caef5⟩ (by decide +kernel),
  checkedHints ⟨32584656622635, 9, 0x2079576ba2e9ade7eb5fa73f6d617d8cda0ecf6367ddaf1fee45cf313a09a2b7a0007ef6a267abb5b6be5405⟩ (by decide +kernel),
  checkedHints ⟨32584656623398, 8, 0x109676be3d40420fcc7c1d0000fc1d415dafc69abd5⟩ (by decide +kernel),
  checkedHints ⟨32584656623405, 6, 0x80fdedf00691c7c1d0000fc1d7e5dad35⟩ (by decide +kernel),
  checkedHints ⟨32584656635694, 7, 0x40deaed74580b46c3d40420fcc7c1d0000fc1d415daf2ed35⟩ (by decide +kernel),
  checkedHints ⟨32584656638766, 8, 0x8373a2c0580015c2930297a0b2ddd95bd40420fcc7c1dc6813f4000fc1d4151af76d35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank113 : List ProvedWord := [
  checkedHints ⟨32584656639534, 6, 0x40a9d20db9bd2ffdab688702107e63ef693456f4000fded415dad35⟩ (by decide +kernel),
  checkedHints ⟨32584656639546, 7, 0x86d3b59176d60d56d01083f31f3a80007e7541512ed679⟩ (by decide +kernel),
  checkedHints ⟨32584669074661, 10, 0x815700398e3fe681ace09e15da8efde8b02330273b61acbac3a00e3d6f77b79201a5d1ce3f0af9c0c98da7d6f77b65124804203c23f8504ff571b4d485⟩ (by decide +kernel),
  checkedHints ⟨32584669201335, 8, 0x100112eb982acb76036b98a249008407847f0ae34aaad5⟩ (by decide +kernel),
  checkedHints ⟨32584669221678, 10, 0x207edef079c026e7ab3eb73a2c058060e826d91afd72dcc46d5a03ce38f83a03dd8d82b553e6ce139c0054f14bc2acb774225f02c458ce03d4f1789fa5124804203c23f0751a824aaaaed35⟩ (by decide +kernel),
  checkedHints ⟨32584669221686, 10, 0x8dd0175675b9eb7203585a75b74236ae4d76dcc46c002a785596ed1adea9909fb83b2892402101e11f9d40695555df8bd5⟩ (by decide +kernel),
  checkedHints ⟨32584669221690, 9, 0x200e52f80054f0ab2ddcd6d1ac7aa6427ee0eca249008407847e754480d2aa07d⟩ (by decide +kernel),
  checkedHints ⟨32585398499691, 11, 0x4f2e0014c2acec75e106d8dd8cdf95802ce836f0ba2c97602c0061557d3ad018555f42acb7793b29045ddbe81fb2bd975752d2e1e14932954804fdedf40fd95ecba9a903cdb1d93937320b8d71f85e40438001fc2c96178504aceaf31d779⟩ (by decide +kernel),
  checkedHints ⟨32586208510503, 7, 0xb741ed0774ae405eed929879d16350c3f5618571c000f611e4056e579⟩ (by decide +kernel),
  checkedHints ⟨32586293412583, 8, 0x1267cbef564e6a1b00b4d11ff3dedec30ae38001ec2f3b3d7fac0d⟩ (by decide +kernel),
  checkedHints ⟨32586295483629, 9, 0x1068bb7735361361f785ca73f3d7b7bfd645d0b0947d44906bdbd841fc709241a86f44ea0fdedef24f2021c000fe124ccecf5feb3ced5⟩ (by decide +kernel),
  checkedHints ⟨32586297544935, 10, 0x803493af2f92785e74869f76ab722c739bb9bb8939da5d6436366037ae35bb73d62e705501ed5ac94c74702d3447925db7dbd992ea401a38fc2f2021c000fe124bceb8da1bfd679⟩ (by decide +kernel),
  checkedHints ⟨32586297610477, 9, 0x109ce6eeedeff591742c3ea24f6f607092437addb4eb24f2021c000fe124ccecf5feb3c955⟩ (by decide +kernel),
  checkedHints ⟨32586300883373, 7, 0x2027533afcb4fb8ed801bd7e5bb600007ccebf33d479eed⟩ (by decide +kernel),
  checkedHints ⟨32586540128823, 11, 0x233caafcd70105801cbb09557aaad75b745cd74d70572025432caddc6d73954377f50478f8559adab58266b8e5124804203c23d85c69555e75b405a9d⟩ (by decide +kernel),
  checkedHints ⟨32586540145211, 10, 0x19aefeec3e105801cbb095556ba2c2b9012a19656ee36b9caa1bb1da0ab35b56b46b04cd71ca249008407847b0b8d2aa02e35d9d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank114 : List ProvedWord := [
  checkedHints ⟨32586541177403, 8, 0x80d105801cbb0f9571ba2d9af2b26418571f85e40438001fc2c2e3507405a9d⟩ (by decide +kernel),
  checkedHints ⟨32586808316722, 11, 0x30382bad94160072ec29d5b97aaad767745a6606fcd70027501b5c88db730220aa9d66b6ad60360002cfb1d85858266b8e5124804203c23d853aa352aaf5767405⟩ (by decide +kernel),
  checkedHints ⟨32586808318514, 11, 0x303a6b82d300a1dd56b9ae9ae02e3cd6cf6806b0a75016b92ab00882aa750166b6ad6037b282c00e5d853ae8bba81335c72892402101e11ec29d40546adcbd5a9d⟩ (by decide +kernel),
  checkedHints ⟨32586808560443, 10, 0x10107ab971a1bb2ab11b3a78f905801cbb0f9501ba2c66986a6fcac044bae60ab35b01b04cd71ca249008407847b0b8d41d015b9a9d⟩ (by decide +kernel),
  checkedHints ⟨32586808564283, 11, 0x11ba9cf4b7c0eeab5939c0950cb2b701a83a02d721bb2ab082c00e5d87ca80dd1605612fb0d4df95d10266b8e5124804203c23d85c6a0e80adce35d9d⟩ (by decide +kernel),
  checkedHints ⟨32586808564523, 10, 0x40dcd5cab5d9d0dd88d95580d0d9a0b003976104f9556ba2c084c0956ac3537e57f50478f85501ee6b6ad645c192c1c62e4806974738ec2099ae39449201080f08f6104b8d41d016a75b9⟩ (by decide +kernel),
  checkedHints ⟨32586808564538, 11, 0x134656f6cfe8c83a1dd56b8cab77d07907806b0b5c88d95589d821364d01ac202d4da0ede5b282c00e5d853a80dd1775017006d3c2acd6d5ac1335c72892402101e11ec20353a80be55b9a9d⟩ (by decide +kernel),
  checkedHints ⟨32586808578862, 11, 0x200255ac04ea09ae557446caac4cc00111e9d4050aa03dcd6d5adb36ca0b00397614ea09d1652a901e71c761586c6c00059f63b0b0b04cd71ca249008407847b0a750480a8d5575b9⟩ (by decide +kernel),
  checkedHints ⟨32586808580654, 11, 0x805a6014121dd56b59f8aa00b8f35b00abed235614ea09016b92ab4cc00111e9d4050aa03dcd6d5adb36ca0b00397614ea09d1652a901e71c761586c6eea04cd71ca249008407847b0a750480a8d5b9d9d⟩ (by decide +kernel),
  checkedHints ⟨32587266171829, 10, 0x59419dcfc8eff25561d2b036f578d27ef8349923cbefd1dfbd164bbc21fff985bbb99b1e652690171df9f9eb27b9800bba3c9fbd2b681a5d1ce3f6f426ecbe6bd54c01b4f33b793f71ab6835e8001f9dbf6f5f961be63af0d⟩ (by decide +kernel),
  checkedHints ⟨32587282907829, 9, 0x3f5882cc3a55eaf86cdac680359d85f7e8efde8bc202e3fcf59309bb2f9af553006d3ccede4fdc6ada0d7a0007e76fdbd618eb7cc0d⟩ (by decide +kernel),
  checkedHints ⟨32587819402030, 8, 0x4094c9d479d1615261616f50615c74140841f98e0007a0ac29d6f9015b9⟩ (by decide +kernel),
  checkedHints ⟨32588157049499, 10, 0x2656d6daadc8b816cd735e55f11bebf7c26a9512bd6d844ab946a0d4199135ce5535d83b415426cd6d5ad1ac5ef089ee466c190a61a4c1ca249008407847a2426b8d2ab8d679⟩ (by decide +kernel),
  checkedHints ⟨32588158751640, 9, 0x4157d73fdca3519b09b0d7f5726bb11bca80088f86a1566b6ad67d4676aaf65124804203c23e1aa251a95541d⟩ (by decide +kernel),
  checkedHints ⟨32588159126429, 6, 0x442caa6bb11b1ea00d9d12e000465fb4f0aa5124804203c23dc6955⟩ (by decide +kernel),
  checkedHints ⟨32588159142620, 8, 0x21398aaeb6d56e05cf30056aa7cd9c273800a9e2978552892402101e11e8d4aab2eb35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank115 : List ProvedWord := [
  checkedHints ⟨32588159146525, 8, 0x4f691b16d05556b46b991449201080f08f2aae371ab35d9d⟩ (by decide +kernel),
  checkedHints ⟨32588409412845, 9, 0x80179b45e4f0cf591742ed7e55be19a2b80d67e484d9eba2c0037a0d426cb587723375379279010e0007f092426cf5a6b3cff5⟩ (by decide +kernel),
  checkedHints ⟨32588418909109, 10, 0xed7003505801cbb080dd160225d730559ad80d8266b8e5124804203c23d85c680adcaf37bd⟩ (by decide +kernel),
  checkedHints ⟨32588418911133, 10, 0x41ea1cd5cd2e9aec46caac4202aacfb9adb8db342540215c63e65c6b13105c6b3a15d8406808975cc1566b6036099ae39449201080f08f6171a0294eb737bd⟩ (by decide +kernel),
  checkedHints ⟨32588672746423, 10, 0x41ac74f497da6fbdeb157c02f776c2d5a82c0d03501507b436185d8dbfd43faa2f7bbb29d8566bcd0359d85feba2c0face7ca90b3ec708900ad447cd3d85fea0282ea4ebef579⟩ (by decide +kernel),
  checkedHints ⟨32588687364961, 11, 0x4035fe8be5b7957b9555ac0f76b43772bb11bd1a1b45f46b86d03da8f636682c00e5d841227fba2f245203ce38ec2a3b636016ced86b55ec1335c72892402101e11ec2a3a09017675675ea955⟩ (by decide +kernel),
  checkedHints ⟨32588687628829, 12, 0xd667433f1a0335ecf0df6751e07e07ef79e7ff80155d9f75b6ab702e45cf346b0f8c4e354a895eb6f5764a646a0053a8d6b9caa1bb35df9ff6b400a1beecf7ed63342540215c63e65c6b13105c6b3a15d855a8ed0559adab5a358266b8e5124804203c23d85c680a53a5571ab35a9d⟩ (by decide +kernel),
  checkedHints ⟨32588689458103, 8, 0x40c2ec6dfea1fd517bddd94ec2b35e681acec2ff5d1607d673e54859f638448056a23e69ec2ff501417579⟩ (by decide +kernel),
  checkedHints ⟨32588691538740, 8, 0x474c4a64eba2ca930b0b7a830ae3a0a0420fcc70003d05614ea02a8ebd5⟩ (by decide +kernel),
  checkedHints ⟨32588691555182, 8, 0x135fcb3e85c4a64eba2ca930b0b7a830ae3a0a0420fcc70003d05614ea02a8e955⟩ (by decide +kernel),
  checkedHints ⟨32588884476855, 5, 0x218d027e8001f83a3cc0d⟩ (by decide +kernel),
  checkedHints ⟨32588897059767, 7, 0x400319c0369e154a24900840784780d6e7eaad5⟩ (by decide +kernel),
  checkedHints ⟨32588899156919, 6, 0x83343cb0b99c0001e3cf95f8c0d⟩ (by decide +kernel),
  checkedHints ⟨32588943197111, 7, 0x13070cbe4a6ceba2c0c2b8e07e80007e756101527579⟩ (by decide +kernel),
  checkedHints ⟨32588953711514, 10, 0x80836f80665a9000b3ec7bcd002e7a77cda99ea21d931571ace39761497635533e5d2cd10980670a99cf915c59f639b9bd3f9d3c9cbe0365fd2e002d380153de2f9a7b0a02af37bd29d⟩ (by decide +kernel),
  checkedHints ⟨32588953959190, 10, 0x4f3ff097cf306fa79ff80545ef777ed79bd8ec34fec6b8da5a55c55c06b3a15f32e8bf50b00173d3be6d4cf510ec98ab8d671cbb0be549763107c5999ff2dba8213065bec756ee4dee64063f8ca26ce97bd552174b39b3ee7016098e0316e9d1a5b996fe5bb0a189b133c859f63e4d9b9bd3f9d3c9cbe0365fd2e002d380153de2f9a7b0be540529da9d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank116 : List ProvedWord := [
  checkedHints ⟨32588953973526, 9, 0x1117c00c8bd0df5577bbbcdec0ccb5200167d8f79a005cf4ef9b533d443b262ae359c72ec292ec6aa67cba59a21300ce15339f22b8b3ec73737a7f3a79397c06cbfa5c005a7002a7bc5f34f61405d9d29d⟩ (by decide +kernel),
  checkedHints ⟨32588955800330, 12, 0x956002ae4ea1dd0494eab580a507c0ab818f299851aa7529d04d72236556416c6deeef17decf74bb4ccf200223d3a80a15407b9adab5b66295480f38e3b0ac202d8d84575d5acf79ac2d9a12a010ae31f32e3589882e359d0aec29d400059f63b0b0b04cd71ca249008407847b0a75014128d4a75b9d9d⟩ (by decide +kernel),
  checkedHints ⟨32588955933468, 11, 0x223967e07394fab535d88d9558044b3ea750ab35b56b01b00073147c1da908aeba50b5480a2b8b3ec761c9b369da00638d217274bd26073171c63e0eb9d558cfeb5b9d39bd2e46676808ae2a78a5f34f614ea8d5b929da9d⟩ (by decide +kernel),
  checkedHints ⟨32588956044061, 10, 0x8039ca7dc6d2e9aec37623655621015567dcd6dc6d9a12a010ae31f32e3589882e359d0aec2034044bae60ab35b01b04cd71ca249008407847b0b8d014a75b9a9d⟩ (by decide +kernel),
  checkedHints ⟨32588956047901, 12, 0x5b3769e0135dd79aea703ea3e07ef725fb3dffe01b3eb73f5b55b81722e79fb60071b4bb5c86ecd765563ca88059adab5b8db342540215c63e65c6b13105c6b3a15d841335c72892402101e11ec20280d29d6e71ab35d9d⟩ (by decide +kernel),
  checkedHints ⟨32588956048141, 11, 0x20115c0656e09ae55ad2eece86ec46caac0adad216a9fecdacf55d56650ecc71d87f359a12a010ae31f32e3589882e359d0aec20956bf50478f85501ee6b6ad645c192c1c62e4806974738ec2099ae39449201080f08f6104b8d016976a75b9⟩ (by decide +kernel),
  checkedHints ⟨32588956048156, 11, 0x80237bbba5decf7ed6154397d3ad726bb11b2ab1080aa9d567dcd6d5af64cd0950085718f9971ac4c4171ace857614ea036ea02e00da78559adab58266b8e5124804203c23d8406a75015b929da9d⟩ (by decide +kernel),
  checkedHints ⟨32588956062486, 11, 0xa76097bbdda8f6abb81ec0a755ac073297c0694ed726bb11b2ab212f1f00501a79ff7c4a3e0298da03437deeef67b790110554ea02cd6d5ac06c22baead67bcd616cd0950085718f9971ac4c4171ace857614ea0002cfb1d85858266b8e5124804203c23d853a80a8d4a75b9d9d⟩ (by decide +kernel),
  checkedHints ⟨32588956062492, 11, 0x9d3700ab58d9fbde07a8fd9c20cf3dfdffc46c63688deeef67ba5d80e652f80dae4d76236556f20220aa9d4059adab580d84575d5acf79ac2d9a12a010ae31f32e3589882e359d0aec29d400059f63b0b0b04cd71ca249008407847b0a750151ab7253a07d⟩ (by decide +kernel),
  checkedHints ⟨32588956064284, 12, 0xcf406cfadcd56e05c8b9e60039c9d51ad726bb2ab00882aa750166b6ad6037b26684a8042b8c7ccb8d62620b8d6742bb0a75ba81335c72892402101e11ec29d40546adc94eb35a9d⟩ (by decide +kernel),
  checkedHints ⟨32607566824103, 6, 0x9b435c0615c769e80007b4f585ea94d⟩ (by decide +kernel),
  checkedHints ⟨32607573117165, 7, 0xda47aff4fd059f9ae607614471db7bc90f524c09a0aa82a78a5edbd81340a5e0007ff23d5f9eed⟩ (by decide +kernel),
  checkedHints ⟨32607689933461, 8, 0x42622ea117ea33b5622c2b57f82745ce54e98baa3caf3dca7400007dd5be57919df8e35⟩ (by decide +kernel),
  checkedHints ⟨32607690427281, 9, 0x1037999ff8972b562b75cbf75726d85a4ada12e31b46a0003d1375779be7e2bcb35⟩ (by decide +kernel),
  checkedHints ⟨32607990728251, 8, 0x8c5a53eec0cfce700153f87854490eca41c3c2b0c79010e0007f0f0a8979db1d⟩ (by decide +kernel),
  checkedHints ⟨32607990732343, 8, 0x1021e9ce002a7f090ede40438001fc2f3bc2bd5b1d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank117 : List ProvedWord := [
  checkedHints ⟨32608035541671, 9, 0x4026a86e95c3ec1b63528f8002a7b4f686b36ff58d273e0d355a1b030ae3b4f40003da7ac293a435eadf5⟩ (by decide +kernel),
  checkedHints ⟨32608049452603, 8, 0x107abe8a3e525690afc307f697da4dbb4675cc830ae3f0bc80870003f85878579d9edb1d⟩ (by decide +kernel),
  checkedHints ⟨32608053103979, 7, 0x8195115bd4f585d7dc759482a7bbdb0000fa9ef0ac99ed⟩ (by decide +kernel),
  checkedHints ⟨32608119494375, 5, 0x10ea002a7b368615c70003d8486875⟩ (by decide +kernel),
  checkedHints ⟨32608159389925, 7, 0x401ffaaa7dfafca76c2d31b273e0ffa0007ff2fcfc69a875⟩ (by decide +kernel),
  checkedHints ⟨32608166680295, 9, 0x40cc06aef08f579f645d0b32d6dc0d5b749552a64a6418571f85e40438001fc2c2491ebabae3679⟩ (by decide +kernel),
  checkedHints ⟨32608170804515, 9, 0x107eef1ff69bed97b96f43e626054d71c30ae3ef68001b4f8678001fbdac2f3ae35ea94d⟩ (by decide +kernel),
  checkedHints ⟨32608170874595, 5, 0x4030ae38001ec355679⟩ (by decide +kernel),
  checkedHints ⟨32608171071290, 6, 0x830f5fed3ac7a830ae3f0910001e82b0bcef35⟩ (by decide +kernel),
  checkedHints ⟨32608227965291, 8, 0x42bba9adaf69b22f697783c1c2a25177e56045c8996eecac6a0000fe1512b3b4d77905d⟩ (by decide +kernel),
  checkedHints ⟨32608361655611, 8, 0x4a5e0eb812460fc280007f0a8901a0ba07de9d⟩ (by decide +kernel),
  checkedHints ⟨32608386815719, 5, 0x6730112015a88f9a7d5505d⟩ (by decide +kernel),
  checkedHints ⟨32609025009963, 10, 0xc778faaedfaee05d6163768bbf2b2659f7c4ee17f1b63add5c160aed96eecac769923b4c9e1726c1925219227e85c6b8e0007b27856172740505dde579⟩ (by decide +kernel),
  checkedHints ⟨32609293318507, 10, 0x260f02ce82ec6ed177e56b9b6aef85ab651dcab5f7f59f82d7a4ba8bda5d85e6326b25d7d92ed731482e35c7c9a152d8e0007e4d64f0b1d567417779e9d⟩ (by decide +kernel),
  checkedHints ⟨32611981231031, 10, 0xe3700d5a3cad5116c2eab1b7c23cb7c7902ea8f3799b9ee6a6f79ab402baa210e77b4e5bdd5ae61309706fb89b1b4a249008407847dd56e6f919d5abf1⟩ (by decide +kernel),
  checkedHints ⟨32611985392567, 7, 0x40a2b33ed5a3cad56166d16d2cf80007dd5de6f95abf1⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank118 : List ProvedWord := [
  checkedHints ⟨32612036674279, 6, 0x537edcdd980003f977e34d779⟩ (by decide +kernel),
  checkedHints ⟨32612064809422, 6, 0x82b5c955ecbac1e471ec6ca249008407847f27fa955⟩ (by decide +kernel),
  checkedHints ⟨32612065287405, 7, 0x20b94e7e7ac8ba162260de81493e06f5aae49e40438001fc2499eb3ced5⟩ (by decide +kernel),
  checkedHints ⟨32612539228892, 7, 0x817599bd3f6fd620aaf7df98df6020aabd910001e829757e697479⟩ (by decide +kernel),
  checkedHints ⟨32641994067307, 5, 0x20e37f9ccec0c2b8e0007b0b8d79d⟩ (by decide +kernel),
  checkedHints ⟨32642248717606, 6, 0x801d649a3f265124804203c23c13f101d⟩ (by decide +kernel),
  checkedHints ⟨32642651542318, 10, 0x4abe9f7c05079d89812fbf7ba80eb7202ccbfc4c604d72556dcd937a603ce38f33bdd6c6c3b39e405e688fda7f7521d85124804203c23fbacce826ba80ed35⟩ (by decide +kernel),
  checkedHints ⟨32642651542326, 10, 0x1bcd97f8f6e9f7fe2556dcc0059eea21deeac2d3ac0369e10ee5fdc8ec389e6fa7418d4c967e23d69e5124804203c23c877bafc6babd501d⟩ (by decide +kernel),
  checkedHints ⟨32642651542330, 9, 0x4eaeb6f67eb92ab6e610f7756187673c80bcd11fb4feea43b0a249008407847f7599d44d7501d⟩ (by decide +kernel),
  checkedHints ⟨32644195250542, 8, 0x435a04d4f477ec9774d61922ebc9d8d9d9cf202f3447ed3e1aca24900840784797504f2ec75⟩ (by decide +kernel),
  checkedHints ⟨32644796674970, 6, 0x40190a61a4c1ca249008407847a24a7579⟩ (by decide +kernel),
  checkedHints ⟨32676156606011, 8, 0x100cb817e4b51277283b13a44a8b8160d5c2c3c93c80870003f849289a176aeb5⟩ (by decide +kernel),
  checkedHints ⟨32676168731879, 5, 0x434abd5b1d97c6a0003d87bb579⟩ (by decide +kernel),
  checkedHints ⟨32676168732103, 5, 0x434abd5b1d97c6a0003d87bb579⟩ (by decide +kernel),
  checkedHints ⟨32676173450695, 5, 0x4da8ccf2021c000fe104b35⟩ (by decide +kernel),
  checkedHints ⟨32676205366843, 7, 0x40646d6952e418cb7cee5176530b7de40438001fc289de56ae35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank119 : List ProvedWord := [
  checkedHints ⟨32676206890555, 7, 0x403b9b9ea2ec0e161bc80870003f851373d41db1d⟩ (by decide +kernel),
  checkedHints ⟨32676222142267, 7, 0xdb61cf92571ad1306d6952e488e914b07e164f24f2021c000fe124a256aeb5⟩ (by decide +kernel),
  checkedHints ⟨32676224697223, 7, 0x801b4f3ab54aaf35a2698d957bb613065f2e4082e88f0003de756a955f8e35⟩ (by decide +kernel),
  checkedHints ⟨32676224697667, 7, 0x1012ea1aa377cc2d350d44cf6f1a1aad1fd8923070003d134369ac76e35⟩ (by decide +kernel),
  checkedHints ⟨32676225570999, 8, 0x6cffd5241ee4df35811751fef7313ef6ac13a2e74a80054f1e75aa8105d11e0007bced0d5aa8bbf1⟩ (by decide +kernel),
  checkedHints ⟨32676226030279, 7, 0x800153c00a9ef3bfd604174478001ef3a43779b1d⟩ (by decide +kernel),
  checkedHints ⟨32676226273674, 8, 0x1453b416d2552e40e144cceca616f910001e82a25e756ac76e35⟩ (by decide +kernel),
  checkedHints ⟨32676226276237, 8, 0x4044ed3fa572a13a4aba54b904eba3933a4984346d3c000f99d7e56ae3581d⟩ (by decide +kernel),
  checkedHints ⟨32676235707319, 5, 0x4530236cb6c6a0003d8686bd5⟩ (by decide +kernel),
  checkedHints ⟨32676235708219, 5, 0x119a1a8000f6179d9ed⟩ (by decide +kernel),
  checkedHints ⟨32676235709803, 5, 0x10699a1a8000f6179d9ed⟩ (by decide +kernel),
  checkedHints ⟨32676235709899, 3, 0x11a8000f61⟩ (by decide +kernel),
  checkedHints ⟨32676235713422, 6, 0x400b8ec981083f31c000f415879adf5⟩ (by decide +kernel),
  checkedHints ⟨32676252788903, 7, 0x7eaeb25d872bd5c73a8665eff02eb497a36532fdd68d6bf780c2b8e0007b0a7694de1de9d⟩ (by decide +kernel),
  checkedHints ⟨32676255217847, 9, 0x111ffddf9cc1f1a1ee45d0b2eafe726c45e48002b81340a5fc2f2021c000fe1fe493f1817c6eb5⟩ (by decide +kernel),
  checkedHints ⟨32676257052855, 7, 0x928d997bf2542d312645e49e40438001fc249a14a6eb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank120 : List ProvedWord := [
  checkedHints ⟨32676257269939, 8, 0x18144f8634898160d5c2c3c93c80870003f849289a175aad5⟩ (by decide +kernel),
  checkedHints ⟨32676257403939, 9, 0x1269c8cf1af940f155614aff94a27eeb6e7b91892b8d619725bf42939d42f735566981ab85879279010e0007f09251342a0eeb501d⟩ (by decide +kernel),
  checkedHints ⟨32676258363575, 8, 0x915ab7d3a13addee2ec1ce82e002a7ca5e0417447ff204d02978001ffceef6f9f1bf1⟩ (by decide +kernel),
  checkedHints ⟨32676259039415, 8, 0x100669c7ad5ab5597b936e5ab3195275a54b972b026814bc000ffe56af8d29bf1⟩ (by decide +kernel),
  checkedHints ⟨32676260198583, 5, 0x496a5ae9ec4f7fb7ed0105d11f8ba92fa8b2dc000fc5ddde94d⟩ (by decide +kernel),
  checkedHints ⟨32676260348087, 6, 0x80358d056ec7fb07392415beef4082e88f0003f77b7cbd5⟩ (by decide +kernel),
  checkedHints ⟨32676273811001, 7, 0x87600e161bc80870003f851373d81db1d⟩ (by decide +kernel),
  checkedHints ⟨32676303144814, 7, 0x1000638c282ff37a830ae3f0910001e82b0bceb0d⟩ (by decide +kernel),
  checkedHints ⟨32676340862407, 6, 0x8c3646679010e0007f0824a6b8d⟩ (by decide +kernel),
  checkedHints ⟨32676349478187, 7, 0x424a98fb0c9752192c1c01a38ec3c3320c2b8fc2f2021c000fe16124bcee35⟩ (by decide +kernel),
  checkedHints ⟨32676353677774, 7, 0xdf48987a830ae3f0b4f4880003da7a82b0c76e35⟩ (by decide +kernel),
  checkedHints ⟨32676353678761, 4, 0x20615c70003d85f9⟩ (by decide +kernel),
  checkedHints ⟨32676358659329, 8, 0x426b84e81a471d12248c1c000f44bf2e366af358ed⟩ (by decide +kernel),
  checkedHints ⟨32676359702587, 7, 0x218569912b5687bb6b012460e0007a25e756acf373d⟩ (by decide +kernel),
  checkedHints ⟨32676359768987, 6, 0x406999f11333b12460e0007a25e756acd5⟩ (by decide +kernel),
  checkedHints ⟨32676359772827, 8, 0x428800a9f33adbec86c6999f11333b12460e0007a25e7777b3ccd5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank121 : List ProvedWord := [
  checkedHints ⟨32676359969230, 6, 0x40386676440007a0af3b7ce35⟩ (by decide +kernel),
  checkedHints ⟨32676405740471, 9, 0x13a98e30f255bbe0ce7f4a8cef972b56bcc0b3372c280f553f5c892faadcb0bdcef325acaab90064bdb91e77cc1210e77b4e5bd725124804203c23db9fabf119d71d⟩ (by decide +kernel),
  checkedHints ⟨32676409902007, 6, 0x22b545667c795e585a75593cdf2635f3dc80007df3bcaf3f1⟩ (by decide +kernel),
  checkedHints ⟨32676439294877, 8, 0x8f40f4dcf4dc0b96b2aae40192f6e479df3048439ded396f5c9449201080f08f6e7eab3571d⟩ (by decide +kernel),
  checkedHints ⟨32676489534347, 10, 0x21de4ffb4c65edd2b31c6d4b75fc53d939fca4af2441d3f8f5c9fe5255beba54b976ec32af1ea26c9801e6e8e71f93265e982222219e297f8f59b401a4a583b26072e4b814ce0f3b2f9c7e8e5124804203c23f928921a5556aeb5⟩ (by decide +kernel),
  checkedHints ⟨32676492876547, 9, 0x1b9f0626b9eb73a369374d6d3e11306952e412460e0007a255756afc6facf6cd5⟩ (by decide +kernel),
  checkedHints ⟨32676497922958, 8, 0x5330572090eb2abbeb06a4422a3966f261a58336c76a4d2da5ae90059f63b241393663471694661a46918ce3143af6f217347c8fc99480a244f2c218f71dd2acfd549541a7cde5fbcc15f4aa5c9449201080f08fd2bb2413cd5b9⟩ (by decide +kernel),
  checkedHints ⟨32676556151173, 10, 0x10f1f373428dbfd7d64abaefeb78d6058ae43adb98001e6e8e71f93265e982222219e297f8f40e5c970299c1e765f38fd1ca249008407847f2486d0bcd6faeb5⟩ (by decide +kernel),
  checkedHints ⟨32676560050309, 8, 0x6dbbd7ffb7c0002a78001e435f90ea5379aeb5⟩ (by decide +kernel),
  checkedHints ⟨32676572830980, 8, 0x102ea6e7cfee4dfc63974c6ae5b9e4806974738e5124804203c23c137d79779ab35⟩ (by decide +kernel),
  checkedHints ⟨32676572859847, 6, 0xe35d5020485b750873bda72dc135ce4806974738e5124804203c23c12dcb35⟩ (by decide +kernel),
  checkedHints ⟨32676572892397, 6, 0x4eae03ac9347e4ca2490084078478243aeb5⟩ (by decide +kernel),
  checkedHints ⟨32676593899687, 7, 0x400000a9fb4f0003ffafc69a875⟩ (by decide +kernel),
  checkedHints ⟨32676606483874, 6, 0x1ba9a40759268e89e4c190a61a4c1ca249008407847a2413f1⟩ (by decide +kernel),
  checkedHints ⟨32676667412023, 11, 0x97d3970f515cfd5caa0da1bbaeb84c02957f4a836f0fb7ab0042bfd521d80d765f359feabefd49bd1b66bea21d51b7ebfab08e9d2ecd095171c638266b8e43a1c4f37d3a0c6a64b3f11eb4f2892402101e11e43ac37c80abc875b1d⟩ (by decide +kernel),
  checkedHints ⟨32676676372019, 8, 0x432d47be7bf12df035b6e7bc28941dd35d9838586f2021c000fe144eb6dcf7cabd5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank122 : List ProvedWord := [
  checkedHints ⟨32676693431863, 7, 0x209d0348e3d8dbc80870003f849302ad5b1d⟩ (by decide +kernel),
  checkedHints ⟨32676700227939, 7, 0x20654c9e106dd1b8eb1a40da498255c3ee64171ae3f0bc80870003f85920da099ed⟩ (by decide +kernel),
  checkedHints ⟨32676707921521, 6, 0x2184248c1f85e40438001fc289b1d81d⟩ (by decide +kernel),
  checkedHints ⟨32676709156663, 6, 0x6fa7ec1449201080f08fbe6baad5⟩ (by decide +kernel),
  checkedHints ⟨32676710188582, 9, 0x171f832babbd6dd36a2c1f5526e7b646679010e0007f08274fda6bcd5eae35⟩ (by decide +kernel),
  checkedHints ⟨32676710190443, 6, 0x855070b0de40438001fc28904d35⟩ (by decide +kernel),
  checkedHints ⟨32676710192954, 5, 0x81c2c379010e0007f0a26f9⟩ (by decide +kernel),
  checkedHints ⟨32676710204275, 7, 0x84e700153f851243b0e161bc80870003f8512f3b73d⟩ (by decide +kernel),
  checkedHints ⟨32676735372859, 9, 0x106a097b8435a67fda8f7724a8ecc6b3f0befd49b82c04c7fab8584877320c2b8fc2f2021c000fe16199dd1a07db1d⟩ (by decide +kernel),
  checkedHints ⟨32676742693947, 8, 0x7cb73df1120fa8f6f9a8dfd586541e5ba250761449201080f08f44f9503ec76e35⟩ (by decide +kernel),
  checkedHints ⟨32676743220587, 7, 0x87b6b3e0258779d1b8eb3cc64806974738ec21449201080f08f44827cad35⟩ (by decide +kernel),
  checkedHints ⟨32676759553843, 7, 0x20dc348b1ac30791c7b1b2892402101e11fc944ad5b1d⟩ (by decide +kernel),
  checkedHints ⟨32676768386411, 7, 0x2457065439704b0e8dc7599201a5d1ce3b08171d932892402101e11ec2099ed⟩ (by decide +kernel),
  checkedHints ⟨32676768665203, 9, 0x48ef51255c3ec1b651997f8697da4de8dcc829031f8673800a9fc2c243b990615c7e179010e0007f0b0bcecf6bd5b1d⟩ (by decide +kernel),
  checkedHints ⟨32676768728631, 10, 0x944523ab3ffd29edeafa28f9495a42bf0d0d06da5f693789a3bda570fb06d823690f10f236b5529ee6414818fc339c0054fe16121dcc830ae3f0bc80870003f8585e7686bd59edb1d⟩ (by decide +kernel),
  checkedHints ⟨32676768909082, 7, 0x7133d5f451f292b4857e1e6b4bed26c187aff69d652c698487733b990615c7e179010e0007f0b0bcef359ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank123 : List ProvedWord := [
  checkedHints ⟨32676768910699, 8, 0x3448433e394acc0215d8413c34bef46c386676553ce9264c61a50984a58d3083feccee6418571f85e40438001fc2c2f3a099ed⟩ (by decide +kernel),
  checkedHints ⟨32676769169675, 8, 0x200654456fc2e3492c31d6348a4f2021c000fe16104b8d9ed⟩ (by decide +kernel),
  checkedHints ⟨32676769172921, 4, 0x4a4f2021c000fe161⟩ (by decide +kernel),
  checkedHints ⟨32676769176026, 4, 0x4a4f2021c000fe161⟩ (by decide +kernel),
  checkedHints ⟨32676808609489, 8, 0x1a180387e2a2e85dd584248c1f85e40438001fc289f8b35b1d81d⟩ (by decide +kernel),
  checkedHints ⟨32676819048167, 9, 0x24a65f495d5dec607cfd3fc322d45e4a6418571f85e40438001fc2c249a17fb586eb5⟩ (by decide +kernel),
  checkedHints ⟨32676835821287, 8, 0x40694c830ae3f0bc80870003f858412f575ab0d⟩ (by decide +kernel),
  checkedHints ⟨32676886090885, 8, 0x100093abbc2c3545c8b0325d4864b070068e3b0f0cc830ae3f0bc80870003f858493abae3679⟩ (by decide +kernel),
  checkedHints ⟨32676886152119, 8, 0x8192990615c7e179010e0007f0b0925eaeb5fed⟩ (by decide +kernel),
  checkedHints ⟨32676886153015, 9, 0x20192990615c7e179010e0007f0b0925e75eaeb5fed⟩ (by decide +kernel),
  checkedHints ⟨32676886155959, 7, 0x2070eb591742cc94c830ae3f0bc80870003f858493ad679⟩ (by decide +kernel),
  checkedHints ⟨32676886156855, 8, 0x87f322d45d0b0c94c830ae3f0bc80870003f858492f3bad679⟩ (by decide +kernel),
  checkedHints ⟨32677322664371, 10, 0xb8f40c74e19ef0ec38746c976025cc249e9b81792990615c7e179010e0007f0b0926854edfdef4eeb5⟩ (by decide +kernel),
  checkedHints ⟨32677324699831, 8, 0x6532775af57af930237f3a364bb00ce767e23dc7a7db22c5e6a8f936112015a88f9a788bfca76f0ef8d⟩ (by decide +kernel),
  checkedHints ⟨32677592086711, 8, 0x83568c4edf3cff9576d7a8bd5eb04608e84bae388a0105d11febeb369162f3547c9b08900ad447cd3c45ddea76f0ef8d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
def completeCatalogue : Dictionary :=
(fork 31784492862779
(fork 28384608853387
(fork 24906606249703
(fork 16051579748791
(fork 14996770018094
(fork 12701441304759
(fork 8147239012039
(fork 7813696174263
(fork 7498385009047
(chosenBounds [(bank0,0),(bank0,1),(bank0,2),(bank0,3),(bank0,4),(bank0,5),(bank0,6),(bank0,7)])
(chosenBounds [(bank0,8),(bank0,9),(bank0,10),(bank0,11),(bank0,12),(bank0,13),(bank0,14),(bank0,15)]))
(fork 7951136897479
(chosenBounds [(bank1,0),(bank1,1),(bank1,2),(bank1,3),(bank1,4),(bank1,5),(bank1,6)])
(chosenBounds [(bank1,7),(bank1,8),(bank1,9),(bank1,10),(bank1,11),(bank1,12),(bank1,13),(bank1,14)])))
(fork 12453838394939
(fork 11941525597421
(chosenBounds [(bank1,15),(bank2,0),(bank2,1),(bank2,2),(bank2,3),(bank2,4),(bank2,5),(bank2,6)])
(chosenBounds [(bank2,7),(bank2,8),(bank2,9),(bank2,10),(bank2,11),(bank2,12),(bank2,13),(bank2,15)]))
(fork 12542301705959
(chosenBounds [(bank2,15),(bank2,14),(bank3,0),(bank3,1),(bank3,2),(bank3,3),(bank3,4)])
(chosenBounds [(bank3,5),(bank3,6),(bank3,7),(bank3,8),(bank3,9),(bank3,10),(bank3,11),(bank3,12)]))))
(fork 14411999163451
(fork 13431239017399
(fork 12765865814199
(chosenBounds [(bank3,13),(bank3,14),(bank3,15),(bank4,0),(bank4,1),(bank4,2),(bank4,3)])
(chosenBounds [(bank4,4),(bank4,5),(bank4,6),(bank4,7),(bank4,8),(bank4,9),(bank4,10),(bank3,13)]))
(fork 14208530912999
(chosenBounds [(bank4,11),(bank4,12),(bank4,13),(bank4,15),(bank5,1),(bank5,2),(bank5,4),(bank5,3)])
(chosenBounds [(bank4,14),(bank5,5),(bank5,6),(bank5,7),(bank5,8),(bank5,9),(bank5,10),(bank5,11)])))
(fork 14750744319719
(fork 14750551971559
(chosenBounds [(bank5,12),(bank5,13),(bank5,14),(bank5,15),(bank6,0),(bank6,1),(bank6,2),(bank6,3)])
(chosenBounds [(bank6,4),(bank6,5),(bank6,6),(bank6,7),(bank5,15),(bank6,8)]))
(fork 14952066037942
(chosenBounds [(bank6,9),(bank6,10),(bank6,12),(bank6,11),(bank6,13),(bank6,14),(bank6,15)])
(chosenBounds [(bank7,0),(bank7,1),(bank6,11),(bank7,3),(bank7,2),(bank7,4),(bank7,5),(bank7,6)])))))
(fork 15833621882219
(fork 15178990777399
(fork 15148926002491
(fork 15130727565115
(chosenBounds [(bank7,7),(bank7,8),(bank7,9),(bank7,10),(bank7,11),(bank7,12),(bank7,13),(bank7,15)])
(chosenBounds [(bank7,14),(bank8,0),(bank8,1),(bank8,2),(bank8,3),(bank8,4),(bank8,5),(bank8,6)]))
(fork 15178475003053
(chosenBounds [(bank8,7),(bank8,8),(bank8,9),(bank7,14),(bank8,10),(bank8,11),(bank8,12),(bank8,13)])
(chosenBounds [(bank8,14),(bank8,15),(bank9,0),(bank9,1),(bank9,2),(bank9,4),(bank9,3),(bank9,5)])))
(fork 15627392348526
(fork 15179025942247
(chosenBounds [(bank9,6),(bank9,7),(bank9,3),(bank9,8),(bank9,9),(bank9,10)])
(chosenBounds [(bank5,0),(bank9,11),(bank9,12),(bank9,13),(bank10,0)]))
(fork 15646936859575
(chosenBounds [(bank10,1),(bank10,2),(bank10,3),(bank10,4),(bank9,15),(bank10,5),(bank9,14)])
(chosenBounds [(bank10,6),(bank10,7),(bank10,9),(bank10,10),(bank10,11),(bank10,15),(bank10,14)]))))
(fork 15900200273767
(fork 15891768675229
(fork 15865700091623
(chosenBounds [(bank11,0),(bank11,1),(bank4,13),(bank11,2),(bank11,3),(bank11,4),(bank11,5),(bank11,6)])
(chosenBounds [(bank11,7),(bank11,8),(bank11,9),(bank11,10),(bank11,11),(bank9,14),(bank11,12),(bank11,13)]))
(fork 15900193982311
(chosenBounds [(bank11,14),(bank11,15),(bank12,0),(bank12,1),(bank12,2),(bank12,3),(bank10,12)])
(chosenBounds [(bank10,12),(bank10,13),(bank12,4),(bank12,5)])))
(fork 15902265460535
(fork 15902140335982
(chosenBounds [(bank12,6),(bank12,7),(bank12,8),(bank12,9),(bank12,10),(bank12,11),(bank12,12),(bank12,13)])
(chosenBounds [(bank12,14),(bank12,15),(bank13,0),(bank13,1),(bank13,2),(bank13,3),(bank13,4)]))
(fork 15991564737773
(chosenBounds [(bank13,5),(bank13,6),(bank13,7),(bank13,8),(bank13,9),(bank13,10),(bank13,11),(bank13,12)])
(chosenBounds [(bank13,13),(bank13,14),(bank13,15),(bank14,0),(bank14,1),(bank14,2)]))))))
(fork 23010349161709
(fork 16322398337485
(fork 16293404289437
(fork 16292328311709
(fork 16261910824679
(chosenBounds [(bank14,3),(bank14,4),(bank14,5),(bank14,6),(bank14,7),(bank14,8),(bank14,9),(bank14,10)])
(chosenBounds [(bank14,11),(bank14,12),(bank14,14),(bank14,15),(bank15,0),(bank10,8),(bank15,2),(bank15,1)]))
(fork 16292328319771
(chosenBounds [(bank15,3),(bank15,4),(bank15,5),(bank15,6),(bank15,7),(bank15,8),(bank15,9),(bank15,10)])
(chosenBounds [(bank15,1),(bank15,11),(bank15,12),(bank15,13),(bank15,14),(bank15,15),(bank16,0),(bank16,1)])))
(fork 16294477966734
(fork 16294345777591
(chosenBounds [(bank16,0),(bank16,2),(bank16,3),(bank16,4),(bank16,5)])
(chosenBounds [(bank16,6),(bank16,7),(bank16,8),(bank16,9),(bank16,10),(bank16,11)]))
(fork 16304085535645
(chosenBounds [(bank16,12),(bank16,13),(bank16,14),(bank16,15),(bank17,0),(bank17,1),(bank17,2)])
(chosenBounds [(bank17,3),(bank17,4),(bank17,5),(bank17,6),(bank17,8),(bank17,9),(bank17,7),(bank17,10)]))))
(fork 21334200288999
(fork 16338355104539
(fork 16338248961479
(chosenBounds [(bank17,11),(bank17,13),(bank17,14),(bank17,15),(bank18,0),(bank18,1),(bank18,2),(bank18,3)])
(chosenBounds [(bank18,4),(bank18,5),(bank18,6),(bank18,7),(bank17,12),(bank14,13),(bank18,8)]))
(fork 19421060795293
(chosenBounds [(bank14,13),(bank18,9),(bank18,10),(bank18,11),(bank18,12),(bank18,13),(bank18,14),(bank18,15)])
(chosenBounds [(bank19,0),(bank19,1),(bank19,2),(bank19,4),(bank19,3),(bank19,5),(bank19,6),(bank19,7)])))
(fork 21608361106669
(fork 21504124388279
(chosenBounds [(bank19,10),(bank19,11),(bank19,12),(bank19,13),(bank19,14),(bank19,15),(bank20,0),(bank20,1)])
(chosenBounds [(bank20,2),(bank20,3),(bank20,4),(bank20,5),(bank20,6),(bank20,7),(bank20,8)]))
(fork 22736507112349
(chosenBounds [(bank20,9),(bank20,10),(bank19,9),(bank20,11),(bank20,12),(bank20,13),(bank20,14),(bank20,15)])
(chosenBounds [(bank21,0),(bank21,1),(bank21,2),(bank21,3),(bank21,4),(bank21,5),(bank21,6),(bank21,7)])))))
(fork 24442753060411
(fork 23819105239965
(fork 23791726364471
(fork 23689270729965
(chosenBounds [(bank21,8),(bank21,10),(bank21,12),(bank21,9),(bank21,14),(bank21,13),(bank21,15)])
(chosenBounds [(bank22,0),(bank22,2),(bank22,1),(bank22,3),(bank22,5),(bank22,6),(bank22,7)]))
(fork 23818039856023
(chosenBounds [(bank22,7),(bank22,8),(bank22,9),(bank22,10),(bank22,6),(bank22,11),(bank22,12)])
(chosenBounds [(bank23,0),(bank21,13),(bank23,1),(bank22,5),(bank23,2),(bank23,3),(bank22,14)])))
(fork 23880797328055
(fork 23833871256477
(chosenBounds [(bank22,15),(bank23,4),(bank23,5),(bank21,11),(bank23,6)])
(chosenBounds [(bank23,5),(bank21,11),(bank23,7),(bank23,8),(bank23,9),(bank23,10),(bank23,11),(bank23,12)]))
(fork 23882514635659
(chosenBounds [(bank22,12),(bank22,4),(bank23,13),(bank23,14),(bank22,13)])
(chosenBounds [(bank23,15),(bank24,0),(bank24,1),(bank24,2),(bank24,3),(bank24,4),(bank24,5),(bank24,6)]))))
(fork 24698350626155
(fork 24696278107963
(fork 24685595816302
(chosenBounds [(bank24,9),(bank24,10),(bank24,7),(bank24,11),(bank25,0),(bank24,14),(bank25,1)])
(chosenBounds [(bank25,2),(bank24,12),(bank25,3),(bank25,4),(bank25,5),(bank24,13),(bank25,6)]))
(fork 24696293303655
(chosenBounds [(bank24,14),(bank25,7),(bank25,9),(bank25,8),(bank24,15)])
(chosenBounds [(bank24,15),(bank25,7),(bank25,8),(bank25,10),(bank25,11),(bank25,12),(bank25,13),(bank25,14)])))
(fork 24861716908957
(fork 24797292399511
(chosenBounds [(bank25,15),(bank24,8),(bank26,0),(bank26,1),(bank26,3),(bank26,4),(bank26,5),(bank26,6)])
(chosenBounds [(bank26,8),(bank26,7),(bank26,12),(bank26,13),(bank26,11),(bank26,14),(bank26,15)]))
(fork 24865744162029
(chosenBounds [(bank26,14),(bank26,11),(bank27,0),(bank26,10),(bank27,1),(bank26,7)])
(chosenBounds [(bank26,2),(bank27,2),(bank27,3),(bank27,4),(bank27,5),(bank27,7),(bank27,10)])))))))
(fork 25181714725421
(fork 25181413649463
(fork 25166681806567
(fork 25084603411918
(fork 24966769281499
(fork 24907710205660
(chosenBounds [(bank27,11),(bank27,6),(bank27,13),(bank27,9),(bank27,8)])
(chosenBounds [(bank27,14),(bank27,12),(bank27,15),(bank28,0),(bank28,1),(bank28,2),(bank28,3)]))
(fork 24968816730349
(chosenBounds [(bank28,5),(bank28,6),(bank28,4),(bank26,9),(bank28,7),(bank28,8)])
(chosenBounds [(bank28,9),(bank26,10),(bank28,11),(bank28,12),(bank28,10),(bank26,2)])))
(fork 25154445915559
(fork 25090302621851
(chosenBounds [(bank28,13),(bank28,15),(bank28,14),(bank29,0),(bank29,1),(bank29,2),(bank29,3)])
(chosenBounds [(bank29,4),(bank29,5),(bank29,6),(bank29,7),(bank29,8),(bank29,9),(bank29,10)]))
(fork 25158637131491
(chosenBounds [(bank29,11),(bank29,12),(bank29,13),(bank29,14),(bank29,15),(bank30,0),(bank30,1)])
(chosenBounds [(bank30,2),(bank30,3),(bank30,4),(bank30,5),(bank30,7),(bank30,6),(bank24,12),(bank30,8)]))))
(fork 25177487838011
(fork 25177424409837
(fork 25177186043623
(chosenBounds [(bank30,9),(bank30,10),(bank30,11),(bank30,13),(bank26,2),(bank24,13)])
(chosenBounds [(bank30,14),(bank30,15),(bank31,0),(bank24,15),(bank31,1),(bank31,2),(bank31,3)]))
(fork 25177454414747
(chosenBounds [(bank31,5),(bank31,4),(bank31,6),(bank31,7),(bank31,9),(bank31,10)])
(chosenBounds [(bank31,8),(bank31,11),(bank31,12),(bank31,13),(bank31,14),(bank31,15),(bank32,0)])))
(fork 25179326203747
(fork 25179303458029
(chosenBounds [(bank32,0),(bank32,1),(bank32,2),(bank32,3),(bank32,4)])
(chosenBounds [(bank32,5),(bank32,6),(bank32,7),(bank32,8),(bank32,9),(bank32,10),(bank32,11),(bank32,12)]))
(fork 25181405161655
(chosenBounds [(bank32,9),(bank32,13),(bank32,14),(bank32,15),(bank33,0),(bank33,1),(bank33,2)])
(chosenBounds [(bank33,3),(bank33,4),(bank33,5),(bank33,6),(bank33,7),(bank33,8),(bank33,9),(bank33,10)])))))
(fork 25181455129837
(fork 25181422028515
(fork 25181421375035
(fork 25181417244391
(chosenBounds [(bank33,9),(bank33,12),(bank33,11),(bank33,13),(bank33,14),(bank33,15),(bank30,6)])
(chosenBounds [(bank30,12),(bank30,6),(bank33,14),(bank34,0),(bank34,1)]))
(fork 25181421906103
(chosenBounds [(bank34,2),(bank34,3),(bank34,4),(bank34,5),(bank34,9),(bank34,7)])
(chosenBounds [(bank34,10),(bank34,11),(bank34,12),(bank34,13),(bank34,14)])))
(fork 25181423535975
(fork 25181422037143
(chosenBounds [(bank33,8),(bank34,8),(bank34,15),(bank35,0),(bank34,14),(bank35,1),(bank35,2)])
(chosenBounds [(bank35,3),(bank35,4),(bank34,6),(bank33,11),(bank35,5),(bank35,6)]))
(fork 25181430602279
(chosenBounds [(bank35,7),(bank33,13),(bank35,8),(bank35,9),(bank35,10),(bank35,11)])
(chosenBounds [(bank35,10),(bank35,12),(bank35,13),(bank33,11),(bank35,14),(bank35,15)]))))
(fork 25181681424951
(fork 25181681035447
(fork 25181665307707
(chosenBounds [(bank34,6),(bank34,7),(bank36,1),(bank36,0),(bank36,2),(bank36,3)])
(chosenBounds [(bank36,0),(bank36,4),(bank36,5),(bank36,6),(bank36,7),(bank36,8)]))
(fork 25181681293879
(chosenBounds [(bank36,9),(bank36,5),(bank36,6),(bank36,7),(bank36,10),(bank36,11)])
(chosenBounds [(bank36,14),(bank36,13),(bank36,12),(bank36,15)])))
(fork 25181681433133
(fork 25181681432635
(chosenBounds [(bank36,15),(bank37,0),(bank36,13),(bank37,1),(bank36,12)])
(chosenBounds [(bank36,15),(bank37,2),(bank37,3),(bank36,12),(bank37,4),(bank37,5)]))
(fork 25181681498297
(chosenBounds [(bank37,6),(bank37,5),(bank37,7),(bank37,8)])
(chosenBounds [(bank37,9),(bank27,6),(bank30,6),(bank37,10),(bank37,11),(bank37,12),(bank37,13)]))))))
(fork 25538088679607
(fork 25520936924973
(fork 25467307297693
(fork 25400647727287
(fork 25338471587053
(chosenBounds [(bank37,14),(bank37,12),(bank38,0),(bank38,1),(bank38,2),(bank38,3),(bank38,4)])
(chosenBounds [(bank38,5),(bank37,15),(bank21,9),(bank38,6),(bank38,7),(bank38,9),(bank38,10),(bank38,11)]))
(fork 25456634113479
(chosenBounds [(bank38,14),(bank38,15),(bank38,8),(bank39,0),(bank39,1),(bank39,2),(bank39,3),(bank37,15)])
(chosenBounds [(bank39,4),(bank39,5),(bank39,6),(bank39,8),(bank39,9),(bank39,7)])))
(fork 25486577186605
(fork 25483138698807
(chosenBounds [(bank39,10),(bank39,11),(bank39,12),(bank39,13),(bank39,15),(bank40,0),(bank40,1),(bank40,2)])
(chosenBounds [(bank21,11),(bank40,3),(bank40,4),(bank40,5),(bank40,6),(bank40,7),(bank40,8),(bank21,9)]))
(fork 25505961824622
(chosenBounds [(bank40,9),(bank40,10),(bank40,11),(bank40,12),(bank40,13),(bank40,15)])
(chosenBounds [(bank38,8),(bank41,0),(bank41,1),(bank41,2),(bank41,3),(bank41,4),(bank19,9),(bank40,14)]))))
(fork 25532127839975
(fork 25530014435047
(fork 25521192838503
(chosenBounds [(bank41,5),(bank41,6),(bank41,7),(bank41,8),(bank41,9)])
(chosenBounds [(bank41,6),(bank41,10),(bank41,11),(bank41,12),(bank41,13),(bank41,14)]))
(fork 25530064964971
(chosenBounds [(bank41,13),(bank41,15),(bank42,0),(bank42,1),(bank42,2),(bank42,3),(bank39,6)])
(chosenBounds [(bank38,12),(bank42,4),(bank38,13),(bank39,7),(bank42,5)])))
(fork 25538047055591
(fork 25537991218987
(chosenBounds [(bank42,6),(bank42,7),(bank1,2),(bank42,8),(bank42,9),(bank42,10),(bank1,3)])
(chosenBounds [(bank42,11),(bank42,12),(bank42,13),(bank42,14),(bank42,15),(bank40,14),(bank19,8),(bank43,0)]))
(fork 25538067498862
(chosenBounds [(bank43,1),(bank43,2),(bank43,3),(bank43,4),(bank43,5),(bank43,6),(bank43,7)])
(chosenBounds [(bank43,8),(bank43,9),(bank42,9),(bank43,10),(bank43,11),(bank43,12),(bank43,13)])))))
(fork 27937578424039
(fork 27174349177783
(fork 25538117841589
(fork 25538117793333
(chosenBounds [(bank43,14),(bank43,15),(bank44,0),(bank44,1),(bank44,2),(bank44,4),(bank44,3)])
(chosenBounds [(bank44,6),(bank44,7),(bank39,13),(bank44,5),(bank44,8)]))
(fork 25538124084901
(chosenBounds [(bank44,7),(bank44,3),(bank44,9),(bank44,10),(bank39,14)])
(chosenBounds [(bank39,14),(bank44,11),(bank44,12),(bank44,13),(bank44,14),(bank44,15),(bank45,0),(bank45,1)])))
(fork 27403022634215
(fork 27334688386285
(chosenBounds [(bank45,3),(bank45,4),(bank45,5),(bank45,6),(bank45,7),(bank45,11),(bank45,12),(bank45,2)])
(chosenBounds [(bank45,10),(bank45,13),(bank45,14),(bank45,15),(bank46,0),(bank46,1),(bank45,9),(bank46,2)]))
(fork 27406501078813
(chosenBounds [(bank46,3),(bank46,4),(bank45,10),(bank46,5),(bank46,6),(bank46,7),(bank46,8),(bank46,9)])
(chosenBounds [(bank46,9),(bank46,10),(bank46,11),(bank46,12),(bank46,13),(bank46,14),(bank46,15),(bank47,0)]))))
(fork 28357079353147
(fork 28190909553181
(fork 28159226184631
(chosenBounds [(bank47,1),(bank47,2),(bank47,3),(bank47,4),(bank47,5),(bank47,9),(bank47,13),(bank47,14)])
(chosenBounds [(bank48,1),(bank48,3),(bank48,2),(bank48,4),(bank48,5),(bank48,6),(bank48,7)]))
(fork 28332249849069
(chosenBounds [(bank48,8),(bank48,9),(bank48,10),(bank48,11),(bank48,12),(bank48,13),(bank48,14)])
(chosenBounds [(bank49,0),(bank49,1),(bank49,2),(bank48,15),(bank49,4),(bank49,6),(bank49,5)])))
(fork 28369363044039
(fork 28365335069623
(chosenBounds [(bank49,7),(bank49,8),(bank49,9),(bank48,15),(bank49,10),(bank45,9),(bank49,11)])
(chosenBounds [(bank49,13),(bank49,14),(bank49,15),(bank50,0),(bank49,12),(bank50,1),(bank50,2)]))
(fork 28372748340679
(chosenBounds [(bank50,0),(bank50,3),(bank47,6),(bank47,7),(bank50,4),(bank50,5),(bank49,5),(bank50,6)])
(chosenBounds [(bank50,7),(bank50,8),(bank50,9),(bank49,3),(bank50,10),(bank49,12),(bank50,11)]))))))))
(fork 30348531336119
(fork 29872863707879
(fork 29261963199415
(fork 28841048081335
(fork 28808898630503
(fork 28424206095931
(fork 28417061858422
(chosenBounds [(bank47,10),(bank50,12),(bank50,13),(bank50,14),(bank47,12),(bank47,14),(bank50,15),(bank51,0)])
(chosenBounds [(bank51,1),(bank51,2),(bank51,3),(bank51,4),(bank51,5),(bank51,6),(bank51,7),(bank51,8)]))
(fork 28424691058030
(chosenBounds [(bank51,9),(bank47,15),(bank51,10),(bank51,11),(bank47,12),(bank51,12),(bank51,13),(bank51,14)])
(chosenBounds [(bank51,15),(bank52,0),(bank52,1),(bank52,2),(bank52,3),(bank52,4),(bank52,6)])))
(fork 28823931023725
(fork 28823616619447
(chosenBounds [(bank52,7),(bank52,8),(bank52,9),(bank52,10),(bank52,11),(bank52,13),(bank52,14),(bank52,12)])
(chosenBounds [(bank52,15),(bank19,3),(bank52,5),(bank53,0),(bank53,1),(bank53,2),(bank53,3),(bank53,4)]))
(fork 28823998325095
(chosenBounds [(bank53,5),(bank53,6),(bank53,7),(bank53,8),(bank53,9),(bank53,10),(bank53,11)])
(chosenBounds [(bank53,11),(bank53,12),(bank53,13),(bank53,14),(bank53,15),(bank54,0),(bank54,1)]))))
(fork 29096262980455
(fork 29094156485351
(fork 29083385434683
(chosenBounds [(bank54,2),(bank54,3),(bank54,4),(bank54,5),(bank54,7),(bank54,8),(bank54,9),(bank54,10)])
(chosenBounds [(bank54,12),(bank54,14),(bank54,15),(bank54,6),(bank55,0),(bank55,1),(bank55,2)]))
(fork 29094316762475
(chosenBounds [(bank54,11),(bank55,3),(bank55,4),(bank55,5),(bank55,6),(bank52,5),(bank55,7),(bank55,8)])
(chosenBounds [(bank55,8),(bank52,12),(bank55,9),(bank55,10)])))
(fork 29235939771319
(fork 29097337464014
(chosenBounds [(bank55,11),(bank55,12),(bank54,13),(bank55,13),(bank55,14),(bank55,15),(bank56,0),(bank56,1)])
(chosenBounds [(bank56,2),(bank56,4),(bank56,5),(bank56,6),(bank56,8),(bank57,0),(bank57,1)]))
(fork 29253364941751
(chosenBounds [(bank56,13),(bank57,2),(bank57,3),(bank57,4),(bank57,5),(bank57,6)])
(chosenBounds [(bank57,7),(bank45,2),(bank57,10),(bank57,11),(bank57,12),(bank57,13),(bank57,9),(bank57,14)])))))
(fork 29501488639435
(fork 29496236774043
(fork 29488616512907
(fork 29431747987259
(chosenBounds [(bank56,3),(bank56,7),(bank57,15),(bank58,0),(bank58,1)])
(chosenBounds [(bank58,2),(bank58,3),(bank58,4),(bank58,5),(bank58,6),(bank58,7),(bank58,8),(bank58,9)]))
(fork 29495840795671
(chosenBounds [(bank58,10),(bank58,11),(bank58,12),(bank58,13),(bank58,14),(bank58,15)])
(chosenBounds [(bank59,0),(bank59,1),(bank59,2),(bank59,3),(bank59,4),(bank59,5),(bank59,6),(bank59,7)])))
(fork 29501237366215
(fork 29501104197070
(chosenBounds [(bank59,8),(bank54,6),(bank59,9),(bank59,10),(bank59,11),(bank59,12),(bank56,10)])
(chosenBounds [(bank56,10),(bank59,13),(bank56,9),(bank59,14),(bank56,12),(bank56,11),(bank59,15)]))
(fork 29501245918838
(chosenBounds [(bank56,12),(bank56,11),(bank59,15),(bank59,14),(bank60,0),(bank60,1)])
(chosenBounds [(bank58,3),(bank60,2),(bank60,5),(bank60,6),(bank60,7),(bank60,8),(bank60,3),(bank60,9)]))))
(fork 29736584682733
(fork 29506540438199
(fork 29506521301943
(chosenBounds [(bank60,3),(bank60,10),(bank60,4),(bank56,14),(bank60,11),(bank60,12),(bank60,13),(bank60,14)])
(chosenBounds [(bank60,15),(bank61,0),(bank60,13),(bank61,1),(bank61,2),(bank56,15)]))
(fork 29506656667367
(chosenBounds [(bank56,15),(bank56,14),(bank61,3),(bank61,2),(bank61,4),(bank61,5),(bank61,6),(bank61,0)])
(chosenBounds [(bank45,8),(bank61,0),(bank61,7),(bank61,8),(bank61,9),(bank61,10)])))
(fork 29859609843431
(fork 29831192555883
(chosenBounds [(bank61,11),(bank61,12),(bank61,14),(bank61,15),(bank62,2),(bank62,3),(bank62,4),(bank62,0)])
(chosenBounds [(bank62,5),(bank62,6),(bank62,7),(bank62,8),(bank62,9),(bank62,10),(bank62,11),(bank62,12)]))
(fork 29867700657383
(chosenBounds [(bank62,13),(bank62,14),(bank62,15),(bank63,0),(bank63,3),(bank63,2),(bank63,5)])
(chosenBounds [(bank63,5),(bank63,6),(bank63,7),(bank63,8),(bank63,9),(bank63,10),(bank63,11)]))))))
(fork 30271926703847
(fork 30101776381741
(fork 29936164352693
(fork 29936114009831
(fork 29904136242030
(chosenBounds [(bank63,12),(bank64,0),(bank64,1),(bank61,13),(bank63,15),(bank64,2),(bank64,3)])
(chosenBounds [(bank61,13),(bank62,0),(bank64,4),(bank63,14),(bank63,1),(bank63,13),(bank64,5)]))
(fork 29936164304437
(chosenBounds [(bank63,2),(bank64,6),(bank64,4),(bank64,7),(bank64,9),(bank63,3),(bank64,10),(bank64,11)])
(chosenBounds [(bank64,12),(bank64,8),(bank64,13),(bank63,3),(bank64,14),(bank64,15)])))
(fork 29986577223286
(fork 29936243776398
(chosenBounds [(bank64,13),(bank65,0),(bank65,1),(bank65,2),(bank65,3),(bank65,4),(bank63,15)])
(chosenBounds [(bank65,5),(bank62,1),(bank65,6),(bank63,4),(bank65,7),(bank65,8),(bank65,9)]))
(fork 30031969660363
(chosenBounds [(bank65,10),(bank65,11),(bank65,12),(bank65,13),(bank65,14),(bank65,15),(bank66,0),(bank66,2)])
(chosenBounds [(bank66,1),(bank66,2),(bank66,3),(bank47,0),(bank66,4),(bank66,5)]))))
(fork 30176622417319
(fork 30169400225131
(fork 30112210230503
(chosenBounds [(bank66,5),(bank66,6),(bank66,7),(bank66,8),(bank66,9),(bank66,10),(bank66,12),(bank66,13)])
(chosenBounds [(bank66,13),(bank66,14),(bank66,15),(bank67,0),(bank67,1),(bank67,2),(bank67,3),(bank67,4)]))
(fork 30176522475307
(chosenBounds [(bank67,5),(bank67,6),(bank67,7),(bank54,11),(bank67,9),(bank67,11),(bank67,10),(bank67,12)])
(chosenBounds [(bank63,13),(bank63,14),(bank67,13),(bank19,8),(bank67,14),(bank66,11)])))
(fork 30249039484573
(fork 30176682517405
(chosenBounds [(bank67,8),(bank67,10),(bank67,15),(bank68,0),(bank68,1),(bank68,2),(bank68,3)])
(chosenBounds [(bank68,4),(bank68,5),(bank66,11),(bank67,8),(bank68,6),(bank54,12),(bank54,13),(bank68,7)]))
(fork 30260297653339
(chosenBounds [(bank68,8),(bank68,10),(bank68,11),(bank68,12),(bank68,13),(bank68,9),(bank68,14)])
(chosenBounds [(bank69,1),(bank69,2),(bank69,3),(bank68,15),(bank69,4),(bank69,5),(bank69,0),(bank69,6)])))))
(fork 30297088333543
(fork 30292767935291
(fork 30284260121837
(fork 30280514561849
(chosenBounds [(bank69,7),(bank69,8),(bank69,9),(bank69,10),(bank69,11),(bank69,12),(bank69,13)])
(chosenBounds [(bank69,14),(bank69,15),(bank70,0),(bank70,1),(bank69,11),(bank70,2),(bank70,3)]))
(fork 30284808484577
(chosenBounds [(bank70,3),(bank68,9),(bank70,4),(bank70,5),(bank70,6),(bank70,7)])
(chosenBounds [(bank70,7),(bank70,8),(bank70,9),(bank3,12),(bank70,13),(bank3,13),(bank70,14),(bank70,15)])))
(fork 30293572223671
(fork 30292792883546
(chosenBounds [(bank70,15),(bank71,0),(bank70,14),(bank70,11),(bank71,1)])
(chosenBounds [(bank71,2),(bank71,3),(bank70,12),(bank69,0),(bank71,4),(bank47,6)]))
(fork 30293641956982
(chosenBounds [(bank71,5),(bank71,6),(bank71,7),(bank47,7),(bank71,8),(bank3,13),(bank71,9)])
(chosenBounds [(bank71,10),(bank71,12),(bank71,13),(bank71,14),(bank47,8),(bank71,15),(bank72,0)]))))
(fork 30297868733339
(fork 30297852004919
(fork 30297088596877
(chosenBounds [(bank72,1),(bank72,2),(bank72,3),(bank72,4),(bank72,5),(bank72,6),(bank72,7)])
(chosenBounds [(bank71,11),(bank69,5),(bank72,8),(bank70,12),(bank72,9),(bank72,10)]))
(fork 30297866668951
(chosenBounds [(bank72,11),(bank72,12),(bank72,13),(bank72,14),(bank72,15),(bank73,0),(bank73,1)])
(chosenBounds [(bank73,2),(bank73,3),(bank73,4),(bank73,5),(bank73,6)])))
(fork 30331171537847
(fork 30325871087047
(chosenBounds [(bank73,4),(bank73,3),(bank73,7),(bank73,8),(bank47,11),(bank73,9),(bank73,10),(bank56,9)])
(chosenBounds [(bank56,12),(bank56,11),(bank73,11),(bank68,15),(bank73,12),(bank56,14),(bank73,13)]))
(fork 30348351440699
(chosenBounds [(bank73,14),(bank73,15),(bank74,0),(bank74,1),(bank74,4),(bank74,5),(bank74,6),(bank74,7)])
(chosenBounds [(bank74,2),(bank47,15),(bank74,6),(bank74,8),(bank47,12),(bank74,9)])))))))
(fork 31295420392811
(fork 31251026600668
(fork 30358051693931
(fork 30357916543159
(fork 30356953373582
(fork 30356922991543
(chosenBounds [(bank74,10),(bank74,11),(bank62,1),(bank74,12),(bank74,13),(bank70,10),(bank74,15)])
(chosenBounds [(bank74,14),(bank75,0),(bank75,1),(bank57,8),(bank75,2),(bank75,3)]))
(fork 30357192444823
(chosenBounds [(bank75,4),(bank75,5),(bank75,6),(bank57,9),(bank75,7),(bank75,8),(bank75,9),(bank75,10)])
(chosenBounds [(bank75,7),(bank75,11),(bank75,12),(bank75,13),(bank75,14),(bank75,15)])))
(fork 30357981554870
(fork 30357981547063
(chosenBounds [(bank76,0),(bank76,2),(bank76,1),(bank76,3),(bank76,4),(bank76,5),(bank76,6)])
(chosenBounds [(bank76,9),(bank76,8),(bank76,10),(bank76,7)]))
(fork 30358043503847
(chosenBounds [(bank76,11),(bank76,8),(bank74,3),(bank76,12),(bank76,13)])
(chosenBounds [(bank76,15),(bank76,14),(bank77,0),(bank77,5),(bank48,0),(bank77,4),(bank77,1)]))))
(fork 30358383102427
(fork 30358051892427
(fork 30358051858611
(chosenBounds [(bank77,6),(bank77,2),(bank76,1),(bank77,8),(bank77,7),(bank77,9),(bank77,3)])
(chosenBounds [(bank77,10),(bank77,2),(bank48,0),(bank77,4),(bank77,1),(bank76,14)]))
(fork 30358051947883
(chosenBounds [(bank77,11),(bank76,14),(bank77,12),(bank77,2),(bank77,13),(bank77,7),(bank77,3)])
(chosenBounds [(bank77,14),(bank56,9),(bank77,15),(bank78,0),(bank78,1),(bank78,2)])))
(fork 31183785561549
(fork 31018995877687
(chosenBounds [(bank78,3),(bank78,4),(bank78,5),(bank78,7),(bank78,6),(bank78,8)])
(chosenBounds [(bank78,9),(bank78,10),(bank78,11),(bank78,12),(bank79,2),(bank79,3),(bank79,4),(bank79,5)]))
(fork 31227103630183
(chosenBounds [(bank79,6),(bank79,9),(bank79,10),(bank79,12),(bank80,2),(bank80,8),(bank79,7)])
(chosenBounds [(bank80,9),(bank80,10),(bank80,11),(bank80,12),(bank80,13),(bank4,14),(bank80,14)])))))
(fork 31293353627254
(fork 31259517589191
(fork 31259315884903
(fork 31254775759591
(chosenBounds [(bank80,15),(bank81,0),(bank81,1),(bank78,13),(bank81,2),(bank81,4),(bank81,5),(bank79,11)])
(chosenBounds [(bank81,6),(bank81,7),(bank81,8),(bank81,9),(bank79,7),(bank78,6),(bank81,10),(bank81,11)]))
(fork 31259450804078
(chosenBounds [(bank81,12),(bank80,5),(bank81,13),(bank81,14),(bank78,14),(bank81,15),(bank82,0),(bank82,1)])
(chosenBounds [(bank82,2),(bank82,3),(bank81,14),(bank80,6),(bank78,6),(bank80,14)])))
(fork 31293297002295
(fork 31282934010727
(chosenBounds [(bank78,14),(bank82,4),(bank82,5),(bank78,6),(bank78,13),(bank82,6),(bank82,7),(bank82,8)])
(chosenBounds [(bank82,9),(bank79,8),(bank82,10),(bank79,13),(bank82,11),(bank82,12),(bank82,13),(bank79,15)]))
(fork 31293340018027
(chosenBounds [(bank78,15),(bank82,15),(bank80,1),(bank80,0),(bank83,0),(bank83,1),(bank83,3)])
(chosenBounds [(bank83,3),(bank80,2),(bank80,3),(bank83,4)]))))
(fork 31293697295287
(fork 31293361884775
(fork 31293361882939
(chosenBounds [(bank80,0),(bank83,3),(bank79,0),(bank83,5)])
(chosenBounds [(bank83,5),(bank83,6),(bank79,0),(bank83,7)]))
(fork 31293380756407
(chosenBounds [(bank83,5),(bank80,0),(bank83,7),(bank83,8),(bank83,9),(bank83,10),(bank83,11)])
(chosenBounds [(bank79,14),(bank80,4),(bank83,12),(bank80,5)])))
(fork 31293873719099
(fork 31293739566903
(chosenBounds [(bank83,13),(bank83,14),(bank79,1),(bank83,15),(bank84,0),(bank84,1),(bank84,3)])
(chosenBounds [(bank84,2),(bank84,4),(bank84,5),(bank83,13),(bank79,1),(bank84,6)]))
(fork 31293889976118
(chosenBounds [(bank83,2),(bank84,7),(bank84,8),(bank78,9),(bank84,9),(bank84,10),(bank80,7)])
(chosenBounds [(bank80,7),(bank84,11),(bank84,12),(bank84,13),(bank84,14),(bank84,15),(bank85,0)]))))))
(fork 31731412797895
(fork 31699187928523
(fork 31563839048605
(fork 31503877538743
(fork 31295485404523
(chosenBounds [(bank85,1),(bank85,2),(bank85,3),(bank79,2),(bank85,4),(bank82,14),(bank85,5),(bank85,6)])
(chosenBounds [(bank85,7),(bank80,2),(bank85,8),(bank85,9),(bank85,11),(bank85,13),(bank86,1),(bank86,3)]))
(fork 31529653635997
(chosenBounds [(bank86,6),(bank86,5),(bank86,7),(bank86,9),(bank86,11),(bank86,12),(bank86,13)])
(chosenBounds [(bank86,12),(bank86,10),(bank86,14),(bank86,15),(bank87,0),(bank87,1),(bank86,4)])))
(fork 31655614238267
(fork 31576848160951
(chosenBounds [(bank86,4),(bank87,2),(bank87,3),(bank87,4),(bank87,5),(bank87,6),(bank87,7),(bank87,8)])
(chosenBounds [(bank87,9),(bank78,11),(bank87,10),(bank87,11),(bank87,13),(bank88,2),(bank88,3)]))
(fork 31671283224007
(chosenBounds [(bank88,3),(bank88,4),(bank88,5),(bank88,14),(bank89,0),(bank89,2),(bank89,3),(bank88,6)])
(chosenBounds [(bank88,6),(bank89,8),(bank89,9),(bank89,10),(bank89,11),(bank89,12),(bank85,15)]))))
(fork 31719856057797
(fork 31719851875222
(fork 31718523390615
(chosenBounds [(bank85,15),(bank89,13),(bank45,11),(bank89,14),(bank85,14),(bank89,15),(bank90,0),(bank90,2)])
(chosenBounds [(bank90,3),(bank88,1),(bank90,4),(bank90,5),(bank90,0),(bank90,6),(bank90,7)]))
(fork 31719856024939
(chosenBounds [(bank90,8),(bank90,9),(bank90,10),(bank90,12),(bank90,13),(bank90,1)])
(chosenBounds [(bank90,1),(bank90,13),(bank90,14),(bank90,11),(bank90,15)])))
(fork 31731393891565
(fork 31731314361271
(chosenBounds [(bank90,13),(bank88,0),(bank90,12),(bank91,0),(bank88,6)])
(chosenBounds [(bank91,1),(bank91,2),(bank91,3),(bank91,4),(bank91,5),(bank91,6),(bank91,7),(bank88,7)]))
(fork 31731400183245
(chosenBounds [(bank91,9),(bank91,8),(bank91,10),(bank88,9),(bank91,11)])
(chosenBounds [(bank88,9),(bank91,12),(bank91,13),(bank88,7),(bank91,8),(bank91,14),(bank88,6)])))))
(fork 31774416192875
(fork 31766038485223
(fork 31751515682215
(fork 31731460627571
(chosenBounds [(bank88,6),(bank91,6),(bank88,8),(bank88,11),(bank88,12),(bank88,13)])
(chosenBounds [(bank88,11),(bank85,14),(bank88,10),(bank91,15),(bank88,14),(bank92,0),(bank92,1),(bank92,2)]))
(fork 31761848146103
(chosenBounds [(bank92,3),(bank92,4),(bank92,5),(bank92,6),(bank92,2),(bank92,7),(bank92,8)])
(chosenBounds [(bank92,9),(bank87,12),(bank86,2),(bank79,8),(bank92,13),(bank92,14),(bank92,10),(bank92,15)])))
(fork 31774289300711
(fork 31770153693421
(chosenBounds [(bank92,10),(bank92,11),(bank93,0),(bank92,12),(bank93,1),(bank87,13)])
(chosenBounds [(bank93,10),(bank93,11),(bank93,12),(bank79,13),(bank93,14),(bank94,0),(bank94,1),(bank94,2)]))
(fork 31774358378215
(chosenBounds [(bank94,0),(bank79,15),(bank94,3),(bank94,4),(bank94,5),(bank94,6),(bank80,1),(bank94,7)])
(chosenBounds [(bank94,8),(bank94,9),(bank87,15),(bank94,10),(bank45,8),(bank93,15)]))))
(fork 31778509866397
(fork 31776410967277
(fork 31776322573159
(chosenBounds [(bank93,15),(bank79,14),(bank80,4),(bank94,11)])
(chosenBounds [(bank94,12),(bank94,13),(bank94,14),(bank93,15),(bank94,15),(bank95,0),(bank5,3)]))
(fork 31778491796123
(chosenBounds [(bank95,1),(bank80,2),(bank87,13),(bank95,2),(bank95,3),(bank95,4),(bank93,13),(bank93,5)])
(chosenBounds [(bank95,5),(bank93,6),(bank87,12),(bank93,7)])))
(fork 31783486772791
(fork 31783415731771
(chosenBounds [(bank87,14),(bank93,9),(bank93,13),(bank95,6),(bank95,9),(bank95,10),(bank95,11)])
(chosenBounds [(bank95,12),(bank95,13),(bank95,14),(bank95,15),(bank96,0),(bank96,1),(bank96,2)]))
(fork 31783537350458
(chosenBounds [(bank96,2),(bank96,3),(bank96,4),(bank96,5),(bank96,6),(bank96,7)])
(chosenBounds [(bank96,8),(bank96,9),(bank85,10),(bank96,10),(bank96,12),(bank96,11)])))))))))
(fork 32584656619319
(fork 31804547573533
(fork 31804261376219
(fork 31800387964135
(fork 31800180104299
(fork 31800129754855
(fork 31787351704247
(chosenBounds [(bank96,13),(bank95,15),(bank96,11),(bank96,14)])
(chosenBounds [(bank96,15),(bank97,0),(bank97,2),(bank88,6),(bank97,3),(bank97,4),(bank97,5)]))
(fork 31800180100667
(chosenBounds [(bank88,8),(bank85,12),(bank92,11),(bank97,7),(bank88,11),(bank88,12)])
(chosenBounds [(bank88,13),(bank97,8),(bank88,11)])))
(fork 31800237392797
(fork 31800233198519
(chosenBounds [(bank88,11),(bank97,6),(bank97,9),(bank88,10),(bank97,10)])
(chosenBounds [(bank97,12),(bank88,14),(bank97,14),(bank95,8),(bank98,0)]))
(fork 31800354458326
(chosenBounds [(bank97,15),(bank95,7),(bank98,1),(bank88,15),(bank98,2),(bank89,0)])
(chosenBounds [(bank89,0),(bank89,2),(bank89,1),(bank97,1),(bank98,3),(bank98,2),(bank89,3)]))))
(fork 31804247877815
(fork 31800400547047
(fork 31800387983596
(chosenBounds [(bank88,9),(bank89,4),(bank98,4)])
(chosenBounds [(bank88,9),(bank98,5),(bank98,6),(bank85,12),(bank98,7),(bank98,8)]))
(fork 31800433872327
(chosenBounds [(bank98,7),(bank98,9),(bank89,1),(bank97,6),(bank98,10),(bank45,9)])
(chosenBounds [(bank97,7),(bank98,11),(bank98,12),(bank98,13),(bank98,14),(bank98,15)])))
(fork 31804256816023
(fork 31804255601383
(chosenBounds [(bank99,1),(bank99,2),(bank99,0),(bank99,3),(bank99,4),(bank99,5)])
(chosenBounds [(bank99,5),(bank99,6),(bank99,7),(bank99,8)]))
(fork 31804257176215
(chosenBounds [(bank99,9),(bank99,10),(bank93,3),(bank93,4)])
(chosenBounds [(bank93,3),(bank99,11),(bank99,12),(bank99,13),(bank93,5),(bank99,14)])))))
(fork 31804293127405
(fork 31804263894727
(fork 31804263108295
(fork 31804263106279
(chosenBounds [(bank99,15),(bank100,0),(bank89,5),(bank100,1),(bank100,2),(bank100,4),(bank100,6)])
(chosenBounds [(bank100,5),(bank93,6),(bank100,7),(bank100,6),(bank100,8),(bank100,9)]))
(fork 31804263139046
(chosenBounds [(bank100,5),(bank100,3),(bank100,6),(bank100,10)])
(chosenBounds [(bank100,11),(bank100,2),(bank100,12),(bank100,14),(bank100,13),(bank99,13),(bank93,7)])))
(fork 31804263989971
(fork 31804263989431
(chosenBounds [(bank97,1),(bank100,3),(bank100,15),(bank93,7),(bank93,8),(bank101,0)])
(chosenBounds [(bank101,1),(bank93,8),(bank93,7),(bank101,2),(bank100,15)]))
(fork 31804280671901
(chosenBounds [(bank100,15),(bank100,13),(bank93,7),(bank93,8),(bank101,3),(bank101,4),(bank87,14)])
(chosenBounds [(bank101,5),(bank93,9),(bank97,2),(bank101,6),(bank101,7)]))))
(fork 31804530921078
(fork 31804515323527
(fork 31804515207894
(chosenBounds [(bank99,13),(bank101,8),(bank101,9),(bank101,10),(bank101,11),(bank88,14),(bank98,13)])
(chosenBounds [(bank93,2),(bank86,8),(bank101,12),(bank101,13),(bank101,14),(bank101,15)]))
(fork 31804518799931
(chosenBounds [(bank101,14),(bank102,0),(bank102,1),(bank102,2),(bank102,3)])
(chosenBounds [(bank102,3),(bank102,4),(bank102,5),(bank97,11),(bank102,6),(bank102,7),(bank102,8)])))
(fork 31804531442407
(fork 31804531280791
(chosenBounds [(bank102,8),(bank100,2),(bank93,12),(bank102,9),(bank102,10),(bank95,7)])
(chosenBounds [(bank95,8),(bank89,6),(bank86,10),(bank96,15)]))
(fork 31804531573399
(chosenBounds [(bank96,15),(bank100,6),(bank97,13),(bank79,11),(bank5,7)])
(chosenBounds [(bank100,6),(bank97,13),(bank96,15),(bank5,7),(bank102,11),(bank98,1)]))))))
(fork 32488302347191
(fork 32135187535591
(fork 32058415060711
(fork 31946662151911
(fork 31804548620957
(chosenBounds [(bank98,1),(bank102,12),(bank98,2),(bank93,2),(bank81,3),(bank86,8)])
(chosenBounds [(bank81,3),(bank89,7),(bank102,13),(bank102,14),(bank103,1),(bank103,0),(bank103,2)]))
(fork 31983129475546
(chosenBounds [(bank103,3),(bank78,6),(bank103,4),(bank103,6),(bank103,7),(bank103,8),(bank102,15)])
(chosenBounds [(bank102,15),(bank103,9),(bank103,0),(bank103,5),(bank103,14),(bank103,15),(bank104,0),(bank104,1)])))
(fork 32103155331436
(fork 32068127568235
(chosenBounds [(bank104,2),(bank104,3),(bank104,4),(bank104,5),(bank104,6),(bank104,7)])
(chosenBounds [(bank104,8),(bank103,2),(bank104,9),(bank104,10),(bank104,11),(bank104,12),(bank103,5)]))
(fork 32135057839675
(chosenBounds [(bank104,11),(bank104,13),(bank105,3),(bank104,14),(bank105,4),(bank104,15),(bank105,5),(bank105,6)])
(chosenBounds [(bank105,7),(bank105,0),(bank105,1),(bank105,8),(bank105,9),(bank105,2),(bank105,10),(bank105,11)]))))
(fork 32455418453229
(fork 32135193843381
(fork 32135187604405
(chosenBounds [(bank104,4),(bank105,12),(bank103,12),(bank105,1)])
(chosenBounds [(bank103,12),(bank105,12),(bank105,13),(bank103,10),(bank104,4)]))
(fork 32135576833595
(chosenBounds [(bank105,14),(bank105,15),(bank106,0),(bank106,1),(bank106,2),(bank106,3),(bank106,4),(bank103,13)])
(chosenBounds [(bank103,13),(bank103,11),(bank106,6),(bank106,7),(bank106,8),(bank106,9),(bank106,10),(bank106,5)])))
(fork 32479512631015
(fork 32464005307629
(chosenBounds [(bank106,12),(bank106,5),(bank106,13),(bank106,14),(bank106,15),(bank107,0)])
(chosenBounds [(bank107,1),(bank102,14),(bank107,2),(bank107,0),(bank107,3),(bank107,4),(bank107,6),(bank107,5)]))
(fork 32483216268525
(chosenBounds [(bank85,10),(bank107,8),(bank107,9),(bank107,10),(bank107,11),(bank107,12),(bank107,7),(bank21,15)])
(chosenBounds [(bank103,2),(bank107,13),(bank107,7),(bank107,14),(bank107,15),(bank108,0),(bank6,10),(bank108,1)])))))
(fork 32556044127133
(fork 32523821649357
(fork 32496176995747
(fork 32492597314279
(chosenBounds [(bank108,4),(bank108,6),(bank85,13),(bank108,8),(bank107,7),(bank47,6),(bank108,9),(bank108,7)])
(chosenBounds [(bank108,7),(bank6,11),(bank108,5),(bank108,2),(bank108,3),(bank47,8)]))
(fork 32507777457547
(chosenBounds [(bank108,10),(bank47,8),(bank107,0),(bank107,1),(bank102,14),(bank108,11),(bank108,12)])
(chosenBounds [(bank47,10),(bank108,13),(bank47,11),(bank108,14),(bank109,0),(bank108,15),(bank85,15)])))
(fork 32556010670263
(fork 32555909647815
(chosenBounds [(bank106,11),(bank109,1),(bank109,2),(bank85,14),(bank109,3),(bank109,4),(bank109,8),(bank109,9)])
(chosenBounds [(bank109,9),(bank108,2),(bank109,10),(bank7,2),(bank109,11),(bank109,12),(bank109,13),(bank109,14)]))
(fork 32556027612619
(chosenBounds [(bank109,14),(bank109,15),(bank110,0),(bank110,1),(bank108,15),(bank109,6)])
(chosenBounds [(bank109,6),(bank108,15),(bank110,2),(bank106,11),(bank110,3),(bank110,4),(bank110,5)]))))
(fork 32574029174503
(fork 32556180210589
(fork 32556094330599
(chosenBounds [(bank110,5),(bank109,9),(bank110,6),(bank108,2),(bank109,5),(bank110,7)])
(chosenBounds [(bank107,4),(bank109,7),(bank108,3),(bank110,8)]))
(fork 32557074886091
(chosenBounds [(bank110,9),(bank110,10),(bank110,11),(bank110,12),(bank110,13),(bank110,14),(bank109,5),(bank110,15)])
(chosenBounds [(bank48,0),(bank110,15),(bank111,0),(bank86,0),(bank6,11),(bank108,5),(bank111,1),(bank111,2)])))
(fork 32584264391917
(fork 32582502057787
(chosenBounds [(bank111,3),(bank111,4),(bank111,5),(bank111,6),(bank111,7),(bank111,9)])
(chosenBounds [(bank111,10),(bank111,11),(bank111,12),(bank111,13),(bank111,14),(bank111,15)]))
(fork 32584388204147
(chosenBounds [(bank104,1),(bank112,0),(bank112,2),(bank48,2),(bank112,3),(bank112,1)])
(chosenBounds [(bank112,1),(bank112,5),(bank112,6),(bank112,7),(bank112,8),(bank112,9),(bank111,8)])))))))
(fork 32676409934773
(fork 32608170874535
(fork 32588427299741
(fork 32586297610471
(fork 32584656639534
(fork 32584656623414
(chosenBounds [(bank111,8),(bank112,10),(bank112,11),(bank112,12),(bank112,13)])
(chosenBounds [(bank111,8),(bank112,10),(bank112,14),(bank112,15)]))
(fork 32584669221690
(chosenBounds [(bank113,0),(bank111,8),(bank113,1),(bank113,2),(bank113,3),(bank113,4),(bank113,5)])
(chosenBounds [(bank113,6),(bank113,7),(bank112,4),(bank22,6),(bank113,9),(bank113,10),(bank113,11)])))
(fork 32586808580666
(fork 32586808564283
(chosenBounds [(bank113,11),(bank113,12),(bank113,13),(bank113,14),(bank113,15),(bank114,0),(bank114,3)])
(chosenBounds [(bank114,4),(bank114,5),(bank114,6),(bank114,7),(bank114,1),(bank114,8),(bank114,2)]))
(fork 32588159126429
(chosenBounds [(bank114,2),(bank114,9),(bank114,10),(bank113,8),(bank114,11),(bank114,12),(bank114,13)])
(chosenBounds [(bank114,14),(bank114,15),(bank114,13),(bank115,0),(bank115,1),(bank111,8),(bank115,3),(bank115,2)]))))
(fork 32588956062486
(fork 32588899156919
(fork 32588691555131
(chosenBounds [(bank115,3),(bank86,2),(bank115,4),(bank115,5),(bank115,6),(bank115,7),(bank115,8),(bank112,4)])
(chosenBounds [(bank112,4),(bank112,5),(bank115,9),(bank115,8),(bank115,10),(bank113,8),(bank115,11)]))
(fork 32588955800374
(chosenBounds [(bank115,12),(bank115,13),(bank115,14),(bank115,15),(bank116,0),(bank115,2),(bank115,3),(bank116,1)])
(chosenBounds [(bank114,1),(bank116,1),(bank116,2),(bank116,3),(bank116,4),(bank116,5),(bank116,6)])))
(fork 32608120477415
(fork 32607990732343
(chosenBounds [(bank116,7),(bank116,1),(bank116,8),(bank116,9),(bank116,10),(bank116,11),(bank116,14)])
(chosenBounds [(bank116,15),(bank116,14),(bank117,0),(bank117,1),(bank117,2),(bank116,10),(bank117,3)]))
(fork 32608170809063
(chosenBounds [(bank116,10),(bank104,2),(bank117,4),(bank117,5),(bank107,5)])
(chosenBounds [(bank116,10),(bank117,6),(bank107,4),(bank107,5)])))))
(fork 32676257052855
(fork 32644195250542
(fork 32611985392567
(fork 32608227965291
(chosenBounds [(bank116,10),(bank7,10),(bank117,7),(bank107,4),(bank107,5),(bank117,6),(bank117,8)])
(chosenBounds [(bank117,9),(bank85,10),(bank117,10),(bank117,11),(bank117,12),(bank117,13),(bank117,14)]))
(fork 32612064809422
(chosenBounds [(bank117,15),(bank116,13),(bank116,12),(bank118,0)])
(chosenBounds [(bank118,1),(bank118,2),(bank118,3),(bank118,4),(bank118,5),(bank118,6),(bank118,7),(bank118,8)])))
(fork 32676226272619
(fork 32676206890555
(chosenBounds [(bank118,9),(bank118,10),(bank118,12),(bank118,13),(bank104,14),(bank118,14),(bank104,15),(bank118,15)])
(chosenBounds [(bank119,0),(bank119,1),(bank118,11),(bank119,4),(bank119,5),(bank119,2),(bank105,0)]))
(fork 32676226864939
(chosenBounds [(bank119,3),(bank119,6),(bank119,2),(bank119,7)])
(chosenBounds [(bank105,0),(bank119,8),(bank119,9),(bank119,10),(bank119,11),(bank119,12),(bank119,13),(bank119,14)]))))
(fork 32676353678761
(fork 32676303144814
(fork 32676260198583
(chosenBounds [(bank119,15),(bank120,0),(bank120,1),(bank120,2),(bank120,3)])
(chosenBounds [(bank120,4),(bank120,5),(bank120,6),(bank116,10),(bank109,6),(bank116,11)]))
(fork 32676353480359
(chosenBounds [(bank120,7),(bank105,2),(bank120,8),(bank116,10),(bank107,4)])
(chosenBounds [(bank116,10),(bank103,10),(bank109,6),(bank120,10)])))
(fork 32676359773357
(fork 32676359722677
(chosenBounds [(bank120,11),(bank120,12),(bank109,7)])
(chosenBounds [(bank109,7),(bank120,13),(bank120,14),(bank120,3),(bank120,15)]))
(fork 32676359970217
(chosenBounds [(bank109,7),(bank109,5),(bank119,3),(bank121,0),(bank120,12)])
(chosenBounds [(bank120,12),(bank121,1),(bank121,2),(bank116,13),(bank116,12)]))))))
(fork 32676886152119
(fork 32676710192942
(fork 32676606483874
(fork 32676560058605
(chosenBounds [(bank116,12),(bank121,3),(bank87,10),(bank121,4),(bank121,5),(bank121,6),(bank121,7)])
(chosenBounds [(bank121,8),(bank121,10),(bank121,11),(bank121,9),(bank121,12)]))
(fork 32676709944947
(chosenBounds [(bank121,13),(bank121,14),(bank121,15),(bank122,0),(bank122,2),(bank122,1),(bank122,3)])
(chosenBounds [(bank121,15),(bank122,4),(bank122,5)])))
(fork 32676768665203
(fork 32676735372859
(chosenBounds [(bank122,4),(bank122,6),(bank122,7),(bank121,15)])
(chosenBounds [(bank122,8),(bank122,9),(bank122,10),(bank122,11),(bank122,1),(bank122,12)]))
(fork 32676769172921
(chosenBounds [(bank122,13),(bank122,14),(bank122,15),(bank123,0),(bank123,1)])
(chosenBounds [(bank123,2),(bank123,1),(bank123,3),(bank123,4),(bank123,5),(bank123,6),(bank103,11),(bank123,7)]))))
(fork 32677322664371
(chosenBounds [(bank123,8),(bank123,9),(bank123,10),(bank123,11),(bank123,7),(bank120,9)])
(chosenBounds [(bank123,12),(bank123,13),(bank119,13),(bank123,14)]))))))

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
open FourTermInterval Erdos142Interval90.LeftTwentyThree

def rightOK := _root_.OMA.Erdos142.Omission.completeCatalogue.has

def bothOK (w : Nat) : Bool := rightOK w && rightOK (reverseWord w)

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem rank12 : checkRank bothOK 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem rank13 : checkRank bothOK 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem rank14 : checkRank bothOK 14 = true := by decide +kernel

theorem all_ranks (k : Nat) (lo : 12 ≤ k) (hi : k ≤ 14) : checkRank bothOK k = true := by
  have cases : k = 12 ∨ k = 13 ∨ k = 14 := by omega
  rcases cases with rfl | rfl | rfl
  · exact rank12
  · exact rank13
  · exact rank14

end Erdos142Interval90.WholeRight23

namespace FourTermInterval
theorem opposite23 {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23) : count s 45 45 ≤ 17 := by
  rcases rank_orientation free left with high | ⟨mirrorFree, mirrorLeft, mirrorHigh⟩
  · have hi : count s 22 23 ≤ 14 := Capped.bound_sound ForwardCap44.all free 22 23 (by decide)
    refine Erdos142Interval90.LeftTwentyThree.rank_covers free left _ rfl
      Erdos142Interval90.WholeRight23.bothOK ?_ (Erdos142Interval90.WholeRight23.all_ranks _ high hi)
    intro word held both
    have accepted := (_root_.OMA.Erdos142.Omission.andParts both).1
    exact _root_.OMA.Erdos142.Omission.completeCatalogue.sound word accepted s free
      (fun j hj => (held j (List.mem_filter.mp hj).2).2)
  · have hi : count (halfMirror s) 22 23 ≤ 14 := Capped.bound_sound ForwardCap44.all mirrorFree 22 23 (by decide)
    refine Erdos142Interval90.LeftTwentyThree.rank_covers mirrorFree mirrorLeft _ rfl
      Erdos142Interval90.WholeRight23.bothOK ?_ (Erdos142Interval90.WholeRight23.all_ranks _ mirrorHigh hi)
    intro word held both
    have accepted := (_root_.OMA.Erdos142.Omission.andParts both).2
    exact _root_.OMA.Erdos142.Omission.completeCatalogue.sound
      (Erdos142Interval90.WholeRight23.reverseWord word) accepted s free
      (Erdos142Interval90.WholeRight23.reflected_sites held)
end FourTermInterval


namespace FourTermInterval
def backwards (s : Nat → Bool) (i : Nat) : Bool := s (89-i)

theorem backwards_free {s : Nat → Bool} (free : Free s 90) : Free (backwards s) 90 := by
  intro a d positive within p0 p1 p2 p3
  have e0 : 89-(a+3*d)+3*d=89-a := by omega
  have e1 : 89-(a+3*d)+2*d=89-(a+d) := by omega
  have e2 : 89-(a+3*d)+d=89-(a+2*d) := by omega
  exact free (89-(a+3*d)) d positive (by omega) p3
    (by simpa only [backwards,e2] using p2)
    (by simpa only [backwards,e1] using p1)
    (by simpa only [backwards,e0] using p0)

theorem backwards_count (s : Nat → Bool) (i n : Nat) (within : i+n≤90) :
    count (backwards s) i n = count s (90-i-n) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have rest := ih (i+1) (by omega)
    have base : 90-(i+1)-n = 90-i-(n+1) := by omega
    have last : 90-i-(n+1)+n = 89-i := by omega
    have append : count s (90-i-(n+1)) (n+1) =
        count s (90-i-(n+1)) n + (if s (89-i) then 1 else 0) := by
      rw [count_append,last]
      simp only [count,Nat.add_zero]
    rw [count,rest,base,append]
    exact Nat.add_comm _ _

end FourTermInterval

namespace FourAP90

/-- A canonical progression-free set cannot contain all terms of a positive-step progression.
The finite-image proof is the forward direction of mucoucah's canonical R40 apFree_iff. -/
theorem no_terms {S : Finset ℕ} {k a d : ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (hk : 1 < k) (hd : 0 < d) : ¬ ∀ i < k, a + i*d ∈ S := by
  intro hterms
  let f (i : ℕ) := a + i*d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hT : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  exact hk'.not_ge (hfree _ hsub ⟨a, d, by simp [hcard], hT⟩)

end FourAP90

namespace FourAP90

/-- The Boolean function at index i records whether i+1 belongs to the set. -/
def selected (T : Finset ℕ) (i : ℕ) : Bool := decide (i+1 ∈ T)

theorem selected_free {T : Finset ℕ} (h : (T : Set ℕ).IsAPOfLengthFree 4) (n : ℕ) :
    FourTermInterval.Free (selected T) n := by
  intro a d hd _ h0 h1 h2 h3
  simp only [selected, decide_eq_true_eq] at h0 h1 h2 h3
  apply no_terms (S := T) (k := 4) (a := a+1) h (by decide) hd
  intro t ht
  obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  · simpa using h0
  · have e : a+1+1*d = a+d+1 := by omega
    rwa [e]
  · have e : a+1+2*d = a+2*d+1 := by omega
    rwa [e]
  · have e : a+1+3*d = a+3*d+1 := by omega
    rwa [e]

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
end FourAP90
end OMA.Erdos142P23Suffix

open OMA.Erdos142P23Suffix.FourTermInterval OMA.Erdos142P23Suffix.FourAP90 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2.H3 := by
  intro T inside free
  let s := selected T
  have legal : Free s 90 := selected_free free 90
  obtain ⟨left,right⟩ := half_counts inside
  change count s 0 45 = _ at left
  change count s 45 45 = _ at right
  change max (T.filter (fun i => i ≤ 45)).card (T.filter (fun i => ¬ i ≤ 45)).card = 23 →
    min (T.filter (fun i => i ≤ 45)).card (T.filter (fun i => ¬ i ≤ 45)).card ≤ 17
  rw [←left,←right]
  intro high
  rcases le_total (count s 0 45) (count s 45 45) with lr | rl
  · rw [max_eq_right lr] at high
    rw [min_eq_left lr]
    have swapL : count (backwards s) 0 45 = count s 45 45 := backwards_count s 0 45 (by decide)
    have swapR : count (backwards s) 45 45 = count s 0 45 := backwards_count s 45 45 (by decide)
    have opposite := OMA.Erdos142P23Suffix.FourTermInterval.opposite23 (backwards_free legal) (swapL.trans high)
    rwa [swapR] at opposite
  · rw [max_eq_left rl] at high
    rw [min_eq_right rl]
    exact OMA.Erdos142P23Suffix.FourTermInterval.opposite23 legal high

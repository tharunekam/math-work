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

namespace Erdos142Interval90.TruthColumns

/-- Concatenate two Boolean truth tables, keeping exactly k entries of the first. -/
def append (lo hi k : Nat) : Nat := (lo % 2^k) ||| (hi <<< k)

theorem append_get (lo hi k i : Nat) :
    (append lo hi k).testBit i = if i < k then lo.testBit i else hi.testBit (i-k) := by
  by_cases h : i < k
  · have ge : ¬ i ≥ k := by omega
    simp [append, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h, ge]
  · have ge : i ≥ k := by omega
    simp [append, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h, ge]

/-- Column j, as an integer bitset, for all binary words of width n in numerical order. -/
def column : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, j =>
      if j = n then append 0 (2^(2^n)-1) (2^n)
      else let c := column n j; append c c (2^n)

private theorem remove_top_bit {n i j : Nat} (lo : 2^n ≤ i) (hi : i < 2^(n+1))
    (lowerIndex : j < n) : i.testBit j = (i-2^n).testBit j := by
  have eq : 2^(n+1) = 2^n*2 := Nat.pow_succ 2 n
  have small : i-2^n < 2^n := by omega
  have word : i = (i - 2^n) ||| 2^n := by
    rw [Nat.or_two_pow_eq_add_of_lt small]
    omega
  have diff : n ≠ j := by omega
  have bit := congrArg (fun m : Nat => m.testBit j) word
  simpa only [Nat.testBit_or, Nat.testBit_two_pow, diff, decide_false, Bool.or_false] using bit

theorem column_get (n j i : Nat) (hj : j < n) (inside : i < 2^n) :
    (column n j).testBit i = i.testBit j := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    by_cases top : j = n
    · subst j
      rw [column, if_pos rfl, append_get]
      by_cases low : i < 2^n
      · simp [low, Nat.testBit_lt_two_pow low]
      · have ge : 2^n ≤ i := by omega
        have eq : 2^(n+1) = 2^n*2 := Nat.pow_succ 2 n
        have upper : i-2^n < 2^n := by omega
        simp [low, Nat.testBit_two_pow_sub_one, upper,
          Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge inside]
    · have hj' : j < n := by omega
      rw [column, if_neg top, append_get]
      by_cases low : i < 2^n
      · simpa only [if_pos low] using ih j i hj' low
      · have ge : 2^n ≤ i := by omega
        have eq : 2^(n+1) = 2^n*2 := Nat.pow_succ 2 n
        have upper : i-2^n < 2^n := by omega
        rw [if_neg low, ih j _ hj' upper, remove_top_bit ge inside hj']

/-- Add a Boolean column to all candidate populations simultaneously. Each
list entry is the same binary digit across the entire set of candidates. -/
def increment (c : Nat) : List Nat → List Nat
  | [] => [c]
  | x :: xs => (x ^^^ c) :: increment (x &&& c) xs

def value (i : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x.testBit i then 1 else 0) + 2*value i xs

theorem value_increment (i c : Nat) (xs : List Nat) :
    value i (increment c xs) = value i xs + (if c.testBit i then 1 else 0) := by
  induction xs generalizing c with
  | nil => simp [increment, value]
  | cons x xs ih =>
    simp only [increment, value, ih, Nat.testBit_xor, Nat.testBit_and]
    cases x.testBit i <;> cases c.testBit i <;> simp <;> omega

def populations : List Nat → List Nat
  | [] => []
  | c :: cs => increment c (populations cs)

theorem population_at (i : Nat) (cs : List Nat) :
    value i (populations cs) = cs.countP (fun c => c.testBit i) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [populations, value_increment, ih, List.countP_cons]

end Erdos142Interval90.TruthColumns

namespace Erdos142Interval90.TruthColumns

open FourTermInterval FourTermInterval.Extrema

/-- Retain precisely the population k within a set of candidate entries. -/
def select (domain : Nat) : List Nat → Nat → Nat
  | [], k => if k = 0 then domain else 0
  | x :: xs, k =>
      let tail := select domain xs (k / 2)
      if k % 2 = 1 then tail &&& x else tail ^^^ (tail &&& x)

theorem select_keeps {domain entry : Nat} (member : domain.testBit entry = true)
    (digits : List Nat) (k : Nat) (eq : value entry digits = k) :
    (select domain digits k).testBit entry = true := by
  induction digits generalizing k with
  | nil =>
    have : k = 0 := eq.symm
    simpa [select, this] using member
  | cons x xs ih =>
    cases h : x.testBit entry
    · have kv : 2 * value entry xs = k := by simpa [value, h] using eq
      have cut : value entry xs = k / 2 := by omega
      have parity : k % 2 ≠ 1 := by omega
      simp [select, parity, Nat.testBit_xor, Nat.testBit_and, ih _ cut, h]
    · have kv : 1 + 2 * value entry xs = k := by simpa [value, h] using eq
      have cut : value entry xs = k / 2 := by omega
      have parity : k % 2 = 1 := by omega
      simp [select, parity, Nat.testBit_and, ih _ cut, h]

theorem mask_bounded (s : Nat → Bool) (a n : Nat) : mask s a n < 2^n := by
  induction n generalizing a with
  | zero => simp [mask]
  | succ n ih =>
    have smaller := ih (a+1)
    rw [Nat.pow_succ]
    cases head : s a <;> simp [mask, head] <;> omega

theorem column_agrees (s : Nat → Bool) (n j : Nat) (hj : j < n) :
    (column n j).testBit (mask s 0 n) = s j := by
  rw [column_get _ _ _ hj (mask_bounded _ _ _)]
  simpa only [Nat.zero_add] using mask_testBit s 0 n j hj

private theorem count_columns (s : Nat → Bool) (n a b : Nat) (room : a+b ≤ n) :
    ((List.range' a b).map (column n)).countP (fun c => c.testBit (mask s 0 n)) = count s a b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    have here : a < n := by omega
    have rest := ih (a+1) (by omega)
    simp only [List.range'_succ, List.map_cons, List.countP_cons, count, rest, column_agrees s n a here]
    omega

def legalAP (n : Nat) (r : Nat × Nat) : Bool := decide (0 < r.2 ∧ r.1+3*r.2 < n)

def blockers (n : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a,d) :: rs =>
      (((column n a &&& column n (a+d)) &&& column n (a+2*d)) &&& column n (a+3*d))
        ||| blockers n rs

theorem valid_rows_clear {s : Nat → Bool} {n : Nat} (hf : Free s n) (rs : List (Nat × Nat))
    (legal : ∀ r ∈ rs, legalAP n r = true) : (blockers n rs).testBit (mask s 0 n) = false := by
  induction rs with
  | nil => simp [blockers]
  | cons r rs ih =>
    rcases r with ⟨a,d⟩
    have tail := ih (fun x hx => legal x (List.mem_cons_of_mem _ hx))
    obtain ⟨pos, last⟩ := of_decide_eq_true (legal (a,d) (by simp))
    simp only [blockers, Nat.testBit_or, Nat.testBit_and, tail, Bool.or_false,
      column_agrees s n a (by omega), column_agrees s n (a+d) (by omega),
      column_agrees s n (a+2*d) (by omega), column_agrees s n (a+3*d) last]
    apply Bool.eq_false_iff.mpr
    intro all
    obtain ⟨⟨⟨p,q⟩,r⟩,t⟩ := by simpa only [Bool.and_eq_true] using all
    exact hf a d pos last p q r t

def apRows (n : Nat) :=
  ((List.range n).flatMap (fun a => (List.range n).map (fun d => (a,d)))).filter (legalAP n)

def validMasks (n k : Nat) : Nat :=
  let domain := 2^(2^n)-1
  let counts := populations ((List.range' 0 n).map (column n))
  let selected := select domain counts k
  selected ^^^ (selected &&& blockers n (apRows n))

theorem valid_member {s : Nat → Bool} {n k : Nat} (hf : Free s n) (counted : count s 0 n = k) :
    (validMasks n k).testBit (mask s 0 n) = true := by
  have dom : (2^(2^n)-1).testBit (mask s 0 n) = true := by
    simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using mask_bounded s 0 n
  have cardinal := (population_at (mask s 0 n) ((List.range' 0 n).map (column n))).trans
    ((count_columns s n 0 n (by omega)).trans counted)
  have selected := select_keeps dom _ k cardinal
  have clear := valid_rows_clear hf (apRows n) (fun _ h => (List.mem_filter.mp h).2)
  simp [validMasks, Nat.testBit_xor, Nat.testBit_and, selected, clear]
end Erdos142Interval90.TruthColumns

namespace Erdos142Interval90.TwoBlockCensus
open FourTermInterval FourTermInterval.Extrema

theorem shift_mask (s : Nat → Bool) (base start width : Nat) :
    mask (fun i => s (base+i)) start width = mask s (base+start) width := by
  induction width generalizing start with
  | zero => rfl
  | succ n ih => simp only [mask,ih,Nat.add_assoc]

structure Row where
  start : Nat
  step : Nat
  positive : 0 < step
  room : start+3*step < 45
end Erdos142Interval90.TwoBlockCensus

namespace Erdos142Interval90.RankedTails
open Erdos142Interval90.TruthColumns

/-- The bits of a column describe the corresponding site in every ranked word. -/
structure Pool where
  length : Nat
  word : Nat → Nat
  col : Nat → Nat
  correct : ∀ i, i < length → ∀ j, (col j).testBit i = (word i).testBit j

def Occurs (p : Pool) (w : Nat) : Prop := ∃ i, i < p.length ∧ p.word i = w

def empty : Pool where
  length := 0
  word := fun _ => 0
  col := fun _ => 0
  correct := by intro i h; omega

def single (w : Nat) : Pool where
  length := 1
  word := fun _ => w
  col := fun j => if w.testBit j then 1 else 0
  correct := by
    intro i h j
    have zero : i = 0 := by omega
    subst i
    cases b : w.testBit j <;> simp [b]

def append (a b : Pool) : Pool where
  length := a.length+b.length
  word := fun i => if i < a.length then a.word i else b.word (i-a.length)
  col := fun j => TruthColumns.append (a.col j) (b.col j) a.length
  correct := by
    intro i within j
    rw [TruthColumns.append_get]
    by_cases first : i < a.length
    · simpa only [if_pos first] using a.correct i first j
    · simpa only [if_neg first] using b.correct (i-a.length) (by omega) j

theorem occurs_left {a : Pool} (b : Pool) {w : Nat} (h : Occurs a w) :
    Occurs (append a b) w := by
  obtain ⟨i,inside,same⟩ := h
  refine ⟨i,by change i<a.length+b.length; omega,?_⟩
  simpa only [append,if_pos inside] using same

theorem occurs_right (a : Pool) {b : Pool} {w : Nat} (h : Occurs b w) :
    Occurs (append a b) w := by
  obtain ⟨i,inside,same⟩ := h
  refine ⟨a.length+i,by change a.length+i<a.length+b.length; omega,?_⟩
  have above : ¬a.length+i<a.length := by omega
  have offset : a.length+i-a.length=i := by omega
  simpa only [append,if_neg above,offset] using same

def raise (n : Nat) (p : Pool) : Pool where
  length := p.length
  word := fun i => p.word i ||| 2^n
  col := fun j => if j = n then 2^p.length-1 else p.col j
  correct := by
    intro i inside j
    by_cases same : j=n
    · subst j
      simp [Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,inside]
    · have reverse : n ≠ j := Ne.symm same
      simp only [if_neg same,Nat.testBit_or,Nat.testBit_two_pow_of_ne reverse,Bool.or_false,p.correct i inside]

theorem occurs_raise {p : Pool} {w : Nat} (n : Nat) (h : Occurs p w) :
    Occurs (raise n p) (w ||| 2^n) := by
  obtain ⟨i,inside,same⟩ := h
  exact ⟨i,inside,by change p.word i ||| 2^n = w ||| 2^n; rw [same]⟩

end Erdos142Interval90.RankedTails

namespace Erdos142Interval90.PackedLeft
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.RankedTails Erdos142Interval90.TwoBlockCensus Erdos142Interval90.PhysicalDecision

def hasFront (front q : Nat) : Bool := if q < 22 then front.testBit q else true
def columnAt (p : Pool) (q : Nat) : Nat := if q < 22 then 2^p.length-1 else p.col (q-22)

private theorem present {p : Pool} {id : Nat} (inside : id < p.length)
    {s : Nat → Bool} {front : Nat} (held : Known s front) (tail : p.word id = mask s 22 23)
    (q : Nat) (short : q < 45) (frontHit : hasFront front q = true)
    (tailHit : (columnAt p q).testBit id = true) : s q = true := by
  by_cases low : q < 22
  · exact (held q (by simpa only [hasFront,if_pos low] using frontHit)).2
  · have col : (p.col (q-22)).testBit id = true := by simpa only [columnAt,if_neg low] using tailHit
    rw [p.correct id inside,tail,mask_testBit s 22 23 (q-22) (by omega)] at col
    simpa only [show 22+(q-22)=q by omega] using col

structure Filter (p : Pool) where
  trigger : Nat → Bool
  rejected : Nat
  clear : ∀ {s : Nat → Bool} {id front : Nat}, id < p.length → Free s 90 → Known s front →
    p.word id = mask s 22 23 → trigger front = true → rejected.testBit id = false

def compile (p : Pool) (r : Row) : Filter p where
  trigger := fun front => hasFront front r.start && hasFront front (r.start+r.step) &&
    hasFront front (r.start+2*r.step) && hasFront front (r.start+3*r.step)
  rejected := columnAt p r.start &&& columnAt p (r.start+r.step) &&&
    columnAt p (r.start+2*r.step) &&& columnAt p (r.start+3*r.step)
  clear := by
    intro s id front inside free held tail trigger
    simp only [Bool.and_eq_true] at trigger
    apply Bool.eq_false_iff.mpr
    intro hit
    simp only [Nat.testBit_and,Bool.and_eq_true] at hit
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := trigger
    obtain ⟨⟨⟨e,f⟩,g⟩,h⟩ := hit
    have last := r.room
    exact free r.start r.step r.positive (by omega)
      (present inside held tail _ (by omega) a e)
      (present inside held tail _ (by omega) b f)
      (present inside held tail _ (by omega) c g)
      (present inside held tail _ last d h)

def filterRows {p : Pool} (front : Nat) : List (Filter p) → Nat → Nat
  | [], live => live
  | r :: rs, live => filterRows front rs (if r.trigger front then live ^^^ (live &&& r.rejected) else live)

theorem kept {p : Pool} {s : Nat → Bool} {id front : Nat} (inside : id < p.length)
    (free : Free s 90) (held : Known s front) (tail : p.word id = mask s 22 23)
    (rows : List (Filter p)) (live : Nat) (member : live.testBit id = true) :
    (filterRows front rows live).testBit id = true := by
  induction rows generalizing live with
  | nil => exact member
  | cons r rs ih =>
    apply ih
    cases active : r.trigger front
    · simpa [active] using member
    · simp [active,Nat.testBit_xor,Nat.testBit_and,member,r.clear inside free held tail active]

def scan (accept : Nat → Bool) : Nat → Nat → Bool
  | 0, live => decide (live = 0)
  | fuel+1, live => live == 0 ||
      (let i := Nat.log2 live
       accept i && scan accept fuel (live ^^^ 2^i))

theorem scan_member {accept : Nat → Bool} (fuel live i : Nat) (member : live.testBit i = true)
    (ok : scan accept fuel live = true) : accept i = true := by
  induction fuel generalizing live with
  | zero =>
    have empty : live = 0 := of_decide_eq_true ok
    subst live
    simp at member
  | succ k ih =>
    simp only [scan,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at ok
    rcases ok with empty | ⟨yes,next⟩
    · subst live
      simp at member
    · by_cases same : Nat.log2 live = i
      · simpa only [same] using yes
      · apply ih _ _ next
        rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne same,member]
        decide

end Erdos142Interval90.PackedLeft

namespace Erdos142Interval90.PackedLeft
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema
open Erdos142Interval90.RankedTails Erdos142Interval90.TwoBlockCensus
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.TruthColumns

abbrev caps : List Nat := [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14]

def upper (n board : Nat) : Nat := min (bound caps n) (count board.testBit 0 n)

def rules (p : Pool) (j : Nat) : List (Filter p) :=
  (List.range 15).filterMap fun d =>
    if h : 0 < d ∧ j+3*d < 45 ∧ 22 ≤ j+3*d then
      let r := compile p ⟨j,d,h.1,h.2.1⟩
      if r.rejected = 0 then none else some r
    else none

def visit (p : Pool) (rows : Nat → List (Filter p)) (test : Nat → Bool) :
    Nat → Nat → Nat → Nat → Bool
  | _, front, 0, live => scan (fun i => test (front ||| (p.word i <<< 22))) p.length live
  | 0, _, _+1, _ => true
  | n+1, front, k+1, live =>
    let board := ImplicitTwelve.permitted front
    let insert := front ||| 2^n
    live == 0 || (decide (upper (n+1) board < k+1) ||
      (visit p rows test n front (k+1) live &&
        (!(board.testBit n) || visit p rows test n insert k (filterRows insert (rows n) live))))

theorem visit_sound {s : Nat → Bool} {p : Pool} {id : Nat} (inside : id < p.length)
    (free : Free s 90) (tail : p.word id = mask s 22 23) (rows : Nat → List (Filter p))
    (test : Nat → Bool) {P : Prop}
    (finish : ∀ front, Known s front → test (front ||| (p.word id <<< 22)) = true → P)
    (n front k live : Nat) (small : n ≤ 22) (held : Known s front)
    (actual : count s 0 n = k) (member : live.testBit id = true)
    (ok : visit p rows test n front k live = true) : P := by
  induction n generalizing front k live with
  | zero =>
    cases k with
    | zero => exact finish front held (scan_member p.length live id member ok)
    | succ k => simp [count] at actual
  | succ n ih =>
    cases k with
    | zero => exact finish front held (scan_member p.length live id member ok)
    | succ k =>
      have valid : ImplicitTwelve.Supports s (ImplicitTwelve.permitted front) := ImplicitTwelve.supported free held
      have interval := bound_sound (show CapsValid caps from ForwardCap44.all) free 0 (n+1) (by omega)
      have population := count_mono (s := s) (t := (ImplicitTwelve.permitted front).testBit) 0 (n+1)
        (fun i _ hi selected => valid i (by omega) selected)
      have limited : k+1 ≤ upper (n+1) (ImplicitTwelve.permitted front) := by
        rw [←actual]
        exact Nat.le_min.mpr ⟨interval,population⟩
      simp only [visit,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.and_eq_true] at ok
      rcases ok with empty | cut | ⟨off,on⟩
      · subst live
        simp at member
      · omega
      · have split := count_append s 0 n 1
        cases chosen : s n with
        | false =>
          have zero : count s n 1 = 0 := by simp [count,chosen]
          rw [Nat.zero_add,zero] at split
          exact ih front (k+1) live (by omega) held (by omega) member off
        | true =>
          have one : count s n 1 = 1 := by simp [count,chosen]
          rw [Nat.zero_add,one] at split
          let next := front ||| 2^n
          have more : Known s next := by
            intro i b
            simp only [next,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at b
            rcases b with old | same
            · exact held i old
            · subst i
              exact ⟨by omega,chosen⟩
          have available := valid n (by omega) chosen
          have step : visit p rows test n next k (filterRows next (rows n) live) = true := by
            simpa [next,available] using on
          exact ih next k _ (by omega) more (by omega) (kept inside free more tail (rows n) live member) step

end Erdos142Interval90.PackedLeft

namespace Erdos142Interval90.PhysicalTailPool
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.RankedTails Erdos142Interval90.TruthColumns

/-- Index the physical suffixes whose bits occur in a truth table. A branch with
no selected suffixes contributes no indices. The width decreases at every call. -/
def decode : Nat → Nat → Pool
  | 0, v => if v.testBit 0 then single 0 else empty
  | n+1, v =>
    if v = 0 then empty
    else RankedTails.append (decode n (v % 2^(2^n))) (raise n (decode n (v >>> 2^n)))

theorem decode_contains (n v w : Nat) (within : w < 2^n) (hit : v.testBit w = true) :
    Occurs (decode n v) w := by
  induction n generalizing v w with
  | zero =>
    have zero : w = 0 := by simpa using within
    subst w
    simpa only [decode,hit,if_true] using
      (show Occurs (single 0) 0 from ⟨0,by decide,rfl⟩)
  | succ n ih =>
    have nonzero : v ≠ 0 := by
      intro e
      subst v
      simp at hit
    have step : 2^(n+1) = 2^n*2 := Nat.pow_succ 2 n
    rw [decode,if_neg nonzero]
    by_cases low : w < 2^n
    · apply occurs_left
      apply ih _ _ low
      simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨low,hit⟩
    · have offset : w-2^n < 2^n := by omega
      have shifted : (v >>> 2^n).testBit (w-2^n) = true := by
        rw [Nat.testBit_shiftRight]
        have a : 2^n + (w-2^n) = w := by omega
        have b : w-2^n + 2^n = w := by omega
        simpa only [a,b] using hit
      have occurs := occurs_right (decode n (v % 2^(2^n)))
        (occurs_raise n (ih _ _ offset shifted))
      have same : (w-2^n) ||| 2^n = w := by
        rw [Nat.or_two_pow_eq_add_of_lt offset]
        omega
      simpa only [same] using occurs

/-- The 23-site physical rows and the binary digit sum determine the entire suffix pool. -/
def family (k : Nat) : Pool := decode 23 (validMasks 23 k)

theorem family_contains {s : Nat → Bool} {k : Nat} (free : Free s 23) (size : count s 0 23 = k) :
    Occurs (family k) (mask s 0 23) :=
  decode_contains 23 _ _ (mask_bounded s 0 23) (valid_member free size)

end Erdos142Interval90.PhysicalTailPool

namespace Erdos142Interval90.LeftTwentyThree
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema
open Erdos142Interval90.RankedTails Erdos142Interval90.PackedLeft
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.TruthColumns

/-- Check the 22-site prefix for a fixed rank of the 23-site suffix. -/
def checkRank (test : Nat → Bool) (k : Nat) : Bool :=
  let p := PhysicalTailPool.family k
  visit p (rules p) test 22 0 (23-k) (2^p.length-1)

private theorem joined {s : Nat → Bool} {front suffix : Nat} (held : Known s front)
    (tail : suffix = mask s 22 23) : Known s (front ||| (suffix <<< 22)) := by
  intro i hit
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  rcases hit with old | ⟨ge,bit⟩
  · exact held i old
  · rw [tail] at bit
    by_cases small : i-22 < 23
    · rw [mask_testBit s 22 23 (i-22) small] at bit
      exact ⟨by omega,by simpa only [show 22+(i-22)=i by omega] using bit⟩
    · have bound := mask_bounded s 22 23
      have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound
        (Nat.pow_le_pow_right Nat.zero_lt_two (show 23 ≤ i-22 by omega)))
      exact False.elim (Bool.noConfusion (bit.symm.trans zero))

theorem rank_covers {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23)
    (k : Nat) (size : count s 22 23 = k) (test : Nat → Bool) {P : Prop}
    (finish : ∀ w, Known s w → test w = true → P) (checked : checkRank test k = true) : P := by
  let p := PhysicalTailPool.family k
  let t := fun j => s (22+j)
  have legal : Free t 23 := by
    intro a d pos room h q r z
    exact free (22+a) d pos (by omega) h
      (by simpa only [t,Nat.add_assoc] using q) (by simpa only [t,Nat.add_assoc] using r)
      (by simpa only [t,Nat.add_assoc] using z)
  have total : count t 0 23 = k := by simpa only [t,count_translate,Nat.add_zero] using size
  obtain ⟨id,inside,word⟩ := PhysicalTailPool.family_contains legal total
  have tail : p.word id = mask s 22 23 := by
    simpa only [t,TwoBlockCensus.shift_mask,Nat.add_zero] using word
  have countSum := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + count s 22 23 at countSum
  apply visit_sound inside free tail (rules p) test _ 22 0 (23-k) _
    (by decide) _ (by omega) _ checked
  · intro front held yes
    exact finish _ (joined held tail) yes
  · intro i b
    simp at b
  · simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using inside

/-- Each rank is independently checkable and sufficient for the selections in its domain. -/
theorem covers {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23)
    (test : Nat → Bool) {P : Prop} (finish : ∀ w, Known s w → test w = true → P)
    (checked : ∀ k, 10 ≤ k → k ≤ 14 → checkRank test k = true) : P := by
  let k := count s 22 23
  have front : count s 0 22 ≤ 13 := bound_sound ForwardCap44.all free 0 22 (by decide)
  have hi : k ≤ 14 := bound_sound ForwardCap44.all free 22 23 (by decide)
  have split := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + k at split
  exact rank_covers free left k rfl test finish (checked k (by omega) hi)

/-- A single closed Boolean check may be used in place of the five rank receipts. -/
def checkAll (test : Nat → Bool) : Bool := (List.range' 10 5).all (checkRank test)

theorem all_covers {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23)
    (test : Nat → Bool) {P : Prop} (finish : ∀ w, Known s w → test w = true → P)
    (checked : checkAll test = true) : P := by
  apply covers free left test finish
  intro k lo hi
  apply List.all_eq_true.mp checked k
  exact List.mem_range'_1.mpr ⟨lo,by omega⟩

end Erdos142Interval90.LeftTwentyThree
end OMA.Erdos142P23Suffix

namespace OMA.Erdos142.Omission

/-- Count the physically missing sites on a list of possible omissions. -/
def weight (missing : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if missing x then 1 else 0) + weight missing xs

def Needs (missing : Nat → Bool) (xs : List Nat) : Prop :=
  ∃ x ∈ xs, missing x = true

theorem positive_of_witness {missing : Nat → Bool} {xs : List Nat}
    (h : Needs missing xs) : 0 < weight missing xs := by
  obtain ⟨x, hx, on⟩ := h
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with eq | later
    · subst y
      simp [weight, on]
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
    have both := Bool.and_eq_true.mp certified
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
def visible (lookup : RowDB) (universe held : List Nat) (key : Nat) : Option (List Nat) :=
  match lookup key with
  | none => none
  | some row => if row.all universe.contains then some (rest row held) else none

theorem visible_sound {missing : Nat → Bool} (lookup : RowDB)
    (required : ∀ key row, lookup key = some row → Needs missing row)
    (universe held : List Nat) (locked : ∀ x ∈ held, missing x = false)
    (key : Nat) (residual : List Nat) (found : visible lookup universe held key = some residual) :
    Needs missing residual ∧ ∀ x ∈ residual, x ∈ universe := by
  cases readBack : lookup key with
  | none => simp [visible, readBack] at found
  | some row =>
    by_cases active : row.all universe.contains = true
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

def visibleRows (lookup : RowDB) (universe held : List Nat) :
    List Nat → Option (List (List Nat))
  | [] => some []
  | key::keys =>
    match visible lookup universe held key, visibleRows lookup universe held keys with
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
    (universe : List Nat) (requiredCount : Nat) :
    List Nat → List Nat → List Tree → Bool
  | _, [], [] => true
  | earlier, x::xs, child::children =>
    next (rest universe [x]) earlier requiredCount child &&
      checkChildren next universe requiredCount (x::earlier) xs children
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
      have pair := Bool.and_eq_true.mp accepted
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
    obtain ⟨inside, allLeft⟩ := Bool.and_eq_true.mp active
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

structure RankedAP where
  key : Nat
  sites : List Nat
  degree : Nat

def activeProgressions (keys : List Nat) (lookup : RowDB)
    (universe : List Nat) : List RankedAP :=
  keys.filterMap fun key => do
    let sites ← lookup key
    if sites.all universe.contains then return ⟨key, sites, 0⟩ else none

def eligibleProgressions (pool : List RankedAP) (universe held : List Nat) : List RankedAP :=
  let current := pool.filterMap fun row =>
    if row.sites.all universe.contains then
      let remaining := rest row.sites held
      if remaining.isEmpty then none else some { row with sites := remaining }
    else none
  let counts : Array Nat := current.foldl (fun totals row =>
    row.sites.foldl (fun frequencies j => frequencies.modify j (fun n => n + 1)) totals)
    (Array.replicate 90 0)
  let scored := current.map fun row =>
    {row with degree := row.sites.foldl (fun n j => n + counts[j]?.getD 0) 0}
  scored.mergeSort fun a b =>
    if a.sites.length != b.sites.length then decide (a.sites.length < b.sites.length)
    else if a.degree != b.degree then decide (a.degree < b.degree)
    else decide (a.key ≤ b.key)

def takeDisjoint : List RankedAP → Nat → List Nat → List Nat
  | [], _, _ => []
  | _ :: _, 0, _ => []
  | first :: others, need + 1, held =>
    if first.sites.any held.contains then takeDisjoint others (need + 1) held
    else first.key :: takeDisjoint others need (first.sites ++ held)

def realizeChildren (next : List Nat → List Nat → Nat → OmissionHint → Option Tree)
    (universe : List Nat) (need : Nat) : List Nat → List Nat → List OmissionHint → Option (List Tree)
  | _, [], [] => some []
  | earlier, x :: xs, child :: children => do
    let first ← next (rest universe [x]) earlier need child
    let more ← realizeChildren next universe need (x :: earlier) xs children
    return first :: more
  | _, _, _ => none

def realizeHints (lookup : RowDB) (pool : List RankedAP) :
    Nat → List Nat → List Nat → Nat → OmissionHint → Option Tree
  | 0, _, _, _, _ => none
  | _ + 1, _, _, 0, _ => some .enough
  | _ + 1, _, _, _ + 1, .enough => some .enough
  | _ + 1, _, _, _ + 1, .complete key => some (.completed key)
  | _ + 1, universe, held, need + 1, .matching preferred =>
    let rows := eligibleProgressions pool universe held
    let before := preferred.filterMap fun key => rows.find? (fun r => r.key == key)
    some (.matching (takeDisjoint (before ++ rows) (need + 1) []))
  | fuel + 1, universe, held, need + 1, .branch key hints => do
    let sites ← visible lookup universe held key
    let children ← realizeChildren (realizeHints lookup pool fuel) universe need held sites hints
    return .branch key children

def hintedTree (book : HintAlphabet) (keys : List Nat) (e : Entry) : Option Tree := do
  let (hint, ending) ← readHints book e.depth e.encoded
  if ending != 1 then none else
    let fixed := leftSites e.word
    let universe := available fixed
    let lookup := rightRow fixed
    let pool := activeProgressions keys lookup universe
    realizeHints lookup pool e.depth universe [] (universe.length - 17) hint

def hintedAccepted (book : HintAlphabet) (keys : List Nat) (e : Entry) : Bool :=
  match hintedTree book keys e with
  | none => false
  | some tree =>
    let fixed := leftSites e.word
    verify (rightRow fixed) e.depth (available fixed) [] ((available fixed).length - 17) tree

theorem hintedSound (book : HintAlphabet) (keys : List Nat) (e : Entry)
    (ok : hintedAccepted book keys e = true) : Statement e.word := by
  intro s free held
  cases result : hintedTree book keys e with
  | none => simp [hintedAccepted, result] at ok
  | some tree =>
    have accepted : verify (rightRow (leftSites e.word)) e.depth (available (leftSites e.word))
        [] ((available (leftSites e.word)).length - 17) tree = true := by
      simpa [hintedAccepted, result] using ok
    exact certified_right free (leftSites e.word) held 17 e.depth tree accepted

def useHints (book : HintAlphabet) (keys : List Nat) (e : Entry)
    (ok : hintedAccepted book keys e = true) : ProvedWord :=
  ⟨e.word, hintedSound book keys e ok⟩

def chosenBounds (refs : List (List ProvedWord × Nat)) : Dictionary :=
  sharedBounds (refs.filterMap fun pair => pair.1[pair.2]?)


private def hintsAlphabet : HintAlphabet := ⟨⟨[1,1,0,3,1,1,0,2,2,3,1,1,2], #[0,67,1,66,68,69,2,7,9,8,10,6,11,12,13,14,5,15]⟩,
  ⟨[0,0,0,0,1,5,21,70,134,123,87,68,62,52,34,28], #[165,336,515,1910,1911,2000,74,163,335,424,425,426,429,512,513,514,518,1733,1734,1820,1823,1909,1996,1998,1999,2086,2087,73,79,80,153,154,155,164,167,172,173,244,245,246,247,248,249,254,256,260,332,333,334,337,338,339,346,422,423,427,428,430,433,511,517,519,520,521,603,608,1213,1214,1288,1304,1378,1556,1634,1643,1726,1727,1729,1732,1816,1817,1818,1819,1822,1895,1907,1908,1912,1980,1990,1997,2070,2085,2161,2172,2250,2260,2435,64,65,66,67,68,69,70,75,76,84,86,152,156,157,158,159,160,161,162,166,168,170,171,242,243,250,251,253,255,259,331,340,342,344,347,421,431,432,434,510,516,600,601,602,604,605,606,607,693,694,695,782,1034,1123,1124,1212,1286,1287,1289,1297,1301,1302,1303,1376,1377,1385,1391,1456,1462,1463,1465,1546,1547,1551,1552,1554,1563,1632,1633,1638,1642,1644,1645,1717,1721,1722,1728,1731,1810,1811,1821,1894,1896,1904,1905,1906,1981,1982,1985,1987,1988,1991,1992,1994,2071,2072,2073,2074,2078,2079,2080,2081,2084,2160,2162,2167,2168,2169,2170,2171,2173,2174,2251,2257,2258,2259,2261,2340,2345,2347,2348,2433,2434,2522,63,71,72,77,78,81,82,83,85,151,169,241,252,258,330,341,343,345,419,420,509,599,688,689,690,691,692,755,778,779,842,853,1022,1031,1033,1106,1111,1119,1122,1198,1199,1200,1205,1206,1207,1208,1209,1295,1296,1298,1374,1375,1383,1384,1389,1390,1455,1460,1461,1464,1466,1467,1473,1474,1475,1545,1553,1555,1564,1565,1630,1631,1635,1636,1637,1640,1641,1718,1719,1720,1723,1724,1725,1738,1805,1808,1809,1812,1814,1815,1891,1892,1893,1897,1898,1899,1901,1902,1903,1983,1984,1986,1989,1993,1995,2075,2082,2083,2163,2165,2166,2252,2255,2256,2341,2342,2344,2346,2430,2431,2432,2520,2521,62,150,240,257,310,418,507,508,576,597,598,777,780,781,840,843,844,854,868,869,933,940,942,943,956,1018,1020,1029,1032,1103,1104,1105,1107,1108,1109,1110,1118,1120,1121,1194,1210,1211,1278,1281,1282,1283,1284,1285,1299,1300,1365,1368,1369,1370,1371,1372,1373,1382,1386,1387,1388,1454,1476,1477,1542,1544,1550,1562,1627,1649,1651,1652,1715,1716,1736,1804,1806,1807,1813,1825,1900,2076,2077,2164,2253,2254,2343,61,239,309,328,329,396,417,575,577,596,663,665,666,686,687,752,753,754,762,763,764,776,841,866,867,924,926,932,1015,1017,1019,1021,1027,1028,1030,1039,1041,1102,1117,1192,1195,1196,1204,1277,1279,1280,1293,1364,1366,1380,1451,1453,1458,1470,1471,1472,1543,1548,1549,1559,1561,1639,1647,1650,1730,1737,1803,1913,149,221,237,238,308,395,485,506,664,674,751,760,761,770,835,836,838,839,850,851,852,864,925,927,928,930,931,937,941,944,1016,1025,1026,1042,1099,1114,1115,1116,1129,1130,1190,1191,1193,1216,1217,1290,1292,1294,1363,1367,1457,1459,1469,1541,1557,1560,1628,1629,1648,1735,1824,1826,43,60,132,220,307,327,416,483,488,573,574,591,594,595,661,670,673,682,684,685,748,750,774,837,848,849,865,929,939,951,954,955,1012,1013,1014,1038,1040,1100,1101,1112,1113,1127,1128,1188,1197,1379,1452,1478,1540,1558,1646,1739,148,219,236,326,397,399,413,415,484,486,487,494,583,593,678,683,749,773,775,847,860,863,936,952,1011,1043,1126,1187,1201,1203,1215,1381,1468,1539,47,57,59,131,325,398,414,502,505,572,592,672,768,769,857,858,859,861,862,934,935,938,949,950,1023,1035,1037,1291]⟩⟩
private def allAPKeys : List Nat := [43,47,48,52,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,131,132,140,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,219,220,221,223,230,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,307,308,309,310,314,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,395,396,397,398,399,402,403,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,483,484,485,486,487,488,491,492,493,494,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,572,573,574,575,576,577,579,580,583,584,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,660,661,662,663,664,665,666,667,668,670,671,672,673,674,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,747,748,749,750,751,752,753,754,755,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,856,857,858,859,860,861,862,863,864,865,866,867,868,869,923,924,925,926,927,928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,949,950,951,952,953,954,955,956,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1025,1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,1043,1099,1100,1101,1102,1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1187,1188,1189,1190,1191,1192,1193,1194,1195,1196,1197,1198,1199,1200,1201,1203,1204,1205,1206,1207,1208,1209,1210,1211,1212,1213,1214,1215,1216,1217,1276,1277,1278,1279,1280,1281,1282,1283,1284,1285,1286,1287,1288,1289,1290,1291,1292,1293,1294,1295,1296,1297,1298,1299,1300,1301,1302,1303,1304,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,1373,1374,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1451,1452,1453,1454,1455,1456,1457,1458,1459,1460,1461,1462,1463,1464,1465,1466,1467,1468,1469,1470,1471,1472,1473,1474,1475,1476,1477,1478,1539,1540,1541,1542,1543,1544,1545,1546,1547,1548,1549,1550,1551,1552,1553,1554,1555,1556,1557,1558,1559,1560,1561,1562,1563,1564,1565,1627,1628,1629,1630,1631,1632,1633,1634,1635,1636,1637,1638,1639,1640,1641,1642,1643,1644,1645,1646,1647,1648,1649,1650,1651,1652,1715,1716,1717,1718,1719,1720,1721,1722,1723,1724,1725,1726,1727,1728,1729,1730,1731,1732,1733,1734,1735,1736,1737,1738,1739,1803,1804,1805,1806,1807,1808,1809,1810,1811,1812,1813,1814,1815,1816,1817,1818,1819,1820,1821,1822,1823,1824,1825,1826,1891,1892,1893,1894,1895,1896,1897,1898,1899,1900,1901,1902,1903,1904,1905,1906,1907,1908,1909,1910,1911,1912,1913,1980,1981,1982,1983,1984,1985,1986,1987,1988,1989,1990,1991,1992,1993,1994,1995,1996,1997,1998,1999,2000,2070,2071,2072,2073,2074,2075,2076,2077,2078,2079,2080,2081,2082,2083,2084,2085,2086,2087,2160,2161,2162,2163,2164,2165,2166,2167,2168,2169,2170,2171,2172,2173,2174,2250,2251,2252,2253,2254,2255,2256,2257,2258,2259,2260,2261,2340,2341,2342,2343,2344,2345,2346,2347,2348,2430,2431,2432,2433,2434,2435,2520,2521,2522]
private def checkedHints (e : Entry) (ok : hintedAccepted hintsAlphabet allAPKeys e = true) : ProvedWord := useHints hintsAlphabet allAPKeys e ok
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank0 : List ProvedWord := [
  checkedHints ⟨6226927551415, 11, 0xb70cdf0d755b5b7f60dbdedf7737719e665dd44990bbcd5535ef47775b71f3114e9210c0a324b808e91de80af899324b87499cb7cade2b70adf1ab6f633bd63077632714614b7f2dc85b9d9cef1b65298a53ca798ab48914afe0e0933cd925e5c97ea943447d629d46f4e194465cf89dd38731895f59e19da3825326f1c8f8431a336348f83b2ae9fb498751f870a46397f13cc9e0921779ee5b9d9d⟩ (by decide +kernel),
  checkedHints ⟨6226927553431, 11, 0x16e32b6b6fec1b7bdb8ed8bb98092171aa48c0278690bbcd55d1ddd6cd029fc9797dc7d69d949378b824b82470e5b856f15b90b8d5b7be1deb183bb1938a30a5bf96e42dcece778db0a4e491c53433b4704b4ed326f1c8f8431a336348f83b2ae9fb498751f870a46397f13cc9e0921779ee5b9d9d⟩ (by decide +kernel),
  checkedHints ⟨6226927553435, 12, 0xf0cc1182309f411bdb9ba4f79e1ad36aa91fbd1ddd6d6662518e5b90a3ce35d9db6f7c3b3166531c338459d47214138d5676037ac60eeb4ec325c629c539693053f9653ea5bf96e429cef1b6149c9238a686768e0969da64de391f0863466c691f07655d3f6930ea3f0e148c72fe27993c1242ef23cf72dcc75⟩ (by decide +kernel),
  checkedHints ⟨6226927553437, 11, 0x15c6e6f8de5a6d5523f7a3bbad8056bd1f14d726e5b82485c6bb3be1deb183bb1938a30a5bf96e42dcece778db0a4e491c53433b4704b4ed326f1c8f8431a336348f83b2ae9fb498751f870a46397f13cc9e0921779ee5b9d9d⟩ (by decide +kernel),
  checkedHints ⟨6376521391195, 16, 0x2013f5b9db613ba300492ec4d21446f9507ff6abd9d6ee7b0f1935990babd19dfade1deced7afbac1f69f313ba3fff9f5e4c793ed35f617bfaee46de2a3e4dfd13fbfbf417dc5fee8b3049b650635d1b0b5bfa659b31a24c8589ae341233bebf64bdff589bfa5beb8ec0a6312d4418e99f2fc4d9bfa5befefd05f717fbd2cc62614b4e35dbb89490fd2cd1806771a09fce95f163048437a500ce0971ac2c4dcea33a23b0a5a55a1d1c96382bc4dceb37f5c760063e33dd3a0f6028cc8f19ee9f3a822b81559f89a83d808afd1c0593c12f89b9d66fefefd05f717fb3f284470c3156f13485ebfdc86d0e26b0d8314e4ae4570024f03e2690ae3757da0f682da5f214183c4d217cb4fca10cf1343bac36156ae26223f4752d6298c8e5ee682bfe5e2690a0924924a7d1c46c8fb4789a0961b088e3144a3123e0f13470672388fd1c2831f003dc3e268248571b9d4674793e43abd529d⟩ (by decide +kernel),
  checkedHints ⟨6384529464493, 13, 0x44a35c4d4804bb86f98239f7f28b34918d6667770488d2e4e7bdc90b2fedfb6c3b76d8f46cc6692076e166d9701487b939eccef46cfae26725353fcc28f446aaf54ff369e909cfbb1ec094e3166900c711c1389435095f08e3140c98115e23f470480adbf713b5e4ea3546023876fa50ca743fa9a35a3ca763f6cb36431d3b1fa43f9952319d51c19c1223b094e28cc8d23c93546d274b3123b1facda1930aa7d2758de26123e0e11c3b594749448c893d8b659c33ad23e4f32e253aa3031ee9c065025768f0cec7e87cdcba354b964f28ecb33a74671430d4e20b3127993d8fd0e10091f538353f52f03d9b70480a4393af54b9e1d⟩ (by decide +kernel),
  checkedHints ⟨7476033018971, 13, 0x8113abd09efd6eced7af877dd623321f311a03b237f5dc2f6613929c4cf1ff4974797dfed0fd84fb18b30c98033c4db8a27f9cea23b1b2a2b6866598926059b33c4db8827d7ec97b1c1b47029c4d41ef57d86d3be4e268273ab0d8314e4ae4570024f03e26eafb41ec5949f086e9348e8ac70672388fd1c2831f003dc3e268273adc7f91e5c743abd5⟩ (by decide +kernel),
  checkedHints ⟨7484041092269, 10, 0x4f8d8f673ee8a6793a2d6c9ed18853333ec7e3bcdc7276677a365e4db1de484e7dd8f69239a39612be234124373b71de36d21eb1e24ee20989dfcb3d289419f049e940a6e49833826e223b451c9200a686768e09128c48f8385063e007b87826e3b121de7274b9⟩ (by decide +kernel),
  checkedHints ⟨7498385009047, 12, 0x7ba74530bba389ec5e7efb76f49fb75e5844752d03b9c53808e3f2fe5b90ec62a9b539ddcedb0f46828ae005bd13b1d1a6dbcbf763ed9b69a344bcb6c7477edde94fa1e259a34b1fa50b1aa3a242690bcb743925158022bf4768e79a2920238c5188c54711fa3a24268749a479258598314c4afaced1d12124de2e749bb2e30748e1418f801ee1e8909a43b18aa6d7ba9f5⟩ (by decide +kernel),
  checkedHints ⟨7498385009051, 13, 0x3cc606f7a77e3ec47da0ba57d17cf6247efdbb76e6253227dbaf2d8b303b9c5390804721f2d88b4f808af11d4b41057fcb90a276315437a7d4da9cec8ab8ddb36cda6abd11f7e3efa760224db76247d21bcbf763ed076cdb0e27b123f7a3bf6ef4a7d0f12cd1a58fd2858d51d1213485e5ba1c928ac0115fa3b473cd149011c628c462a388fd1d121343a4d23c92c2cc18a6257d6768e890926f173a4dd97183a470a0c7c00f70f4484d21d8c5521a6d4faf75⟩ (by decide +kernel),
  checkedHints ⟨7498385009053, 13, 0x1b2cd5365f7513cf3696e1379eddfd57be3efa77abd88fb05dd117cf63c3af3f48fdfb762bb9fe5c2ffa5bd86f6f49fb75e5844752d03b9c53808e3f2fe5b90ec78762aa0d39ddcec05992b3448e4f3ba163664d5ddd1363eb14c577744ec426c5566a1bd96f60449b6ec48fbcbf763ed9b683b1c4f6247ef477edde94fa1e259a34b1fa50b1aa3a242690bcb743925158022bf4768e79a2920238c5188c54711fa3a24268749a479258598314c4afaced1d12124de2e749bb2e30748e1418f801ee1e8909a43b18aa6d7877ba9f5⟩ (by decide +kernel),
  checkedHints ⟨7573191984871, 8, 0x42c9a242a8ec9e098deed6f47b16527c21ba4d23a2b655d3f6930ea3f0e148c72fe27993c1303579⟩ (by decide +kernel),
  checkedHints ⟨7589298112231, 6, 0x6f262ca4f843749a47456caba7ed261d47e1c2918e5fc4f32782579⟩ (by decide +kernel),
  checkedHints ⟨7745110915255, 12, 0x1398f637ddf0d831567ebbbf2d24763e80d9e259f1ee6b4e947f9980a61adc7bbe777d8c25f966a63a5bdbf6c21e80dd51ec77b6e3ed27663d9c2889321076f0a87f4bbbc1ec2a3fc6fbbe1bc1f67a4c8b364b8491e539d39526c940b3363f4a3926d2bb56f51c19c859abf203603a7f8bf3839801c22cc4ae75f77e7e33559b77dd988fe8d9b485d93849f27f166d0ed2eef07b0ca49fb8b8e4bbe4e23c2bf96464f929f358b3863653793e633d3e65eb272d54fbe4c12845ab1275324593fcc9c04d74f8a4c49fa5bc0b7f8790bf3c2ec63af55⟩ (by decide +kernel),
  checkedHints ⟨7805240457399, 12, 0x50bc1efc23d237efe8f8bf7f707b35786c31567ebbbf2d24763e80d9e259f1ee6b4e947f9980a61adc7bbe777d8c259abf3bd4b7b7ed9b1321ec0ee8fb01b043d35ebf5da4cd0fe26bd81dd8ef6dc7da4ec0637a5f12950e7260cff136de1bc1f67a4c8b364b8491e539d39526c940b3363f4a3926d2bb56f51c19c859ae8fb01b398fe2b14bbbb4f15f1f999d3fc5f936d089362b90977610c3447a312b8593dd7ddf9f89b6cd566d9d9382cda39084b553fc4f2166d2eef07b0ca49fb8b8e4bbe4e23c2bf96464f929f358b3863653793e633d3e65eb272d54fbe4c12845ab1275324593fcc9c04d74f8a4c49fa5bc0b7f8790bf3c2ec63af55⟩ (by decide +kernel),
  checkedHints ⟨7812756650167, 12, 0x46b300535ea4edc7d807fc7cf8cd5d8df77c37b0c31567df9aeefcb856aa3ceeae8c03dd9b747d9777cbfb00f3cee60cf546f89833d8fa036cee6791a47d27486068f07d24359a5f60e11c726292e389ab180f71adc7bbec5f92166a63afdb6c4c87ba3ef658772cf870b03bf135e80ae3ed27663d8f499166c970923ca73a72a4d9281666c7e94724da576adea383390b35d1f603675f35a37e4db4212eeca637e484db66ab36efbb0ca71457924145748ecda421997031fb270ce420d4bc859b43b4bbb0ca49fb8b8e4bbe4e23c2bf96464f929f358b3863653793e633d3e65eb272d54fbe4c12845ab1275324593fcc9c04d74f8a4c49fa5bc0b7f8790bf3c2ec63af55⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank1 : List ProvedWord := [
  checkedHints ⟨7813696174263, 14, 0x11ce5bbe02b36d2bb5ff7c87a03626afd7f46b8e90f7626bd2eec10ffd79d21eb8ee8fb01b0d7b2bd9cf77df2fdf336775acdb08b68f90f5e74d7afd5c776393ddedc76fe18739bcee0f66af0ddf763e7b2bdb8f708c31567ebbbf2d24763e80d9e259f1ee6b4e947f9980a61adc7bbe777d8c27074e75e759a96f7d5b4ae619f5f3cc27d4875556adf694fdd4f7a3bbad803d97c851b59b600f1fefa3690df77e465480be428dbd3df9eb8f72bd8f499166c970923ca73a72a4d9281666c7e94724da576adea383390b35d1f6036ebf09f0b2783a426da109776531e0e909b6cd566ddf7614619493f7171c977c9c47c1d857f2dc93924fa3c1d9b5d93347003d9b43b4bbb2327c94f9ac59c31b29bc9f319e9f32f59396aa7df2609422d5893a9922c9fe64e026ba7c52624fd2de05bfc3f0748785d89cebcebf531d⟩ (by decide +kernel),
  checkedHints ⟨7820739679975, 11, 0x8c53a1dd1d0479e768b52abebdd75aaf6adff2ffef5c767deee76cbdac4cf230b27c76eb6c6fdd36d326f1c8f8431a336348f83854b828cf4e2e4fa3c470a0c7c00f70f848274768751a8b5b9d⟩ (by decide +kernel),
  checkedHints ⟨7940998698055, 11, 0x8fc9aaefef51a9f7b71ddced97b04c9fae827f7ba3b5bd96f6fdbd1cc69ee76653db5e88fbfdf60aaf951626557cae76faf725981f46697fe6fd6d8dfba6da64de391f0863466c691f07655d3f6930ea3f0e148c72fe27993c13a3aabbd351a8b5⟩ (by decide +kernel),
  checkedHints ⟨7945802024491, 7, 0x1d86151c8546c06dd4688f0afe5a126cc474954c90fd8c60cb7ccb80c9d093691893c0b7f8790ec705⟩ (by decide +kernel),
  checkedHints ⟨7951070167991, 10, 0x73202f9556876dd753de8ec63f2be5570fdf36cc4bf2c269cb74856760361acc72689aee8d660192b744fc4b7b8a33a8fa3a27e5849378b9d26ecb8c1d2385063e007b87a2484c6ec486dd561d⟩ (by decide +kernel),
  checkedHints ⟨7951070170007, 11, 0x2012ddf21e9e7f3d71ed17b39ecaab43ba9ef476dd6219ec497d836f7b631f95f2ab87ef9b6625f96134e5ba42b3b01b0d6639344d7746b300c95ba27e25bdc519d47d1d13f2c249bc5ce93765c60e91c2831f003dc3d1242637624363add561d⟩ (by decide +kernel),
  checkedHints ⟨7951136897255, 9, 0x203dcd5ddf62e3b8bdb5ecb7b7ed907f9ec917fa7a43f3d71ece7b5637a3c0cfb72aad778beedb61b4f8944a3019ea39088d858c706f4f7170519e9c2a3e8f11d0936623a4aa6487ec63065be65c064e849b48c49e05bfc3c876322caef55⟩ (by decide +kernel),
  checkedHints ⟨7951136897479, 11, 0x405777115c76daef5b5ecb7b31dbf6f61d24e77d9556bbc5f76db91bca36c32146d5899c53e9e90a36fcf5c7b3128a8e42b3b11b0b18e0de9ee2e0a33d38547d1e23a126cc474954c90fd8c60cb7ccb80c9d093691893c0b7f8790ec4e756763af55⟩ (by decide +kernel),
  checkedHints ⟨7951137126583, 11, 0x1d29ac7d2dedfb6624c356751c84e759add5eaa23603602195de156a87e99cefc56ad55d1ddd6ca9faf839d7eb35667db1fed9b6083e9ef5546d224faabaa6425b9a36f4f7e7a73dd64c4536d3d77528ff33014c35b8f77f896f6fdb0447e8ff2d0936623a4aa6487ec63065be65c064e849b48c49e05bfc3c87aacaef0af3bb1⟩ (by decide +kernel),
  checkedHints ⟨8025788832859, 12, 0x24b86fdf1e372cc4b312e07be2a31e4f9b8a250743aecef876bd683987db9db20e64280e88d85ee46c3471a57b8fafda0f65bf7abef58d8b64f86538a711f12a8fdd166ca30c9ad3fd192e825dba10c0556fb97667092789428c067a8e4ba89b8e7511d8dc9ad3d1690d9b555bf559f1698b4a7d55bb33826e3ebf64bd958cd1f57da0f60f17162774e0ac7aced1e19c139d486cf23f8a216997ec9c725f2f9a5ff9bf57da0f62ca4f843749a47456caba7ed261d47e1c2918e5fc4f3278273adc4f91e43abd5⟩ (by decide +kernel),
  checkedHints ⟨8033796906157, 9, 0x809846771c9d99de8d9f58f86a3dd8aaf4d3dc9ecf888ec06d659c92531ed3fcb0053433b472104ed19d47d1c13f2c4a3123e0e1418f801ee1e0921b8ec6c74b9⟩ (by decide +kernel),
  checkedHints ⟨8033927698151, 9, 0x7ca46fc8cde54aadcf6abdbb765b6b6fedc7decf6083854683af6eb688a61a97af6eb6c76d36d326f1c8f8431a336348f83b2ae9fb498751f870a46397f13cc9e0991a93705⟩ (by decide +kernel),
  checkedHints ⟨8147039753959, 8, 0x1ec9a626557cafaf6eddb68f21b98d88f69c8ae07d19a5ff9be13adb4db4c9bc723e10c68cd8d23e0e152e0a33d38b93e8f11c2831f003dc3e1209d1d55d⟩ (by decide +kernel),
  checkedHints ⟨8147039785655, 10, 0x2051bb6d2f4fbddcefbb78db5676df023989f952abebdbb76849f9647e29e63052bd15f07a6da64de391f0863466c691f07d6d0d1829da3c86e63623da722bf470a970519e9c5c9f4788f4d44599b18463e27993c2831f003dc3e9ac241387d83e8b5⟩ (by decide +kernel),
  checkedHints ⟨8147238983367, 13, 0x199cd6dadbfb71f7b3d8afdef6c0b1a4f75b7d7415dc36dda3f03340d27b71f5d16d05fb49ed17df0dc0fec82c9fd1c9aa70be157e1899713e60693599f303413e57d7b76ed57b0d19824a3b8d56e92514d4a6c9318a6b7d99d23e0f45ad940c3219c32ee3eee5f2fb318b4f096dd088ecc8369e23f16a137104d35a9dfc4d90fcb23f95b8afec115c2c9f096ddd6d31f7a3dd36c024746798ab48d8c08b45b46393c1e238688123e0e11cf36497412df68c566a46e59c33e5698a07bf35a389cd68acf9be456ed1e19dc7dd63d630d1f69c014d0ced1e12dba093e715bfc94064783d53e921a4f2fcc5091e291197294e327d97145748f838470a9772ec28c28cf4ecacc14ed1e43f2322bf4788e4d67e1ccacc0ae32b78adc2831f003dc3db761209b8c0d3e42accea4d⟩ (by decide +kernel),
  checkedHints ⟨8147239012039, 13, 0x102f98555b6b6fedc7decf62bf7bdb181a4f75b7d74159035b7b3432b1a4f6e3ebadd45b417ed27b45f7c3630f3189c0d3e7cafaf6edde64c973d6d15fd98fbd1ec39fb53b25ed359cc57c9c92b4bc5f9ad1c672fcd6f24df331cb38adc2b786771f768cf172dfd2629791e568a46297145748f9937439acd070e5bc56e15bdc4f981a155b7b1a19b2b435c4130342ad4ec97b18f3b8609f2bebd856ddbb6d1b07056958cf8f4e08ae164f8496f75b4c7de8f692cd69111e28cf3649d63d630d1f69c014d0ced1e12094c9bc723e10c68cd8d23e0e152e0a33d38b93e8f11c2831f003dc3e1209b8c0d55d3e5baccea4d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank2 : List ProvedWord := [
  checkedHints ⟨8147239015623, 13, 0x8995781db745f0d7925e077f2bd6dcd179c9672bdf5db6d6dfdb8fb15fbdedf0981899f3036677cafaf6eddb84f5b457f663ef47ba6d914fc8d0b316d49e82fda2fbe1b125cb7dc7db96549914c2b739fa4bda6b398af939256978bf35a38ce5f9ade49be66396715b856f0cee3eed19e2e5bfa4c52f23cad148c52e28ae91f326e87359a0e1cb78adc2b7b89f333b0342ab6f6d1cfd7415875f4c7dc0cf47349edc7d745b417ed17df0de4f827c40db86093e7cafaf6eddaaf6064f490123e0f45ad94169e121b4fc5aaaccccf09b88269a92f7f1304570b27c275b4c7de8f74db4966b4888f14679b24eb1eb1868fb4e00a686768f0904a64de391f0863466c691f070a970519e9c5c9f4788e1418f801ee1f0904dc6069f2156675baa4d⟩ (by decide +kernel),
  checkedHints ⟨8147239016071, 14, 0x1108c57d0aa73edcecfbdf76dc778db6dcd6dadbfb71f7b3d8afdef6c40d27bada0ac81adbdd34da1ae3ebadd45b417ed27b45f7c360627034f9f2bebdbb7635b4f915fd98fbd1ee9b61cfda9d92f69ace62be4e495a5e2fcd68e3397e6b7926f998e59c56e15bc33b8fbb4678b96fe9314bc8f2b452314b8a2ba47cc9ba1cd6683872de2b70adee27cc0d0aadbdc0ccd0cd95a1ae209a6a156a764bda11e4fba3d810ee3adacc9c0d04f95f5eddbbf89822b8593e13ada63ef47ba6da4b35a44478a33cd92758f58c347da70053433b4784825326f1c8f8431a336348f83854b828cf4e2e4fa3c470a0c7c00f70f84826e30342a9f2dd6675268b5⟩ (by decide +kernel),
  checkedHints ⟨8153134807223, 10, 0x104d707ac7fb606d23d8fc73af0aedb2dedfb6b1300ce2e4c19c85d7d86acea390e75e1446c06d2799e2693d26a24f529349e9359aac7fb3230f4e08af11dd7d8223f47cebf2c0034bf89f64f75f6849b311d2553243f631832df32e0327424da4624f02dfe1f9d48785d8f55⟩ (by decide +kernel),
  checkedHints ⟨8169088375981, 9, 0x1d86233119ecf6e333bd1b3eb004dc767a23b11b01b04a775a43d2491946d1fe209d9eb4edb46751f470490f7e5d518946247c1eeb728c2831f003dc3f67a0921b8ec4b9⟩ (by decide +kernel),
  checkedHints ⟨8169219167975, 8, 0x2993186224e46827ca955b9eddbb3490438ed5ed056191d62958c64741d7b4323ca70318da9fa97af6c76eb6a64de391f0863466c691f07655d3f6930ea3f0e148c72fe27993c1323705⟩ (by decide +kernel),
  checkedHints ⟨9582948058039, 13, 0x11e66fa3ae5858768779bdc36dbaf476062e93253cff3c948bffa6fb162fcc4ff3f07fa0ac2df21af1c9a9db42086ff2735b1d8cec2879ab093336121b07fad1321a0c3fcfaed0bc726a76bd6a2f6ebda5ff61ef8659bc6cad0a6f7ebdd75f36c333b89d56e920ccfd29e345ad946e5c67793bbc980dd1f9a751f4e2cf92e331a0e743667dcbbc6c6d0ccef46c3966c3a3e8568cef27669231b30a7e966903285992be839e6bc662951694e49694c11ddbbe950c7c94494ca3e92232e04538cbf65c1457c1d2384778b0d8d190d29e2b40f99ed3881eee5be56ec233bb1dae26494549a5390c694f89669c29b3f059952c633630658531c8cd9f19ee9c2c654b824674ed59a4a7857067a8ec214914a23b9c65c92e17497c696e00af91d070d8d891997001c2b765fd4bf89fe1ec2f1c9b43fc90d61d26d⟩ (by decide +kernel),
  checkedHints ⟨11941525597415, 9, 0x4249b8db65e7bf6eefb655833e2a3d0a06a2b8ec5b6ba3a8830708fe9490e496431a3c1c26a8a3632a4651ca5cc8774f8cf9968f87a784e95f019f0af51d8598314c4afaced1c2831f003dc3c26a8b43bcc35⟩ (by decide +kernel),
  checkedHints ⟨11941525597421, 8, 0x2886a49e773932488f84d51462ae8ea20c1c23fa524392590c68f0709aa2df2094f348a8f897a3e5f151b69c26a8bf2c6c6548ca394b990ee9f19f32d1f0f4f09d2be033e15ea3b0b30629895f59da385063e007b8784d516f9a1⟩ (by decide +kernel),
  checkedHints ⟨11941544259011, 11, 0x41f93f6eb14cd4734ee366313df6d2eaa36b3b11da28c58ed9615bbdbcf77dbf6ec2660a7662e344dc63f3129badba3dc8ef2ff9a26e5fff9f7c92622ce62e36269554dee27d956630d4a7135c6b0d84ec496711d4b58a65ee24fa94f23b62682bfe5e2694ec14a90da9c9f189822bc47e8e849b311d2553243f631832df32e0327424da4624f02dfe1f135c6cc4a74bad4ecb5⟩ (by decide +kernel),
  checkedHints ⟨12158448920813, 13, 0x1079fa6bd91fb79ec7ccddbaa5b0ad053d2ce69e67682f96f87750534d390b5bfbedd863765b2f8774b4fe5fe8e42a96f31ad185a799a1dd18b8a7ff2ee49d24ff2f334858480b7d7f7bf3b73b8ded8a605ab09b67c7a6bd91fb79ec325262d4414d65f99b2490dd14e7264a4c23ccd84bb77d2e89909e2585643095f68f33b00c6a8ed1f45054766799d8459de4f19fa8ea3e8a42fc5124928adb4457f8b4433e8a79b0acbc9b65218d23ccd92598c859af2686768fa2a27e2011c62814dc5a4e472ff47d15130af626123b650926f173a4dd97183a4799a5c4d99f46c2831f003dc3e66a27e24280b63b7d5f91ed⟩ (by decide +kernel),
  checkedHints ⟨12203286968503, 13, 0x2ba7ef8e66900fc94b17ee3d7eb05abf171edb3a3ba9eeeb610a7f7fd78d81ddaddedb8fb8ed8f0601587e3cbf6658359b51f91fc762c2fce777e8e11882b134adb1f40067a8e03601adf59d18f7b981adc7bbcc7630961c1d6aa5bd8d0e13e3747d977783db376492edec65ed3e029e6fcb03284a6459f8d0cb348d94429b33d168068f51d69fc6b08616cbc536f7310a6d1d99d868b5332cf841c32a28d24eb453e259aa4e19da3b0f8d01612fc8494c4b349a53333c275260a4d9f06784f8d61d1f6037946191aab7f8dafa3a3c2b12d54ff13fe3e34bbbc1ec214f92ff1009341e13b9402339d39f4685766784b0b68c88ec30ae5b49f40dc8f23810c131f13fc3d87e3e35f9d8cc5faa4d79d⟩ (by decide +kernel),
  checkedHints ⟨12340727920823, 11, 0x2ba32cbbd0025b85533afbfb672196e6c1baf7bbaebcfe2b57476f3da8a4be789b0e75ceebf33b1f5d7da619cbdcfff490e639d762c2d54b7b86314a60ceedd0b4e2e4c19da6f2f5d7dd64d28c033e259a42a3b4d61cea236036231d0f2f5d7da4a7249c53e8e79a1991f924347a1f8e7569d9b187a738a645788eebef3b6949a920d8d11fa3b0f2f41457c1dd7de43183b0e75083bafb0024f03c00fceac343f198ec5fadd5⟩ (by decide +kernel),
  checkedHints ⟨12342797908151, 15, 0x2fd312e077e57a8bfbdedb8fb49d81a6c26a75a66c9f335d0dd2abb1aeb89f787ef2b3bbec1ad5d3fef4766bdd4f6589d8fa62d6bf9dd0d46007bb4d8480bad5aab086f65bdbf6f9733898019fc6e259a4e5d61d6a2360369463089fd05f77bf61c97f8820f09dca21345a0ccf0969ac3ad7c764a3524d6388fb4644769ac37bf70ac54629424b859822cc0af91d0705f77465252c50528494b46c8e83a53eb506b3b4705f603270d9e9f0a53127d93da9e04304c7c4ff0fd6ad3587e3cbbb19e5e779ac75⟩ (by decide +kernel),
  checkedHints ⟨12342799999415, 12, 0x20c2b5627ba7fde8ecd7b79ec0679fcefb1f067feb080ad5437b2dec1a1a69e87e3ad5676037cc600a31f41c20e0bd84cc518b3c1c17ddefd97260e8f83847cc99a48416691f0708f09d6ac27c9b0defdc2b188c0ae0beee8c5a394b802be47d6a02c9ed4f05f6463aa3358da9781fad587e343b19e6b9a9d⟩ (by decide +kernel),
  checkedHints ⟨12449560133937, 9, 0x7fb3114dc5a9934a30d97dcbfc6e3a367d76931f2711c449b47f8b0dcb4a4d4906c688fd1d865b49f40dc8f23810c131f13fc3d87e331fedeed⟩ (by decide +kernel),
  checkedHints ⟨12453838390331, 11, 0x5da75509f611f1d8d95aebc1b095b63e9f525f6107cec5aabefeeb7b0dec264d28c365f72ff187fd01746cfac292223b6fbda3223b4eb0c2b188c0aedbee5b49f40dc8f23b4e80b27b53db7d810c131f13fc3da7587e3b1fed76a1bd⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank3 : List ProvedWord := [
  checkedHints ⟨12453855102823, 9, 0x583114dc5a9934a30d97dcbfc6e3a367d76931f2711c449b47f8b0dcb4a4d4906c688fd1d865b49f40dc8f23810c131f13fc3d87e331fedeed⟩ (by decide +kernel),
  checkedHints ⟨12453855102830, 10, 0x2ed8ddf1f16ab6bd98efbbbdc9c14c6470a3531c15ff2ffdb73b8dec8a6e2d4c9a5186cbee5fe3a367d6949a920d8d11fa3b0cb693e81b91e470218263e27f87b0fc7fb54fd76afbd⟩ (by decide +kernel),
  checkedHints ⟨12453855106862, 10, 0x3a26c19833e5aa98efbbb748a7d1a99f52d0abf2fc15fe3fdb73b65ec8a6e2d4c9a5186cbee5fe3a367d6949a920d8d11fa3b0cb693e81b91e470218263e27f87b0fc7fb54fd76afbd⟩ (by decide +kernel),
  checkedHints ⟨12453855106870, 11, 0x1306264d4fd616aa63b0defbbb0493f8cc7fb4e7773b65ec453716a64d28c365f72ff1b8e8d9f5da4c7c9c471126d1fe2c372d2935241b1a23f476196d27d03723c8e04304c7c4ff0f61f8cc7fb54fd76b07d⟩ (by decide +kernel),
  checkedHints ⟨12453855106874, 10, 0x997d17c249987e3fda73b65ec8a6e2d4c9a5186cbee5fe3a367d6949a920d8d11fa3b0cb693e81b91e470218263e27f87b0fc7fb54fd76b07d⟩ (by decide +kernel),
  checkedHints ⟨12542301705959, 6, 0x410798b993349082cd23e0e11d86e8c5a394b802be47231d519ac6d4bc0f61a1⟩ (by decide +kernel),
  checkedHints ⟨12544415635175, 8, 0x1f9e6f9996ae6f66bd820f3173266921059a47c1c23b0dd18b472970057c8e463aa3358da9781ec3424da07d⟩ (by decide +kernel),
  checkedHints ⟨12581804947213, 11, 0x10ac6d9797b1ade2f87cdd124ba355059828f975123573baf9f99f3f6bba029a8b095e5aad6f65bd80add1f5cb9c2512ddbc5ed7ae6291f4c4e8b5b28187092154544f2f64bd8c599e6c925a34be751b47867081a19da388a8909ded18d59847f4a42ce9f1857a8e8951b088e3142a5c1467a71727d1e23a24249bc5ce93765c60e91c2831f003dc3d130911485fed1ab3ca8d⟩ (by decide +kernel),
  checkedHints ⟨12588609733559, 6, 0x36931f2711c449b47f8b0dcb4a4d4906c688fd1d865b49f40dc8f23810c131f13fc3d87e331⟩ (by decide +kernel),
  checkedHints ⟨12589663101877, 12, 0x25c98229ef9015894fef81dce0a611ef9017cb4f1c2bf74777fb746a7f7dba131bf2ff101685274e77ddb53f9875f40cccbf64f09a028b6ccfbb1f77ddb36d4a692f9fa8b4a724864acbf85748e136f7ed8198184709b7ca9fdf4a1b1c32c95e26864025768f51f98f4b3614f23b5667ccea3cd384dbdfb0a3054768e1167793c67ea3a8e136f953fb42da318b7bf70acc1083848f31569294da26b2431e0e91e491e4e52fd1b3e1d2d26291038cb94a6053ecbae8d45748f8384dbe45a3da7bdfbf970ac0c4fc96a96b1d25d49ac50f4e194f23765c188e19c4afaced1ce8cd46f9a052ac4cc9d793ca3162612781ee1e136f9a10152745af35⟩ (by decide +kernel),
  checkedHints ⟨12590711018043, 7, 0x292cecad75d430c3333ec497bd1b4a33088dcb693e81b91e47183801e8961d89f21bd⟩ (by decide +kernel),
  checkedHints ⟨12590849502487, 13, 0x10a867cf768f566aa37b2c06c133bbe0f56aacd4c761bdbb6da67f2b2f8495d27d8c3f89746d3f749e8b6dc4db6fbb66dc430d1fe20bec276d3b0015f0700a791c62830d32e564de9c125722bc47614a4d4906c688fd1d847a8b170b30459815f23e9fb2da4fa06e4791c7a9453119ce9c01a5f64fd3f4086098f89fe1e3d587e37136a7cf76cb5⟩ (by decide +kernel),
  checkedHints ⟨12692913232035, 10, 0x40e8f6331eeead51e533ec28cfa277f3d89b0fc5e2c2ad5b64a7ef47603278966930bf2f2c06c492083c24328c3368e23e8a6932a8d69f4584b0bf2c36dee7f47a2c247c9e8b090ed2eef07b031549f972da4f8486d2de52e062b815f23c26d27b46447d17e58233842bb33810c131f13fc3f4584b0bf331d8dd5⟩ (by decide +kernel),
  checkedHints ⟨12700367562930, 9, 0x1261ce4d18e62029cec5b64d1ad3bcb0053433b4701586e726251d47a1796c863478385063e007b87d080b31de63adf5⟩ (by decide +kernel),
  checkedHints ⟨12752975669427, 13, 0x53227bee3d7ebdeb0fdb353de8ede7b6f6dc7da4ecaa6f9955fc9f70fdc4fbe630c2edd7962121946cab89c268b4da388e551ad3c27c6b080afcd72c3692cd9d9b0955d8e1fb89f6423f1ac3a3ec06de5e518646aadfe36be8e8f0ac4b553fc4ff8f8d2eef07b0853e4bfc4024d0784ee5008ce74e7d1a15d99e12c2da3223b0c2b96d27d03723c8e04304c7c4ff0f61f8f8d7e7635ccc63add5⟩ (by decide +kernel),
  checkedHints ⟨12752980912311, 9, 0x3b134c39c9a31cc40539d8b6c9a35a779600a686768e02b0dce4c4a3a8f42f2d90c68f070a0c7c00f70fa101663bcc75a9d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank4 : List ProvedWord := [
  checkedHints ⟨12753042774199, 12, 0xd51af81c055bf1dd70b0771fbd49e8f6b7ff1d1ad57eb66cde196ab0b6cd4f7a3b0a3ea18cc2fc7c6b0e8fb796037cc62121946cab89c268b4da388e551ad3c27c6b0bf2c37946191aab7f8dafa3a3c2b12d54ff13fe3e34bbbc1ec214f92ff1009341e13b9402339d39f4685766784b0b68c88ec30ae5b49f40dc8f23810c131f13fc3d87e3e35f998ec6eac75⟩ (by decide +kernel),
  checkedHints ⟨12753042782390, 15, 0x12d1878b0b6cb8f64ffbd1dd4f6f3d8bdcf3ab8f597b39def5a9fd835eec41af5e375bbdb71f693b0546b4e6140feaefdbafb0a3ea18cc2fc7c6b0e75d1f6f2c06eb30cff3189268a6d1d9b40feaefdbafbe631090ca3655c4e1345a6d1c472a8d69e13e3585f9ceac36155bdafb83d8233d64d99df9f1d8145382df64fc1ec0034bf89f64f7e40feaefdbafbca30c8d55bfc6d7d1d1e15896aa7f89ff1f1a5dde0f610a7c97f88049a0f09dca0119ce9cfa342bb33c2585b46447618572da4fa06e4791c086098f89fe1ec3f1f1afce7598ec63a8f6dd5⟩ (by decide +kernel),
  checkedHints ⟨12753044865463, 10, 0x85737577aacede580db09a075c7da4eca1bade8ee1b640cda388e551ad3c258586f218a53c1c60f0961041c00f61f8d0cc6b9a9ddebb1⟩ (by decide +kernel),
  checkedHints ⟨12760558966967, 11, 0x23a35aa9ee6c1ad5616d929fba9ef47630e8fb7960365d1876f8d2eed9bb1090ca516e8d9b4711caa35a784f8d617e586cb5f746c549f47f960a2ba4784f8d2d7dd1b1a30d4bfe3e343b4bbb008ce74ed46ccf09d1b6d1911d8615cb693e81b91e470218263e27f87b0fc7c6bf331d8dd5⟩ (by decide +kernel),
  checkedHints ⟨12765865814199, 11, 0xcc32eb5c7def6c87b38feeefdcc4d1274282bcb03ba27f14fcc78fe73930ee845389fb31f2d3f2ce4c3bac36055bf1fd328ff2e82cc6840516d818d51f77ec9a35a741586e58c0c6a8f42837393128ea3d0eefb3179690e58c2478a7cc9814d1936b3c3389fa00a686768e82b0daa4d90c68f074144599b18463e27993c2831f003dc3d05a19880bbca4da9d⟩ (by decide +kernel),
  checkedHints ⟨12766063922035, 11, 0x245375cd7bf0ffd128e69a87894a1f8b8e90ee8fb59d80dcc31857ad75ed97dcaf636b727b45a073ca464f6074d7b75bb59bb2731c9ed1747f31af58b0cb4fefc0ecc727b75aada32cc32a4a7494da3ca7da3924593e4fd3f0ceb4ec347fb61b40c31490c529915fa3b0e0f6949a920d8d11fa3b0e9fd651e9210e628c1c60f83ac30934c9b91e47083e0e801e007e0eb0d0fc66243ae3bb1⟩ (by decide +kernel),
  checkedHints ⟨12769031914423, 9, 0x433e68bd1726b56e36cdd6f4766d9f16604980e28d69d84f9e1586ee59ebf58b0f89f3bda6da8bedb26aacc68d99d8667753b4a4d4906c688fd1d865b49f40dc8f23810c131f13fc3d87e27cf0b31a9d⟩ (by decide +kernel),
  checkedHints ⟨12769033749431, 10, 0x517996ae2fdd4f775bd1d81def4f604980e28d69d8505e1586ee580b3257d0798a4930c8e83d0a0a0c1d23f4f60518515d23e0e828025fd3d83c38363d4bf32f41685878598c35⟩ (by decide +kernel),
  checkedHints ⟨12769035190967, 7, 0x116cd4f7a3b049378b9d26ecb8c1d2385063e007b87a27f9bab31⟩ (by decide +kernel),
  checkedHints ⟨12769035191015, 9, 0x1253f4f913dbfdf6fbe9ec793086293145748f83849378b9d26ecb8c1d2397687082c6c4e1a4c12624f03c2831f003dc3cbb51282ff331⟩ (by decide +kernel),
  checkedHints ⟨12769058928986, 12, 0x10ee586e7a73b65eca76a7f77187dd93a8612523b612734f71a1b9eacef65bd18b8d0f4f6e7db8f634721924e3b4328a4d926d0e37b87f41538593ba70d1e19fb7d6161b05992be83cc5028c28ae91f0761edfb1492a346f79b4926191d078ed3693a3e5f88f1bd05d3953801f1bd078706c7a97e65fcdbb0d0dc4f7b2d7b91ed⟩ (by decide +kernel),
  checkedHints ⟨13431239017397, 12, 0x9143ec99b0d6f73d663bf6b011b0d55a1d9377a3b64cccc6323ccdc9a3154903e67b4f33412e5b63b6d1b650b2611f45a2c58c122cff16ccec0ac2bea97c298519e9d2532a3e8f11f4504e4d61349041ec6cc50d941a3c1f4519ac20ac1d1ca5cbc9a0fb94125191d0799b6346c7a28ceec760b547d99e6760a4c694ec9ed4fd1726b0d090b73d56b9⟩ (by decide +kernel),
  checkedHints ⟨13449423594421, 13, 0x293827d85304cc4c19339a098ad4540f7f4920799cfdd1f42b59ffcdc7cf5a99f39ba28258727753f633bc5ec323e5fe2fac5da7137cb99ccdb96a760747c8e73797462a92332da304f16e8dd4ecda4091c23fa576f652cda1c454a620a7d1f0708eb34e88b34ab41d1e23828c74788eb354b4129e15494eb27d1e23918f5b92fd538859bd39593e8f11d669cd04f2eb097b98464ad818f89a0e74fcbba48727b9797b8a312218c6057c8e83d4d98a614ea3cd717c0c1d23847f4bac62f736c4fb2e4e4d4ae91f0759bcbac3493298d0739a1dcc005741ce6ee5a9d9f331254a420e949b238777f282966ac232e4958a6151ca5c015f23a0e737974619f46cce73746ea778532acc1857a8f0570d632ade0aeb340ba7c6710b3c2bd47231d519ac6d4bc0f59a737975841242bd5baf35⟩ (by decide +kernel),
  checkedHints ⟨13650570708711, 8, 0x1344e8606b6f793b02c9f5375b76b7a3d861b65183e8a0ac7a3667d1b0a0c7c00f70fa9b4303579⟩ (by decide +kernel),
  checkedHints ⟨13658775099047, 7, 0x131675db63b7adb919327427ad09f790c60ec2107003d8685bb7a68d5⟩ (by decide +kernel),
  checkedHints ⟨13837188661687, 12, 0x1c5fc55f041fba7f4d7779b5fde8fbddf6464f47dd89e51d0bc628c2bf2fd08d58aa73bb9d94eea1878c56e14cad997f4a751f47d008e15ada3ca74bee5bd0bc584676ca324a3132a4e8712cd3059828fa1ed3d0b919793a8f4242c22920238547d1e8587218c1d8420e007b0d090bc46a936ef2fc90d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank5 : List ProvedWord := [
  checkedHints ⟨14079514313315, 10, 0x52dd2efbc767efeb7f5dc8d8231af34ba3c936e8dd4ef373464c79b6d06d810c2b430bc6849b6c767836126d796c8630761083801ec343434795e6977f985d⟩ (by decide +kernel),
  checkedHints ⟨14168654890811, 9, 0xba7ce8627de1fbe6d9cc63bd0ad6dec44d98a731f470e6348f83c4d1de9dfe8a4e16649799fe8edba3168a6123856b218d1e0edbb135054d67959cd668ade269dfeb6f7593ac9a923a38ef470672388fd1d05158d070164f6a78ef42831f003dc3d0589bb368705⟩ (by decide +kernel),
  checkedHints ⟨14176292587323, 10, 0x1002b71e43a92fdeceec7635b02247de94033d096fa1d44764b6fd76b3ee46d90c68f07d5f60049e07a0f61418f801ee1f9d6843a8f2bc9f5⟩ (by decide +kernel),
  checkedHints ⟨14184211433275, 8, 0x10cad4af82b71e43ad8ef6760891f7a500cf4223b6431a3c1c2831f003dc3e84790eabc9f5⟩ (by decide +kernel),
  checkedHints ⟨14184681522035, 11, 0x27d5a1de6f64dd9af70db9acc195a95f1e42b418d9362fcb1e56ef1a1de67989dce6c760de5dac4ee7223b7961b9896d59f7f5bceb3636431a3c1c2831f003dc3e8627617679de4795e5b9⟩ (by decide +kernel),
  checkedHints ⟨14208530929211, 9, 0x44908f856f91d0dafeec76f5b0365d8698ffb5f911d88d99683f9514f898d0aec2cbf753b643183b0841c00f61a101bfda3c8d5⟩ (by decide +kernel),
  checkedHints ⟨14208530929267, 9, 0x44908f856f91d0dafeec76f5b0365d8698ffb5f911d88d99683f9514f898d0aec2cbf753b549e43183b0841c00f61a101bfda3c8d5⟩ (by decide +kernel),
  checkedHints ⟨14212345528883, 12, 0x8f2c6bed3bec83519dd8efbad7ac79182adc7bbcc5f7f6092e69dd630eeb0d9a59925c796e37f4926c570ff9653fe5bb4ecc7d906a73bc6d96863e43ac367918f746b31635634adc120d662fbfb76d8123c92d6aa7c3478672d1a19da741243ac368c9ab6ecfb06d8347838347838dfd128c48f83b4e80a6323a0e02c9ed4f1bfa1418f801ee1ed3a0921d98fb3bcb75⟩ (by decide +kernel),
  checkedHints ⟨14212362576797, 7, 0x45b3557476dd6f2cc73586fafcb3294d0576139dcb693e81b91e470218263e27f87b094d2179d⟩ (by decide +kernel),
  checkedHints ⟨14402310224055, 13, 0x14689ed5c1e610f0195dc7a4cd7c0eff807f4fbf3189fbc3f713ed19bcbfcbf665af26fce774243b1f6e27f99cc585c75f96ab5cef52dedfb6e4603497f6b5fac0099af70fb3181ddedb8fb49d862980b2bb93e84959d9caef950432bac33189fbc3f713ec514cfc80af5a8db8db4fbf715f01e2bf3146d1f8d1b662f5bf3d71ecd0e13a3ef07b66ecbbb5c9914e4976f65a3613cd85611661966900d1ea3ad3b0a6659f083865451a49d68a7c4b3549c33b476101485f91d1e15896aa7f89e43a3ecbbbc1ece309f1853c8f8966952d96f9e93ca7074e2a383390b08447618572da4fa06e4791c086098f89fe1ec24202bf33195dae63af55⟩ (by decide +kernel),
  checkedHints ⟨14404449319095, 14, 0x444f61207ee57b71ecb2c23f5c95ce7773b33b73aee9a4e8b30e263ddc056184d72d575acafacbfb2dec37b7ed83081f48417da62c5ced05dfc862d4fe7f013a42c32bb93e8618577bf6002aefe984274840fbe5627ef0fdc4fb23ff308681bf2428da749f8cc851b7e7a07ee57ee57b364de34860ff65afafa321f1a0282fb85e4f843e3406e1496f909b5f404327c18b7816f21f1b07f59b4bbb43fbc1edb9300518aa4c437cf49f029368cb7e23833bb74b4610f92e1ac62cef4eec9b68c457e8f11c0561bdfb8563c6b082fbd6d84f632493f19708cbf8d6ad24a4c9fa50429a53b33ee51d19d093fe942c5e23067c8fe3669f233a3018af2fef77aadd0aeccea498259aa5ce9de932a1f339d3c319e94bc9e15ea3833f8d6153fb559ab26c227f417d84f6215d2ff25c0057667dca5253435a408ce74f45ad9deefd5660f99ef77aadd0aeccec3ad4c53b2cc0ae0bef5b77465252c50528494b46c8e83a5384e8ec981e0bef5b60ca59970258da9fc4ff0f09d61f1a0290bf2e3b5cf55⟩ (by decide +kernel),
  checkedHints ⟨14411965511863, 13, 0x5a26052789f8d21ae657d15ccafb9dd18781f7d49f9fa7e7b4fcafbf3f6bbb0ac0f98c3e57c6647702bfe36c7d094c0f77017c6b09ced7242d5597f61bdbf6c5e67e3d2bec28da3f1b0a368327e37e7a0290d732bf6e3d81fb676649763660e92f306745a357f3f08fcd1727db8a714392642bbfab1529cef49f791d27e7df014874561f2a9a3f9facbec3ce18f3b58745210d59e76a9283e33187990e8b9dac393e8a53d158712685361e9f615818ccedc5fb799ae7e7df611f3ee61ced0174521f2b65627eee8d9b36acc515fe8d9b40521f1a087c680d9e3768c1a9790f8d66d83fa1da5dda1fdb72600a31549886853429f16914f4576e8cc83a3c47e2d368f92e551bd3808afd1e23e8a02b0c2b19249f8cb8465fc6b56925264fd28214d29d99f728e8ce849ff4a162f11833e47f1b348094d0aeccfa36a498259aa5ce9de932a1f339d3c319e94bc9e15ea3833f8d616f7302339d3d16d5670c62ab742bb33e8ddd19494b1414a1252d1b23a0e94e0ca59970258da9fc4ff0f61f1a0290bf35c9cef55⟩ (by decide +kernel),
  checkedHints ⟨14411999163451, 11, 0x25dfce2b4c15876778bd8cec6b6486c243690cb2ac393ed56658a41b0818f17ea8dc319966c30ad8361f697c8521016caf95aeb72752fd1690db64db2642a3ea8dba4c3146d3f16c2b1b938676ca131b47a2d1c9700578a34b1a15f72e429080ba361ab492b93797f12cd20c6ca3129ad3bb748a6c464242b0a8d928d49368f92e551bd3808afd1e23b0c2b0861070ca086768ec32da4fa06e4791c086098f89fe1ec2429080bfdb82bd5⟩ (by decide +kernel),
  checkedHints ⟨14548667683687, 12, 0x1599a1187cd55cdec9bba1d9e7cb7ce26da3d2ce29db2814cb311fe2d0ccf0904ff5d1ba9d8a48e8614fedd52d00c13098ded97bda31ab308fe949319f011e29d6682b0a8f0959d854b828cf4e2e4fa3c470a0c7c00f70f8488b43fd4f96e567679⟩ (by decide +kernel),
  checkedHints ⟨14548668732007, 10, 0x4ce6d7b2deeb7b7edd76ee7ccc1d55cdee8764dda68db283339082746ea764a35242c984750b0c2b034783b082b0a8ec2107003d8445a1213e5b9ce679⟩ (by decide +kernel),
  checkedHints ⟨14716263221050, 9, 0x355367e079e5f3967f3a15bd0c28ccade4fd51ed2829f2919e5cb7f29cc476939adf2b7f9da16dee28e58c68d23d17f9e53e546c6701a97f13e4fd0ed51ed2c6232ef1702970515f0748ecaba7ed261d47e1c2918e5fc4f327d0fce88edd5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank6 : List ProvedWord := [
  checkedHints ⟨14742029272807, 9, 0x8ac9c0d3e45b517da4f7c3602987ac0da9d8563082df64f158c20b7d93c2775b747b0c1c7a82b003c27b0a0c7c00f70f1eb43034f999d⟩ (by decide +kernel),
  checkedHints ⟨14744180508475, 10, 0x11e996263d6aae6f647ec9bb35ee8a6e59832b78adc2b7abfec97edb7bd9db51824791c274164f09dcbfa83deafbced8d27fbed16e0c191c95e23801ffbed1fa13da58c465de2e052e0a2be0e91d9574fda4c3a8fc385231cbf89e64fa11eb4288edd5⟩ (by decide +kernel),
  checkedHints ⟨14744181016379, 11, 0x262395fba3dd14dcb30656f15b856f13b57fd92fdecedb7b791d64f18c274b7ad46091e4709d89dc2cc5bd0593c2762772fe81fa83de76d4a697c498cf808f14f13a3d68b064f693889e472572deb83064725788f13ae632de801f13bfbe84f75463831e0c49fa9796f627b655d3f6930ea3f0e148c72fe27993f4747a8268511d⟩ (by decide +kernel),
  checkedHints ⟨14747872846171, 9, 0x5d9312c734e1ba0911d5aed67623b042b3bb3b6dedbb673186e9f697261ba4582335f72ad4fb44318b1464345b8a6d56d7b1490a8fa3b0841c00f61210dd04ace88ecb5⟩ (by decide +kernel),
  checkedHints ⟨14750551971559, 9, 0x8f2b13efd7b76ed98c307d6d0560049e07ed6c2831f003dc3f47684f9c1679⟩ (by decide +kernel),
  checkedHints ⟨14750552098407, 8, 0x2b136630c1f5b4158012781fb5b0a0c7c00f70fd1da13e679⟩ (by decide +kernel),
  checkedHints ⟨14750618556135, 9, 0x122e06f881b55737b26ec0b27d4dd6ddade8f6061a476cac8634783e8a3d1b33e8d85063e007b87d4da181b43705⟩ (by decide +kernel),
  checkedHints ⟨14750618682983, 8, 0x2555cdec9bba1d8164fa9badbb5bd1ec0c348ed9590c68f07d147a3667d1b0a0c7c00f70fa9b43035b9⟩ (by decide +kernel),
  checkedHints ⟨14750622961211, 10, 0x20a33a3989cd703df5236d1f31b96f15bd0a8eb6f7c3b091e8b01a97f13c3b707b51ed2c6232ef1702970515f0748ecaba7ed261d47e1c2918e5fc4f327d0fce88edd529d⟩ (by decide +kernel),
  checkedHints ⟨14750744319719, 9, 0x1819c0cc463333c0d6edc1746ea76bdfaefc0f05f7ad09f6dddc0ccd8ccb30b27af6eb6e8f6c863478385063e007b87d0c0dc16574b9⟩ (by decide +kernel),
  checkedHints ⟨14891869378739, 9, 0x9e1ae4f3b727d89fbc3f634376ebcb5a4caa35a76121015f989eb0db3b36125279daf1f2b13f713ec18df4642028f932178876977783d9349d1b080d8447618572da4fa06e4791c086098f89fe1ec242f17e70fb31⟩ (by decide +kernel),
  checkedHints ⟨14896169527479, 9, 0x8398c52e27e860e27ef969693327ca318ce3a37e5cab7e3fa092654e0c57f23fcb956e82d0aa4d90c68f074144599b18463e27993c2831f003dc3d05a1de526dd5⟩ (by decide +kernel),
  checkedHints ⟨14900411270071, 10, 0x322722703a8bedbde8df9146921fa181d56db7ffb21ef8645f0fb43ed01d1bff7f5dc8d9bda8bed27b149e630547d1c1282b0964e28d05056083a0a003d0561a121e15676eaef5⟩ (by decide +kernel),
  checkedHints ⟨14951998920883, 11, 0x136b5fad03bbdb71f693b03caf33b6290c3fe7cff3189fbc3f713ec686edd796b499546b4ec24202bf2c364d2746c3a3ec06c74785625aa9fe2790977783d8447618572da4fa06e4791c086098f89fe1ec242fcbc6635cc75⟩ (by decide +kernel),
  checkedHints ⟨14952001022135, 9, 0x18a99e10f93492c74242c2036c8630761083801ec34242f1ae6eac75⟩ (by decide +kernel),
  checkedHints ⟨14952004167863, 9, 0x1021ba8ee27f97a13ef673b0299c53c1e37b45ac4d9f12cd74e321816f8deeb6b218d1e0e1418f801ee1f420bbbca4d79d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank7 : List ProvedWord := [
  checkedHints ⟨14952066037942, 12, 0xb07371e9ced97bdeb53fb36b5fad03bbdb71f693b03caf33b6290c3fe7cff3189fbc3f713ec686edd796b499546b4ec24202bf2c364d2746c3a3ec06c74785625aa9fe2790977783d8447618572da4fa06e4791c086098f89fe1ec242fcbc6635cc751ed⟩ (by decide +kernel),
  checkedHints ⟨14952068121015, 9, 0x24bff381d71f693b1ab3b2ce8485676036c8630761083801ec34242f1ae77add5⟩ (by decide +kernel),
  checkedHints ⟨14963787217234, 10, 0x250b8f773ecc53bc9e259a3086614d51d3a824f921bea7bd59d85235a35692bec2b0c3571da1f1d9f5990c8a724642c20aca8c42c36292151f4761083801ec2429d6861ab8eff6cb5⟩ (by decide +kernel),
  checkedHints ⟨14968057004983, 8, 0x46f6ccfb45f6293cc60a8fa382505612c9c51a0a0ac107414007a0ac34243c2dd5⟩ (by decide +kernel),
  checkedHints ⟨14968110295223, 7, 0x1021ba8ee27f97a139db218d1e0e1418f801ee1f43bca4d79d⟩ (by decide +kernel),
  checkedHints ⟨14968121888199, 11, 0xed66c1b1997d0599df8effac62990f4ea8dacec06c7e66219d69d850561b21bac9ba4d84aff7d3d98a6a48bcdc5637a7118fa3c476141518e5b49f40dc8f23a0a0218263e27f87a0ac2433196a5cc75⟩ (by decide +kernel),
  checkedHints ⟨14993288611643, 9, 0x6ab66f988f68d15982b789b13b9cb6f7b3b44cd39b2df2ded080b1ddf5096f57b747b606a4925e67fa38c56431a3c1e268e0ce4711fa385063e007b87c4da189d59d11d95d⟩ (by decide +kernel),
  checkedHints ⟨14996770018094, 11, 0x9099957ebbe1f79d6b46da3aeea26a75b6a63bead8d181c4f4ebfce55e1f7f5ddb6c193a2d21b048ed94e2cd29c20e199f72f429d746d4a71219f0433b4789b42436c0d4924bccff4718ac8634783c4d1c19c8e23f470a0c7c00f70f89b429d7f9ce7d945d⟩ (by decide +kernel),
  checkedHints ⟨14996770018102, 12, 0xcaf9800f34eb0d7e7e86f7d5b032745a436091db29c59a53841c333ee5e853ac35f6517706e8df1fe64ed09f72bf6ebd832aa7531b43787dfd7783bceb2e269d437b31df56d4a71219f0433b4789b42436c0d4924bccff4718ac8634783c4d1c19c8e23f470a0c7c00f70f89b429d7d986b6d5177f9⟩ (by decide +kernel),
  checkedHints ⟨14996770018106, 12, 0x1019553a8cd31bfca1f787ddb6febbc1dc4cc00e26a7511d0decc77d5b0159b339cfdd1b1a1b8fa24982b74eb137f9d9d8cec193a2d21b048ed94e2cd29c20e199f72f429d746d4a71219f0433b4789b42436c0d4924bccff4718ac8634783c4d1c19c8e23f470a0c7c00f70f89b429d7f911df6517739⟩ (by decide +kernel),
  checkedHints ⟨15015984764551, 8, 0x32330049ec3dbf703bc8630761083801ec343235269d5⟩ (by decide +kernel),
  checkedHints ⟨15017115650411, 9, 0x583030ed314fb09734bab3b42b6f7c3b066304b0d2ec2efafd9f5ace6d4947f219f13c1d8420e007b08268585da5d2e7b9⟩ (by decide +kernel),
  checkedHints ⟨15085147044023, 8, 0x8169df969db0d824362b815c4b553fc4f61c1ee5b49f40dc8f23810c131f13fc3d85f998a4d⟩ (by decide +kernel),
  checkedHints ⟨15088317530855, 11, 0x27c4faab36977675555f6a767d7fd63632c999b7b946a63ed86c86d259fefe51a5272bf75b6527293b3fd81bd54676ddbf23e49f2fd3636ab6bda36c60611e62a37a0af98de27593c67731d64f19cbb41f4682df64f0ac607976c6f75b40653e247c1c4a3123e0e5da1c20b1b138693049893c0f0a0c7c00f70f2ed04c0deabdccc4b9⟩ (by decide +kernel),
  checkedHints ⟨15128579819323, 9, 0xbe4ca8c77a77fdb966e98adf4566cade26d0a0b6bfb6dec6c71368b164e268659f470b27c4d93f43b7b7fb51ec44d98a731f470e6348f83c4d1deb0352492f33fd1c62b218d1e0f13505ac9d64d491d1c77a383391c47e8e828ac68380b27b53c77a1418f801ee1e82c4da1f9d11d⟩ (by decide +kernel),
  checkedHints ⟨15130339777931, 10, 0x9853f6ebcb00a752d2f737e5e1202ace9f7bdebeed896d78fd772361dbe8acf9d1e250d49833d4784aefec06c115c049f09a6ded6f47b6c4c549a65ee2e0a3154ef4e022bf4788e849b311d2553243f631832df32e0327424da4624f02dfe1f0991af159d1ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank8 : List ProvedWord := [
  checkedHints ⟨15130754619111, 10, 0x24dd35f1934d776b7a3dd36e0764c632fd557aa6bde6f743bcaccb2cc23be66115be56e15bb6f793b2327c94f9ac59c31b29bc9f319e9f32f59396aa7df2609422d5893a9922c9fe64e026ba7c52624fd2de05bfc3dea936c8da5d⟩ (by decide +kernel),
  checkedHints ⟨15138110315757, 8, 0x222a8afa858506bf333bca30a4808e151f47a161c8630761083801ec34243f3abd4b9⟩ (by decide +kernel),
  checkedHints ⟨15146383969742, 6, 0xbb272da4fa06e4791c086098f89fe1ec283779⟩ (by decide +kernel),
  checkedHints ⟨15146396441773, 9, 0xc95f9f1814f842d5597f6edb61d8c769fa630ed7eb243ac9f47d3fb13b14398a30fe8d858fdb2392cd841a97b0b1fa1db2da4fa06e4791c086098f89fe1ec2fc90f0ef4d⟩ (by decide +kernel),
  checkedHints ⟨15146754196339, 9, 0x411394fbc6873989db1d88f60a4e2773979603623b2de741c3672dbf5bceb3636431a3c1c2831f003dc3e86276177791e579⟩ (by decide +kernel),
  checkedHints ⟨15146820978491, 8, 0x21d383f763d9632cfe7363bd9d88f60891f7a500cf4223b6431a3c1c2831f003dc3e84790eabc9f5⟩ (by decide +kernel),
  checkedHints ⟨15148544298439, 10, 0x28df9cd2c7fda8f8dfbeabda5fb39f6358d7b7d2c769a70fef8858dec8ec8bd1f3e8fa3bb7b114fd2929da7fa3826638958a6286096121b98fe6f8c3e949a40c6a8ec2099890eafafbd8df9957b4bf673efa764919966bdb87f63b4b463cd0cae635a7a8e49435c5f10ced1c12c323486c8a63518257b5d935ed8dec76ba8d49011c2a3e8e0961c867c4f0761083801ec2092191b317decb5⟩ (by decide +kernel),
  checkedHints ⟨15148926002491, 11, 0x2c1918da7af3da5f74bf6fbeec7b08e977e973042af68f31da7cfafb91d85b69f23cdf7b4dfb31ec214cff7a367d7fd671267c746099a618de95b7db4a7e4597da3bc4c06709a096111d81943470d1db7ac213bc867c4f07616df60a50928c8e8387082c6c4e1a4c12624f03d8412428f3fdb4bb13b07d⟩ (by decide +kernel),
  checkedHints ⟨15148926002539, 9, 0x12971e7e3b4f9f5f723b163085d1b3ebfeb431bd2aa4c12c223b129868ec213bc867c4f0761083801ec20921479feda5d89d⟩ (by decide +kernel),
  checkedHints ⟨15162935543527, 9, 0x42c9c0ddeba3753b22cd5b3b6d06def6f6234f82c9fadbb5bd1ed90c68f070a0c7c00f70fa181b436977f9⟩ (by decide +kernel),
  checkedHints ⟨15162939821627, 10, 0x914d4313f783713ef0fdbb7672cdb1bcbf1368505b5fdb6f7c3b0659f470b27c4d0ededfef07b51ec44d98a731f470e6348f83c4d1deb0352492f33fd1c62b218d1e0f13505ac9d64d491d1c77a383391c47e8e828ac68380b27b53c77a1418f801ee1e82c4da1f9d11d29d⟩ (by decide +kernel),
  checkedHints ⟨15170603587303, 6, 0x498f218c1d85b7d829424a323a0e1c20b1b138693049893c0f61a1a5d⟩ (by decide +kernel),
  checkedHints ⟨15174280318407, 13, 0x463fda5fb39f6b899a7547d99dff59db9fa4f4fee259a3a86c29ae26c2bd471bfbcc62ed69d9890972fbd59d80d842997136cb90b0a5fd348d9b6d7d176b4e9cf66764bdff59f99cc547a10aabda5fb39f6fbec6d3a5fec6d3b4e88674bfd85a769dd3fa5ddb58d2c70cec297fb3f3310ceb4ec2d3acdac364363c552953ec943633631d1f19ca9ce0c52932678baf33115fa3ed3918d9286a4fa3953858c115fa3ed3b4e9776162ed390c315493ebc9faa7494cf4eac9964fa3c47179b8ac6f4e231f4788ed3ac3a7f4086838dfee5b49f40dc8f23b4e977604394a293708a180b34e5cc9cb2cfc2449a94e3bb858ca29da5c18b7893ec9ed4f0e4ac4dd1dd1b29065be65c90ecb301697993f89fe1ed3ac24331e9a5ccb5⟩ (by decide +kernel),
  checkedHints ⟨15178470682987, 9, 0x20093de835d1b3ebfeb31f2ff7c0db129868e1a3b6f58427790cf89e0ec2dbec20e67f61c20b1b138693049893c0f610490a63a7bdfed⟩ (by decide +kernel),
  checkedHints ⟨15178475003053, 9, 0x472cecff4e7b93beebe1db6f9ab1a431d1c12dbf713b4a3789be67e0e29d87219f13c1d843b414a125191d070e1058d89c349824c49e07b082486c75fabd5⟩ (by decide +kernel),
  checkedHints ⟨15178476686791, 9, 0x15e4d8ff42139eacec06c2c5da40c551ea92164e37ed0f703011da742a3e8e151f4769da139eb0be66a29cc50498c1fafeb0d0f5594a7c20ed3aa3d00b27b53c00f69d39eb0d090cb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank9 : List ProvedWord := [
  checkedHints ⟨15178596224462, 5, 0xa5b49f40dc8f23810c131f13fc3d8779⟩ (by decide +kernel),
  checkedHints ⟨15178608696493, 9, 0x2fc62176df0f6c3b899ed18da70ed7eb243ac9f47d3fb13b3e8c0ae30e62828ae91d84015c352f610ed96d27d03723c8e04304c7c4ff0f617e487a6bf5⟩ (by decide +kernel),
  checkedHints ⟨15178608807367, 8, 0x9dbd47f12e96c57d8a6989cf48567603730fc8e37e69151ebc4e87a8df9cc530c85a7aabd39f65a3c8679a19571867cd8dd470ced1d8486cc535245e6e2b1bd388c7d1e23b0cb693e81b91e470218263e27f87b090cc7a6cb5⟩ (by decide +kernel),
  checkedHints ⟨15178990773347, 10, 0x25922c5393edbd16df7dd37c1a638f2f3ff1e6cbe128c793918f2c3fc90a097adf7584299fef46cfafface24cf8e8c1334c31bd2b6fb694fc8b2fb4778980ce13412c223b032868e1a3b6f58427790cf89e0ec2dbec14a125191d070e1058d89c349824c49e07b0824851e7fb579a5d⟩ (by decide +kernel),
  checkedHints ⟨15178990773563, 11, 0x58a5df3f934f5e7b4beec7b036cc7b08533fde8d9f5ff58629b47029b518a8e0ce13412b3b11d81943470d1db7ac213bc867c4f07616df60a50928c8e8387082c6c4e1a4c12624f03d8412428f3fdb4bb07d⟩ (by decide +kernel),
  checkedHints ⟨15178990776683, 11, 0x20429ef41a99fef46cfaffae9730629b47029b518a8e0ce13412b3b11d81943470d1db7ac213bc867c4f07616df60a50928c8e8387082c6c4e1a4c12624f03d8412428f34ba87dfed⟩ (by decide +kernel),
  checkedHints ⟨15178990777395, 11, 0x200d4cfbcf485fe687b4bef27bb1ecb2458a727db7a2dbefba6f834c71e5e7fe3cd97c2518f27231e587f921412f5beeb08533fde8d9f5ff59c499f1d1826698637a56df6d29f9165f68ef13019c26825844760650d1c3476deb084ef219f13c1d85b7d829424a323a0e1c20b1b138693049893c0f610490a3cff6af34bb07d⟩ (by decide +kernel),
  checkedHints ⟨15178990777435, 13, 0x126f9d95b9eceb61bef06cc7317b657ec2fee4760f185684a31e4e463cb0ff2428241af6faf5b5eb0aacea190ac2090bfd06a67fb3ebfeb5c4c77f57d62c18c77f53c57c132612798e90abda3cc76c2fefb7ecebf8e5fc9e8f37ded37ecc7bd630999251d1826690648fbd2b4a7e4597da3bc4c06709a096111dea4c19409759f433b476109d821cc532a4b7f073e2783f5fd61052849464741c3841636270d2609312781ec2092147906b237fb7b929d⟩ (by decide +kernel),
  checkedHints ⟨15179025815271, 9, 0x455591737b26ee1b609a9bdb35786d74656d72396356db6dc9ee430c1f4561186107003d86a6d0d2eccec2ed0d⟩ (by decide +kernel),
  checkedHints ⟨15179025897019, 9, 0x81e65b767efebb91b092b1630f27a2c6e4f6db41b6a5322ce86c7623d814d18c79d1ba9d8c93a16111de43183b0841c00f61a11e7f95e697739⟩ (by decide +kernel),
  checkedHints ⟨15179025897075, 10, 0x20f3b3f7f5dc2f723698992562c61e4f42c6d0dc9edb6836ca5322ce849b6c7623d80a68c63cc35d1ba9d8649d0b088ef218c1d8420e007b0d08f3437f95e697739⟩ (by decide +kernel),
  checkedHints ⟨15179191424743, 9, 0xa8e6bc9b0dafef27763b7ada24c61336876a8f6fd77465252c50528494b46c8e83a538329665c09636a7f13fc3d84068d5a5d⟩ (by decide +kernel),
  checkedHints ⟨15473041961326, 11, 0xa079abffbabdf8fb0efcc57aa3b2766b7c024dcb7b8a2457ee727d76778bd8efcd1bf328f687a9d7c7de4f7abd987f76b74db6c4d9470ce0951d8efec252e0c9a24ee9e218e86b4ed1e19e87392eb72c0c9704975a6985952f97bf72ea0915ee758024fa1e6ddadd36ccaba7ed261d47e1c2918e5fc4f327d097551a9d4fa8d5⟩ (by decide +kernel),
  checkedHints ⟨15501821851831, 12, 0x2733399a075affa93b4cbc1cf3bad861ecd86bba694d84e27311edf8976b55dea5bdbf6c40e90f77b693bd8605ee6bdce19d69c846c48662fcb0c7539db2f610f5facd87f198c0eef6d27668643a3ef07b66ecbbbea32e4d84f37e5a43162b44191d070ca231895a4ae63ca3467343233c93993031c5c9b478675a761217e4369f12fcb6298a8d91e691966f4a849cb1833d476121d1f6088ec2fcfcb12d54ff13cbbbc1ee5b49f40dc8f23810c131f13fc3d85f921d8cc63a8f6f55⟩ (by decide +kernel),
  checkedHints ⟨15543611163575, 7, 0x684e7a73da1fa0e37abdb03b2873b73db18382b0a0c7c00f70fa1a1646f35⟩ (by decide +kernel),
  checkedHints ⟨15577957271098, 7, 0x4d29e25f966c6d29b0fa50a8ec209216433e2783b0841c00f610490ec705⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank10 : List ProvedWord := [
  checkedHints ⟨15625513300334, 11, 0x100b3d5d4ebf5b51d810c2b415a2b563589bd1b8fa9db0497083b98d58e6b78adee25d686c7739c5eca1e76bdb8f8fbb1ef57b174c25d0fe5515ea75cebfad8323f36d0844744a23e6d8ed31f7b5b8a31297064d12774f10c7435a768f0ce9db655d3f6930ea3f0e148c72fe27993ee3425d546e4e8d5⟩ (by decide +kernel),
  checkedHints ⟨15627392348526, 13, 0x29e3b8e758e63fab71a1edaf76b6553fa9970ed7b43dc5d319ed1daf547b5c94f727bb1ec1a31dfb5d5477f5b09d9adf009372dee28915fb73b5d739d9d8d6cf46572d57ea92fecc773d7ddd8aae3f6573aee027df3fb57ecaf952aaabdd7586c79540bcabe2bd4eb9d7f5b094b8326893ba78863a1ad3b47867a131f69db043a6a8ac1580b567f9b5f26e6d8eddadb2ae9fb498751f870a46397f13cc9f4d686e2a36e76bae2e9f5⟩ (by decide +kernel),
  checkedHints ⟨15629725402039, 10, 0x24373e16ad55a1de8ed69304cf5fb598ec08e6962c3e8fa3e4d44e2502a3b0d8d44909f1318aa495182a3e8e09c9ac2041c00f61a1b1a43b1eaadc90d⟩ (by decide +kernel),
  checkedHints ⟨15641479359950, 9, 0x1223aaa47ef476dd66630a19b6b1fed9b72da4fa06e4791c60e007a2584dabf697207d79d⟩ (by decide +kernel),
  checkedHints ⟨15646660038203, 6, 0x42d5f076cd556433e2783b0841c00f610490d0d⟩ (by decide +kernel),
  checkedHints ⟨15646680941495, 8, 0x30bfd57d453068ec209eab72ccb335531de433e2783b0841c00f6104f5598f35⟩ (by decide +kernel),
  checkedHints ⟨15646936859575, 10, 0x58d984d7626da8bef86c18484c77ed73d69a3031fa5151c13712159da28e490194347612104b219f13c1d8420e007b082486e3b1eab5caf5⟩ (by decide +kernel),
  checkedHints ⟨15646944987931, 7, 0x9a4c58d2183182712818fd28a8e092159dba8d49011c2a3e8e0961c867c4f0761083801ec20921d8f55⟩ (by decide +kernel),
  checkedHints ⟨15728781625063, 9, 0x54b99354d5a9fbe1b2c754fc0ec8a3cc56fc2ee4ec551c0ed0d916c6db68afd8cdd96dfadc8d955737b26ed90c60ec2107003d8686c6d0d85da5d99d⟩ (by decide +kernel),
  checkedHints ⟨15782032717223, 8, 0x20028c7d0798a3167838c1f5ab08c46057083eb50164f6a7801fad58685fa8b5⟩ (by decide +kernel),
  checkedHints ⟨15782979638695, 12, 0x293ffb6fb76dcefbb6e3b65ec236c4fb74f4c6aafee57ee57b6eefe8ef35cffb6a6fecb7b7edbb6c349d08d19b1f952aa6bb13eebacb8a152f6ca64db1324713dde86d9aaa2ffecd7b1e4e52fd1b3e1d2d26291038cb94a6053ecbae8d45748f83b6fb1430d4e20b3127993f9ffece8cd46f9a052ac4cc9d793ca3162612781ee1ed3b43edb8298d03e8b5⟩ (by decide +kernel),
  checkedHints ⟨15825574587851, 9, 0x116463cad599dd3fee2b79bd9377e934c4cac6d971eb2d417ee677cbd9853f23fa3a8e3d4da88ec7ac2c6f99cdfd8bfdeb6d0936623a4aa6487ec63065be65c064e849b48c49e05bfc3c7aa0d96a5cdf5⟩ (by decide +kernel),
  checkedHints ⟨15831474504995, 8, 0x295e5052ac2a097b1a2d29d2fbfe17cc2f342bc7657ca856c298e6b7a5e8246b779305063e007b87d0f4d5e7051ed⟩ (by decide +kernel),
  checkedHints ⟨15831474506850, 6, 0x848c1418f801ee1f429d5b9⟩ (by decide +kernel),
  checkedHints ⟨15833478874931, 9, 0x23c25be29ed2fb3ed95568766bd800cf421573911d8595917ca856c123a2b0a0c7c00f70fa1917051e5b9b1d⟩ (by decide +kernel),
  checkedHints ⟨15833605236075, 8, 0x874c12f3e23557bc1b258c79ce767635b0033d088ec1418f801ee1f423ce72bc855⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank11 : List ProvedWord := [
  checkedHints ⟨15833621882219, 6, 0x1015a659915b8276763070561418f801ee1f4235705⟩ (by decide +kernel),
  checkedHints ⟨15841573803751, 8, 0x1032b7a1f5d91adbd8024ff5dd6dd1ee0766431a3c1c2831f003dc3e87d7646bd5⟩ (by decide +kernel),
  checkedHints ⟨15849626867431, 9, 0x32b9809ce06bd595df2b13ec2b6714fa7a8dbb5bc9c65f2cd193e9e3d81e672ff3fa36bd6b776ddf9c8d6def277ad990b31a3c1c27b6431a3c1c7a801e13d85063e007b878f5a191af5657705⟩ (by decide +kernel),
  checkedHints ⟨15859925937611, 10, 0x196cefefa68cab99f09a93567623b1eb363bcc0efcaf4dad5a340ecaf6db457ee4b32c8da3d16c5333e025b2f95381d3de4d99d0aed366763119d270ced1c276849b311d2553243f631832df32e0327424da4624f02dfe1ed3797526cb526d⟩ (by decide +kernel),
  checkedHints ⟨15859928012519, 7, 0x114530ad5c4d15bd0d8ed90c68f070a0c7c00f70fa11aaaba07d⟩ (by decide +kernel),
  checkedHints ⟨15865669770413, 7, 0x5c666433e2783b0841c00f610490e3539d⟩ (by decide +kernel),
  checkedHints ⟨15865696945895, 7, 0xaaf3764c4289aedb1de4ec2920a8fa382584107003d86848687579⟩ (by decide +kernel),
  checkedHints ⟨15865700091623, 6, 0xaf1d060a0c7c00f70fa15e705⟩ (by decide +kernel),
  checkedHints ⟨15880409649847, 12, 0x11119beb89b0a654609eeaf5777a5bdd6f73d7ed7dd324fd83f777d80edf395be48e5becba493d1f42b4055cbee5b9599a4fbafc685475b7b19da8bb17c011f07f2d045a19fff4e76cbde4341fa93f547bddf67c4e628123e0f14e0ac292859853c93494cf4e24af11fa3818cf74e593a8e1418f801ee1e22fc68406f757aaed6b9⟩ (by decide +kernel),
  checkedHints ⟨15881997528526, 10, 0xa266be6dd99f6e417efc77cbd8aaa47ef476002de6dac7fb66dcb693e81b91e47183801e896136adcbf697207d⟩ (by decide +kernel),
  checkedHints ⟨15887175123895, 6, 0xe4ce8967c1418f801ee1f42bc90d⟩ (by decide +kernel),
  checkedHints ⟨15887181415351, 6, 0x54531126d1c1372c0474561418f801ee1e0998f35⟩ (by decide +kernel),
  checkedHints ⟨15888197985205, 9, 0x8a159fb39df76d727c530a4b69fe5b218d1e0e1418f801ee1f437ca4ecf22d6b9⟩ (by decide +kernel),
  checkedHints ⟨15891768674779, 8, 0x2312887cfe9efdcb6c20edb6eb497df9fec524151f4704b0a6fbebf9841ccfec3841636270d2609312781ec342422bbb1⟩ (by decide +kernel),
  checkedHints ⟨15891768675229, 8, 0x2625109efd91fef65b98e8647bcedcf6c524151f4704b0a6fbebf9841ccfec3841636270d2609312781ec3424342cb5⟩ (by decide +kernel),
  checkedHints ⟨15892246431463, 6, 0x906111d87e5e43183b0841c00f61a1216ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank12 : List ProvedWord := [
  checkedHints ⟨15900016952039, 8, 0x471376b1bdff6d453068ec20976b72d88c04b5576de433e2783b0841c00f6104d75988b5⟩ (by decide +kernel),
  checkedHints ⟨15900177228843, 9, 0x23caa5ff706c297a89ce42ae2f635b165351e8f253da5f7d3b01573951b11d8917ca856c0a0c7c00f70fa1917051e6c7579⟩ (by decide +kernel),
  checkedHints ⟨15900185085755, 9, 0x6835afa1ef8f253da5f7d3b06e42ae72a3623b44c8be3e6765645f2a15ba0c123a2b0a0c7c00f70fa1915b9c1479b1d⟩ (by decide +kernel),
  checkedHints ⟨15900193875307, 8, 0x19632df383b2be542b61da0f85d1a6b78ade85f9c5ec3077e4158f93034bf89efd61418f801ee1ff3b4235705⟩ (by decide +kernel),
  checkedHints ⟨15900194005355, 8, 0x309322c6afbc8d11d9518a743657ca82831f003dc3e842aaf322d75⟩ (by decide +kernel),
  checkedHints ⟨15900200273719, 7, 0x24c644731263657ca856d4531126d1c134bdb97793011d1585063e007b87827a6cc705⟩ (by decide +kernel),
  checkedHints ⟨15900200273767, 7, 0xdc330f3f2b6542b67931b2b72666704dc746e8a6224da3826e5808e8ac2831f003dc3c13312e705⟩ (by decide +kernel),
  checkedHints ⟨15902123447143, 9, 0x25ce79cbea773ad54c773d6ab98c9b17e58f2b7a1ae739b1d82302831f003dc3e873955d5e6ba8b5⟩ (by decide +kernel),
  checkedHints ⟨15902123976043, 11, 0x42ba6dcb7686fd0dea8d88ec7aca29d756eed2be72cbcfad561b556b935eebaddbedd9fd4d859e73b3bc5ec123a2b083801ec3421d57961daeb82b73b1⟩ (by decide +kernel),
  checkedHints ⟨15902127376187, 12, 0x185e63fa9aee7586b9f14fca98dfea55446e0df36c7f4e5b437e8eeb43457a1dbfad88cd555bbdd0ecd7b7b73058d45a1f8c2f4a77ddb0e8fd2a2b743c4b8c7f1a1d5f546cc0d4924bccff4718a2a4c88fd1d13cda091f6aa2b05063e007b87ed5a1f888dfeadce735d6b9⟩ (by decide +kernel),
  checkedHints ⟨15902131569467, 9, 0x341b4a60067a19e79ae72dc88edf532cf5cbe556bac123a2b0a0c7c00f70fa1ce79ab735d479⟩ (by decide +kernel),
  checkedHints ⟨15902131569523, 10, 0x80019e845acf2dce73cd4476116b3df2ab5d6abd8091d1585063e007b87d0e72dcd75e6bfd479⟩ (by decide +kernel),
  checkedHints ⟨15902131736941, 10, 0x2a49d73b3f7a364bdfb6c2ab73daaf6bccfea859304fd56aa63b9ebb2cf68c60f7c82b029b3e30e21a920c4711fa3ed385063e007b87df3439cd75ae4b9⟩ (by decide +kernel),
  checkedHints ⟨15902131994989, 9, 0x7e18f2a5579b6abdbe0af7daa98eddb73d608f68c60f7c82b151b69fe585063e007b87df3439cd75ae4b9⟩ (by decide +kernel),
  checkedHints ⟨15902140335982, 9, 0x58a635561dbb6e7acc76ecdb3f554d7be3fb2490560b4fb3686e5815a307b1a0ac456fb3b0a0c7c00f70fb1b429d686f76f35⟩ (by decide +kernel),
  checkedHints ⟨15902140340014, 10, 0x58a7d7d86635561dbb6e7acc76ecdb3f554d7be3fb2490560b4fb3686e5815a307b1a0ac456fb3b0a0c7c00f70fb1b429d686f76e4ef35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank13 : List ProvedWord := [
  checkedHints ⟨15902253671735, 11, 0x82279ae721bdb0ecc76edb42f9a5b457a1dbceb5ea1f2ace92650af3fd7caae7b2fc2fb0f7fca955e6d9b46f8ff5a1c5ec6b6046a5a16304fc6e7653b1d1fa50862351582b743c4b8c7f151b1526447e8e1418f801ee1ff111b43fd579c1546d75⟩ (by decide +kernel),
  checkedHints ⟨15902253675571, 12, 0x285f8bbf8bf446d46d0bffaff95ceb85ec37c0b9d75f2a55446f36f06c414c57a1db368dcb4febf1a1ce457ee2f635b02bd96dceb2c545f829a969593ca3fc9c15c45a1f882eb2f639b757d85f74db1d1fa50862351582b151d46c4762a4c88fd1c2831f003dc3fe222d082eff50eabcd75b9d⟩ (by decide +kernel),
  checkedHints ⟨15902257603947, 9, 0xb47cc575c146ae72a3623b7cf9d95ceb84b831d943a0892c3d7afcaaaaf6671d0b5561d98ef38c0a0c7c00f70fa10eabcd75c1479⟩ (by decide +kernel),
  checkedHints ⟨15902257849703, 9, 0x9583aff951626537ca95555ef9b629d986603a15eacfb0ed88b31be89c5ec6b688c1418f801ee1f42ed57951a2d705⟩ (by decide +kernel),
  checkedHints ⟨15902257865063, 9, 0x95472dab3ef3ad626bc7654c63f2b5d4aaaaf6167cbed55db663b02831f003dc3e8579aebcd5468b5⟩ (by decide +kernel),
  checkedHints ⟨15902265460535, 10, 0x20de87d47b4befa7763d9aa7156e7653bfed842ce2ad9550ceba8595aea6bbe54aab0cc123a2b0a0c7c00f70fa1aeadce0aa345a9f5⟩ (by decide +kernel),
  checkedHints ⟨15902265460539, 10, 0x3419f6fa761b9ce546c4762167156cae7584476562ad750b2a6bb5d7ca955a198123a2b0a0c7c00f70fa10eadcd75c1479b1d⟩ (by decide +kernel),
  checkedHints ⟨15902265786715, 10, 0x2b3cd65344e75bca6234aaaaf75d6714c79fabb3b1adbf76fa9d063cdb315b0033d0e7223b048e8ac2831f003dc3e87391e5b95e79ad75⟩ (by decide +kernel),
  checkedHints ⟨15902273794510, 8, 0x1061d7263b93bd9de2f62db6fbd92fb31ec924347a109db218d1e0e1418f801ee1f429d526aae8d5⟩ (by decide +kernel),
  checkedHints ⟨15902273794958, 9, 0x15ce67d727763bd9de2f76bc97bf759b8a6556bac924347a109db218d1e0e1418f801ee1f429d6e77674fa8d5⟩ (by decide +kernel),
  checkedHints ⟨15902274250091, 7, 0x4b2bb332aaabd98b41f18382b0a0c7c00f70fa11ab5d705⟩ (by decide +kernel),
  checkedHints ⟨15902274253166, 9, 0x2317355dce73ba1679dce82426b5531dd76c01269d412abbb3bc5ec2ab73d94213bb963070561418f801ee1f429d55746aa8deed⟩ (by decide +kernel),
  checkedHints ⟨15991448115383, 9, 0x24263ff94bbb7e3d86263b17e48584e77bd6d29a519f4751c5476158485f97965c9da4caa35a761217e586df46427c9fc43b4bbbc1ec223b0fcb96d27d03723c8e04304c7c4ff0f61217e663b11ed⟩ (by decide +kernel),
  checkedHints ⟨15991564737773, 8, 0x4494d556d923f7a3b4c9bc723e10c68cd8d23e0ecaba7ed261d47e1c2918e5fc4f327827db705d5d⟩ (by decide +kernel),
  checkedHints ⟨15999976188087, 8, 0x15d664641fa139def580f36431a3c1cb74163256ed542831f003dc3cb76845aa4d79d⟩ (by decide +kernel),
  checkedHints ⟨16047286638775, 10, 0x303916f861877665917f9bbff0389797839fd24f7ab0b43a2db65ecfc7a48935e7ac2653d11f743d96932a8d69d85f9deac3630c121b15c0ae25aa9fe27b0e0f72da4fa06e4791c086098f89fe1ec2fca4d98f4d1ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank14 : List ProvedWord := [
  checkedHints ⟨16051510548658, 11, 0x1056d89ebf5a07487bbdb49d898ec627ef0fdc4fb7c324a251ef389669694cfa3a8e2a3b0a43bcb0e8fb796336977783d898fc5f939db2f65c9da4caa35a761217e586c111d85f9f9625aa9fe27977783dcb693e81b91e470218263e27f87b0bf24331de7635cc75⟩ (by decide +kernel),
  checkedHints ⟨16051512649911, 10, 0x9f140eef6d27636387ee27d8ab32e26c34243b139d80b321796111d87e5e43183b0841c00f61a121d8ef35cd4ec75⟩ (by decide +kernel),
  checkedHints ⟨16051515795639, 8, 0x450ef6e3b64641fa139def580f36431a3c1cb74163256ed542831f003dc3cb76845aa4d79d⟩ (by decide +kernel),
  checkedHints ⟨16051579748791, 10, 0x21b0c877ac55ae4e77bd70d30d7aa6335ec0eef6c9a32159dbcb088ec3f2f218c1d8420e007b0d090ec6a752690d1ed⟩ (by decide +kernel),
  checkedHints ⟨16064400697527, 10, 0x24130b7504d9f56dbadded90f66a3a1156742d54affb13f8a7c229c4fdf2d02adf8fe9947f9741684b777ac079aa4d90c68f07414b74163256ed54affb11666c6118f89e64f0a0c7c00f70f414b76845aa4d79d⟩ (by decide +kernel),
  checkedHints ⟨16067568632759, 10, 0xa6413ec1db38bf70dbd1d9c2e76cb13a11c2d0d95f2babfb0add09b7b7c7ee67da2fb564e873b7cbec52798c151f4704a0ac3428b2714682d0a0ad2598ef4c39db041d05001e82b0d0b4243c290da9d⟩ (by decide +kernel),
  checkedHints ⟨16067593812314, 8, 0x6e1984c84f7ab3bd96171610561490a8fa3b0841c00f6121b8d0b8ecb5⟩ (by decide +kernel),
  checkedHints ⟨16067621922999, 9, 0x15d7bcf8d666c4ff2f4273bdeb305c8d4a64954a731424328e0f7328fa48123e0e11e29c1e1d89ca19f99815c0d6e95b85063e007b87b55e845aa4d79d⟩ (by decide +kernel),
  checkedHints ⟨16067855396302, 7, 0x82c72da4fa06e4791c086098f89fe1ec3c2eaedf5⟩ (by decide +kernel),
  checkedHints ⟨16230239192891, 9, 0x7a7cc81d0bcafc627de1fb0adc4cd0b363f68b899fd1b1fa1daa3d87471de9146447e8e82c4ec1cc691f071deb218d1e0e828ac68380b27b53c77a1418f801ee1e82d0fc7e7705⟩ (by decide +kernel),
  checkedHints ⟨16230266246887, 10, 0x107fff47b795996598477ccc22b7cadc2b709d91bb3adbde4eedb30d27248c5368f47e8c554be11c00fa3f7dffa13d9193e4a7cd62ce18d94de4f98cf4f997ac9cb553ef9304a116ac49d4c9164ff3270135d3e293127e96f02dfe1e3d646ecebd5⟩ (by decide +kernel),
  checkedHints ⟨16261910824679, 9, 0x5165fefc17b57c0b27ef5d6ddade8f7f999e8d5b6db41b60a0c7c00f70fa1deb0357995d⟩ (by decide +kernel),
  checkedHints ⟨16262478501607, 9, 0x4a29a24d83e4d0c3fbe4dd6dd1ef6b703bcaccb2cc23be66115be56e15bb6f793b2327c94f9ac59c31b29bc9f319e9f32f59396aa7df2609422d5893a9922c9fe64e026ba7c52624fd2de05bfc3deac8da5d⟩ (by decide +kernel),
  checkedHints ⟨16269635617563, 9, 0x4197a1bf437ab3b96d8f58eb67144faf59e467db53ec047056107003d8513835d75fb437bb1⟩ (by decide +kernel),
  checkedHints ⟨16277986630829, 7, 0x2ac6ca32171de36c28f219f13c1d8420e007b08248779c9d⟩ (by decide +kernel),
  checkedHints ⟨16278013806311, 8, 0x24ed87eeb346dfa311b7a7af5a0adb75a43daa3043dbad56db6d1490547d1c12c2083801ec342420d5bb7b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank15 : List ProvedWord := [
  checkedHints ⟨16278016952039, 8, 0x6eb39ca76f835b1de4ed7adb13d2418646d04a76bd698913e8dbd3d324d0356dbad7e66005bd5b6eb6db41418f801ee1f420d5bb7b9⟩ (by decide +kernel),
  checkedHints ⟨16292328311579, 9, 0x10672cbe93af2c7ad8b3c861cc691f071838ceb0841eaff669fa0078ceb0d0a0dd890d⟩ (by decide +kernel),
  checkedHints ⟨16292328311703, 8, 0x1bbfff2fc64cb3197e86b26a1ade98fdccfbc863167838c1f5ab0841eaff602c9ed4f003f5ab0d0a4e8b5⟩ (by decide +kernel),
  checkedHints ⟨16292328311709, 8, 0x224ea6fecb7bf6b033a45b218c1d8467420f57fb001e33ac3437ca0de1d⟩ (by decide +kernel),
  checkedHints ⟨16292328317847, 9, 0xbf266f5a149d39df76d2730b19af6db537ef7b75935098fdccfb66de4318b3c1c60fad58420f57fb0164f6a7801fad58685275268b5⟩ (by decide +kernel),
  checkedHints ⟨16292328317851, 9, 0x1033965fdea93af2c7ac643183b08ce841eaff6003c675868506a4dd890d⟩ (by decide +kernel),
  checkedHints ⟨16292328317853, 8, 0x359bad835e33a6f8af799083b6eff190c60ec233a107abfd800f19d61a1be506ef5⟩ (by decide +kernel),
  checkedHints ⟨16292328319383, 9, 0x28295673f45dfe4df9563ffb69cefbb6514e62a061076bfb4333ec1457c1cc7ec62cf07183eb566a0049e0798fd80b27b53c00fd6acd685861a8b5⟩ (by decide +kernel),
  checkedHints ⟨16292328319387, 9, 0x10b20cfa0d7963d68598093e84c7ee67db36c6bfbadbc863076119d041c6740078ceb0d0a0dd890d⟩ (by decide +kernel),
  checkedHints ⟨16292328319389, 8, 0x12166024fa131fb99f6cdb1afeeb6f218c1d8467410719d001e33ac342836f9⟩ (by decide +kernel),
  checkedHints ⟨16292328319767, 8, 0x139ffcbf5935098fdccfb66de43514fe26145748f83b0841eaff6b898e9c0593da9e007e9fbb0d0a4e8b5⟩ (by decide +kernel),
  checkedHints ⟨16292328319773, 9, 0x4e2cc675277c77edb3218731a47c1c60e33ac2107abfd9a7e801e33ac3437ca0dfed⟩ (by decide +kernel),
  checkedHints ⟨16292334610839, 12, 0x3ac679fb15bf282bec0cc3d34e7df6d39df76c629ae231f7c9b475c9eb561f6de5fb09d9b66646c20b2798fd858c8beee0d9aeb561b662b7a3b08b302b98fdb36c08683eb6e5b49f40dc8f23b5fd36d000d2fe27d93cc7ec064e1b3d3e14a624fb27b53c086098f89fe1fad59ab0fb6cc7a68b5⟩ (by decide +kernel),
  checkedHints ⟨16292334610843, 11, 0x28bfea3e033b4bd8aa835e5ecb8a9eb4c1a4c0cb7893cdb4c7ed9b71472da4fa06e4791c6740593da9fadb0218263e27f878ceb0a0df6de9a3c90d⟩ (by decide +kernel),
  checkedHints ⟨16292334610845, 10, 0x1aa30c3edb7bf763ec8bd6983498196f1279b698fdb36e28e5b49f40dc8f238ce80b27b53f5b604304c7c4ff0f19d6141bedb7cf4d⟩ (by decide +kernel),
  checkedHints ⟨16293404282269, 12, 0x1454c6da73f763ecdb76c6a87cc610cf2dc8763c3b155069ceee768333699b4e2aa56ec35776c7dfefe797c20dd1a8921610defdac81c64c226b7a6dba376363ed076f49a5f8aaa36f2ce26629a920238547d1d12c32da4fa06e4791c60e007a258487db7626d7877ba9f5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank16 : List ProvedWord := [
  checkedHints ⟨16293404289301, 12, 0x13c351ed2fdf4efc7deaf6f3f30f3f6d92eefb76253786c87dd4f3432f970cff433b7428d72642f1eeac315797ec277453b63a87cc610cf2dc8763154da9ceee77b0d1558b0c31457002de89f6dd89b6d8fb66d8c3edd92b8afcd2618aaf2d83184436cc56cc535240470a8fa3a25865b49f40dc8f238c1c00f44b090fb6ec4daf75989f5⟩ (by decide +kernel),
  checkedHints ⟨16293404289435, 12, 0x873b2df51ed966f3d55ed2fdf8fbe9d963a5bcf6c84473bc9fcdad75a6f78dd90ec88c1126dbb1d1bdd6c7db36d0763636cfb77a3b30797fdbaf2d81fe5112c3b139d92b8afcd261796629a920238547d1d12c32da4fa06e4791c60e007a25848763dd62a9b50de9f5⟩ (by decide +kernel),
  checkedHints ⟨16293404290331, 12, 0x13c36bea3da5fbf1f7d3b7df621d8089f6d36dd8f75b1f6cdb41df74cc3edd983cbfeddf49a5feeb15546de5cf73777430887badb3eddb03fca22584e76629a920238547d1d12c32da4fa06e4791c60e007a258487bac55d89b50de9f5⟩ (by decide +kernel),
  checkedHints ⟨16293909701015, 9, 0x11647b11ab0d4e7773b0a4d8717b1adbf762236179629310c2a3e8f42c2123a2b083801ec34243b18aabcf75⟩ (by decide +kernel),
  checkedHints ⟨16294079506892, 10, 0x8959983b7cb5566a5bddaf630759a7556d923f7a3b0d8d87076c7d916b130a2be0e800b7e0ea24db59b681cb693e81b91e4783f7e8c60f83a003f07512c26d6f9f6de1d⟩ (by decide +kernel),
  checkedHints ⟨16294079571310, 9, 0x3fd9a28fdb417effaffbb0459815d9b72da4fa06e4791cdb41457c1c60ecd40093c0f003d9aa2587db4b995d⟩ (by decide +kernel),
  checkedHints ⟨16294345777555, 10, 0x81ab35090b0f7586ba3ede5845382998684069cefe8c5240470a8fa3d0b0e43183b0841c00f61a12101bdd7db7621bd⟩ (by decide +kernel),
  checkedHints ⟨16294476855757, 11, 0x8a3fc59f96df1e9127d3457a9bab5ddb6d47623d87be14b400cf51fdba5c4e29e9a8afb16608e2933f2fe5bbc6e76cbd8b199280c0a34bf74f3142e9f12fa5695ab7c7474531cbaa5f0a60a3d2ae86ca73a7449a519c46d5be15c19ea3948fc2f9da94c647793ccbde698a7cc7c9410de38cfe65fc3bc8c3538f27e460c5bc49e64f627bc7baeae90d59d⟩ (by decide +kernel),
  checkedHints ⟨16294476979595, 11, 0xa5b33f3396da3fd86d0e8cc8e2f7ef2dbdd61b457bd356bb0eddb6ecb3691a06307f2d1ee958c9288a997d91d4b3b898c382bfe5d1217fd089f6ea8d97138a7a6a2bec59823f968563a4b805ab3ff9782ba25e3ecb2f66a3a8d96695a6acde947ba389aa3a26c7dda3011fd2ae8de0c0cf51d13eca8d9926072ea970079cc5091d2b71eee43186820079e96e359e472bba5c572ff15c00f71add2b744b926232ef170765c52e0a2be0e91d9574fda4c3a8fc385231cbf89e64f44fb2f1eeafbd59d⟩ (by decide +kernel),
  checkedHints ⟨16294476986763, 10, 0x215e67e672db47fa3e2791fc8e5b7ba8af61b7a6ad776db8c9957b4bf7e3ec47df4ec893f4a52dc299126a8e89f6e97138a7a6a2bec59823f968563a4b805ab3ff9782ba25e2cbdae8ea20c6011d23fa505d3e251c98aa70695dab7c2bd4744b926232ef170765c52e0a2be0e91d9574fda4c3a8fc385231cbf89e64f44bc7ba9f559d⟩ (by decide +kernel),
  checkedHints ⟨16294477900183, 13, 0x1b9985ddd1dfb76253786c87dd4f3432f970cff431ab35a776e868eb932178f75618abcbf613ba29db1d43e63086796e43b18aa6d4e7773b9a36c4db641b8a616322fbb8366a42c3b1b662b7a3b22ff6c7d9b6c95c57e693a1ed38a8e42c2cd5e5ac4cfa306ce97ec9e05bcdb6c7db36cc535245e6e2b1bd388c7d1e23b0cb693e81b91e470218263e27f87b0909b5d8fb6f75989f5⟩ (by decide +kernel),
  checkedHints ⟨16294477900185, 12, 0x855ed2fdf8fb11f7d3b3618389fb136d23ef75b1f683b66db8b67c793f6ebcb607f9452da2990b0ec4e764ae2bf349d0f69c5472161796629a922f37158de9c463e8f11d865b49f40dc8f23810c131f13fc3d848763dd62a9b53ea1bd⟩ (by decide +kernel),
  checkedHints ⟨16294477966734, 12, 0x211f341ac5b34e5b56bb0ede2fb51d8089b9bb136d23ed8fb41db36cc1db247efdbbd1db48c928e634a7c4b348047f4bd0d1232cfd291242c2a36c63da4c9f97d23f43314d0718aa4a966bdcc82e29fe8f11ca8ca5a151f47b9a896135715f14bcc624ae5a4fba4ff2791d070ecb97b9f85eefe0e91c007dcd44b090ec62a9b559dd5d⟩ (by decide +kernel),
  checkedHints ⟨16294478024078, 12, 0x841ac5b17f571221bb9a0f467f96d5aec3b78bed47615666dbb139fbb9d9193089ade9b6ec746f75b1f683b183d8db247efdbbd1dd43f49a5feeaa36f2ecb30415e23a96c51d9796f8fcbc15c86e76629a920238547d1d12c32da4fa06e4791c60e007a258487baec62a9b559dd5d⟩ (by decide +kernel),
  checkedHints ⟨16294478031239, 13, 0xbc30bbba3bf6ec4a6f0d90fba9e6865f2e19fe8676e851ae4c85e3dd5862ad6fef97ec2763469b562c6d31b4c87bae8d96d5aef17da8edb0cdb6c7d9cfdb36d90c61d3fb1eee821d8db3edd8559fa4ff2fedd797659820af11d4b628ecbcb7c7e5e0ae43b18aa6d6e7668d62c1457002de89d8e8d36db1f6cdb1b1b67dbbd1d92b8afcd261796629a920238547d1d12c32da4fa06e4791c60e007a25848763154daf7559d989f5⟩ (by decide +kernel),
  checkedHints ⟨16294478031243, 12, 0x7cbbab3b364a47ce2c7fc66fde1aaf7c7dd2fdf4ec47d9453b2cfbaa0dd1a8acc2ce0b0a7fbaa0d62da59dc4c746bddc84e8fe2643dd506cb6e8d86d5aef17d9b139fb0224db76247deeb63ed076cdb306c1ec6d923f7edde8eda4622587dba4ae2bf34987babcb0c4c92843116681e4721fcabdcca5a1d1a0ae892161314d49011c2a3e8e896196d27d03723c8e307003d12c243dd763154daace9f5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank17 : List ProvedWord := [
  checkedHints ⟨16294478031244, 12, 0xa98f3738ae2f88f1067f55eb1fe715355ebcf697efc7d88fb3ed91f36be4198da643dd746cb6ad778bed477ed981126dbb123ef75b1f683b66da2360d83d8db247efdbbd1d8559fa4ff2fedd797659820af11d4b628ecbcb7c7e5e0ae43b1b9d92b8afcd261796629a920238547d1d12c32da4fa06e4791c60e007a25848763dd62a9b559dd5d⟩ (by decide +kernel),
  checkedHints ⟨16294478032142, 13, 0x422311ec55b9f417effafc77fdd8f3da5fbf1f6fbec47d9f6ccd396d5aec3b78bed47602248fa6dbb1eeb63ed076cdb543f49a5feeb15546de5f7517df45f3187badb247efdbbb2cc105788ea5b14765e5be3f2f05721b9d98a6a4808e151f4744b0cb693e81b91e47183801e896121eeb157626d5677574b9⟩ (by decide +kernel),
  checkedHints ⟨16304085437299, 5, 0x4524151f4704b0c51841c00f61a121⟩ (by decide +kernel),
  checkedHints ⟨16304085535645, 7, 0x26251091fef658231490547d1c12c2083801ec3424342cb5⟩ (by decide +kernel),
  checkedHints ⟨16306032404711, 8, 0x1618a7c79025f01279a5ec2a1fdbf59ac61acf0ced1c276849b311d2553243f631832df32e0327424da4624f02dfe1ec280df6d⟩ (by decide +kernel),
  checkedHints ⟨16306269614446, 9, 0x53bb17dc5301d392603a9d457b53ec50bf213bb96c5a0f8c1df9056464c049fa97a1fd85063e007b87bf3429d5468d5⟩ (by decide +kernel),
  checkedHints ⟨16321124358803, 7, 0x4593b499546b4ec2c372da4fa06e4791c086098f89fe1ec331d8f4d⟩ (by decide +kernel),
  checkedHints ⟨16321325572381, 10, 0x40c2436cfb7715b0619ea829160486c5702ba0a12d54ff13d056191ee58e5b49f40dc8f23a0a0218263e27f87a0ac33d6f979dd5d⟩ (by decide +kernel),
  checkedHints ⟨16321325771159, 11, 0x122313bd79fb6cf4df6ecf1e3fbec1fc4d28cc3319ea82d0ec55eed830d31b67577dbb8ad852625998647b629ae4d867aa0a13ba298515d2395fece46829f2682b0a2647b0926f173a4dd97183a472bfdcb1841d05001e82b0a267acc7a6bce8b5⟩ (by decide +kernel),
  checkedHints ⟨16321325771163, 11, 0x28a981fff479413b67dbb8ad816306748ea0ab3b7963d6849f25154e81e93f137c4d238470926f173a4dd97183a4791d2bfd8c8f2c723b3bee126993723c8e10791d414007801f23a82b0a2762f3b43a1bd⟩ (by decide +kernel),
  checkedHints ⟨16322097625271, 9, 0x8d473936198ecf737f6cbd8b6dfb6b7c090d8ae05712d54ff13d8707b96d27d03723c8e04304c7c4ff0f617e526cc779⟩ (by decide +kernel),
  checkedHints ⟨16322398337485, 8, 0x2a33a49e519f687db2dab3d9626c947c4ca9d628e8e72654ea49a46a970f4e486c47d1e23ed3a126cc474954c90fd8c60cb7ccb80c9d093691893c0b7f87df2a36b9⟩ (by decide +kernel),
  checkedHints ⟨16338086658839, 9, 0x4c6acbeca2983476104af38d5876e587ed29de36c02382b083801ec2897ed16ac3b31⟩ (by decide +kernel),
  checkedHints ⟨16338113137895, 8, 0x1446b139e98f93034bf89f3db0a0c7c00f70fa16857961d⟩ (by decide +kernel),
  checkedHints ⟨16338113138119, 8, 0x800ecaf952ab3d31f260697f13e7b61418f801ee1f42d09d561d⟩ (by decide +kernel),
  checkedHints ⟨16338117856711, 7, 0x20c3f2c247456107003d8684865adf5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank18 : List ProvedWord := [
  checkedHints ⟨16338151572407, 8, 0x64a71dcf0b3ded49eccfb45f60e8f52711d864b33090d0e76c524151f4704b0c51841c00f61a121a1785⟩ (by decide +kernel),
  checkedHints ⟨16338176751962, 8, 0x14e9b09b099cf485677b2c494d47b43d1490547d1c12c273d086083a8f40079cf58684853acb5⟩ (by decide +kernel),
  checkedHints ⟨16338176838887, 8, 0x9cfe1bfc337ad6eee126494d47b43d1490547d1c12c273d086083a8f40079cf58684857961d⟩ (by decide +kernel),
  checkedHints ⟨16338179984615, 8, 0x1446b139e98f93034bf89f3db0a0c7c00f70fa16857961d⟩ (by decide +kernel),
  checkedHints ⟨16338248961479, 10, 0x5c52abe5ddbedfb7753d818f1289a776eaced46d93e63cd5a41239e6c92062778baca057cf29953dd3be8c7cc2fbfaced1e19d132d62ab0d96cc56ea7bf6ecb29b5747ea3e252ca7e9528caa765847c19ea3fc546d6766d2114fa3a920c1fa38c5764c0a6151f4f9915e23f47448249bc5fcacb19d26ecbf950515f0748e4a37952aa30f3696ec532abe542831f003dc3ecae89f8cb5beb31⟩ (by decide +kernel),
  checkedHints ⟨16338286448327, 8, 0xb030b5526db353dc56f6b30cc8fc925a3433a2586c249bc5ce93765c60e91c2831f003dc3d133149b7d4b9⟩ (by decide +kernel),
  checkedHints ⟨16338286464707, 9, 0x100a60d546c4763d78185aa936d9a9ee2b7b5986647e492d1a19d12c36124de2e749bb2e30748e1418f801ee1e8998a4dbeb2d4b9⟩ (by decide +kernel),
  checkedHints ⟨16338303241937, 7, 0x4326284cfa2662a3623b5a30cc8fc925a3433a26f961b4a31496d3c4ec249bc5ce93765c60e91c2831f003dc3d137ccc479⟩ (by decide +kernel),
  checkedHints ⟨16338355096477, 6, 0x981b091602382b083801ec289be579⟩ (by decide +kernel),
  checkedHints ⟨16338384456605, 8, 0x2a87894c6a4247fb59decb1c847c6a324ba9663688fc15d8512d7fd94ecea3524218547d1c12c202382b083801ec28921a171acb5⟩ (by decide +kernel),
  checkedHints ⟨16338384588013, 5, 0x2c867c4f0761083801ec20921⟩ (by decide +kernel),
  checkedHints ⟨16338438335950, 7, 0x88b3aaaf3dfb7681d1652fd24f7b4db4d46164fded36d9ab2da4fa06e4791c086098f89fe1ec3c2df5⟩ (by decide +kernel),
  checkedHints ⟨18613320522299, 14, 0x777e615b7f906df57643dc76c77586d59f76db098eb7f7f7e9cedb26199d47dadfb192cf931e5fa2d05f6a29b68e4a797d0aecced35e3dd7ead4ec97bfdf98ac688ea5b453fdf417dd6fd8edd34d11b3926b4ed3b179b83a784984302cfcb782bb0af1fdfb6d4e7622495fe8e51652fd4776eb4a64a4c19ea3b4db6b5bf62367ef9b4d86d1326d361b4fb567dfd6c153e067d1b4786705f6d3b03878ca29464a453d8a1253ecbbc5c290193a65c004792b915c3c1915e4af11fa38725626e8ee8d94832df32e48765980b4bcc9fc4ff0f6319c4799736261327a97f13fc3ff7dd85b6af1eebfceceb75⟩ (by decide +kernel),
  checkedHints ⟨19165896116078, 12, 0x86e79ab0ecb7b76da36cc771447df8dd87bf028c3cc856e4b33e3f4b38ddfa1b93e861e70294da1a42e76995c1bf5ee626d2372b0291fbcdee877c7f68dcde26d5a4948dcc32885c4b3480678deca774c64360fad3bb74f498a5ca8674e60751c19c8571b02acecfcb1bd94ed0d11f68b58d49191cf34328132e2970696f2970528494015d07c8e42b8d08c794e0f2dcab782bc6f653b0147089d46f4f248f0e1d0ca9ee9c6b3c33b476319c4799736261327a97f13fc3c8571b0280adcf35a6d⟩ (by decide +kernel),
  checkedHints ⟨19166043210679, 12, 0x1031b95686854d6e494992ed0dcaa634fb53bdd4fbc1d83ffcc974d7f647fb91ec12ea98c549a7bbacd214975cad36d0b9bdd0ec35fe6fac7d6b1e408f8d6eb34974d7f75bd96f663b168e8b433390a07f6677a3753b077d0d18593f2fe8efb9bd23fdc8f7ac66150319e9619651959312beb3d4768e7a306564982a7094d4a7acf0ced1d66ba4fc1dd1cc505d3e33fa54a34d19e9ca29b56f857a8e849b311d2553243f631832df32e0327424da4624f02dfe1eb3485a149769b5b959d⟩ (by decide +kernel),
  checkedHints ⟨19184283767655, 10, 0x744c42d6f663b46dd76c196622b6568684d168a4d8133fc5a1862ab76678488d21746dcc688e294e23bb74f49e53964c5470678488d8294fa3b470433b4784d51828ea8de9c74788e04304c7c4ff0f8490a234f9ae679⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank19 : List ProvedWord := [
  checkedHints ⟨19421060795293, 9, 0x43f9f9e91fda2f63e8c0569b1cd4ecfac4360fad3979368e02b4efd26033acec086098f89fe1e0290bbcff207dd9d⟩ (by decide +kernel),
  checkedHints ⟨19575393196603, 15, 0x517300bcd92664990af1fab43bb3ae3b53b25ecfad3b31c8f1ff60ff7abb31ffe67e8753b5e3f3d43fed17b95eca1deaec1b643decf6692e5f054e7daf107daf169e90a0153c369c532a7b6af1214e4643684bfdedabc48569ebcf5fbdd2fb3099f69c8cfb61b7eb7059b0a65a776eb0d851b3e1462930a3447a8eb2cde9410d5211f067a8f09216dad6fdab18f9388e294da3c27ea82fb61b74983d39afb0da38be4fe0f09019997ec9e6bec369f6fd6c363b8b8e4baf26231ed3f4788f5460a3aa37a71d1e23fefa1c9589ba3ba36520cb7ccb921d96602d2f327f13fc3e136d48578d0ec7571dfe7b9⟩ (by decide +kernel),
  checkedHints ⟨19579971077047, 11, 0x14366ada34916ade4f81efb59e9ff9fc976db7abb21ef7b6643c1af23c1bbda7ca2fb49eefbb0f91d19f27db53ef0763436cbccef46c97ba9dac4cf4a0386407ccc19f59da3d476b1d64c3282a7174e359e19da3acd749f83ba398a0ba7c67f4a9469a33d394536adf0af51d0936623a4aa6487ec63065be65c064e849b48c49e05bfc3d66b0a7caceaf5d9d⟩ (by decide +kernel),
  checkedHints ⟨20027529757621, 8, 0xe7666fbc18e556ad0ee3b9868f33467d9a2e76c007ccda16e3a345af35⟩ (by decide +kernel),
  checkedHints ⟨20577279411127, 8, 0x90d497ef27633bb1d8c0e490d1d1233ec44e76c60e007a2685b8b722d7b9⟩ (by decide +kernel),
  checkedHints ⟨20577531069367, 10, 0x243525fbb1de4ec6767bf3b8ecf8cea3dd7d1e77467d8349a27e39d6e2ec9249253e8e1a3fc51233ecf26e0c89e5ec8f649799fe8e531f47448c1c00f44fc73adc4c6b722d7b9⟩ (by decide +kernel),
  checkedHints ⟨20777984039483, 9, 0x13cf984488d8d948978dc497b3567f46d3512236f2da190cec36d3bf8853f25853e731e0e91c1e1c1b1ea5f997a26e3b1fe7677b9⟩ (by decide +kernel),
  checkedHints ⟨20784444475111, 8, 0x3793f49b566a5a225631bdef5825b4f823dc443394c0cff47b8a27e5ad26b4825348f2488932a7129a0b3ba76b19a3c33a25799aa18ca67d23e0e0a4c694ec9ed4f44dc5622d7b9⟩ (by decide +kernel),
  checkedHints ⟨21105634445109, 7, 0x7a73d8614f5a7b5dd81a3a0a003d05b8ec7a6d0d⟩ (by decide +kernel),
  checkedHints ⟨21122697134821, 7, 0x139accef46ca1f24cb93f23f8bb2531f47003fe28d763cd4f9⟩ (by decide +kernel),
  checkedHints ⟨21334200288999, 9, 0x7e7cccb36acfd2f43252751c85448055ba24855880b1bd825b4f823dc7a194c0cff47b8a27e5a58c047f4a746033a2460e007a2405215622d705⟩ (by decide +kernel),
  checkedHints ⟨21334233712359, 8, 0x2363105468c0cf51fa1a9263514fc15d6202c6f6b918f87a70115fa3c47f967a4f29c1d38a8e0ce04304c7c4ff0f015622d705⟩ (by decide +kernel),
  checkedHints ⟨21382770152295, 8, 0x2633211c926c6fa38488a8921b649d3e223be4d12307003d130911b719e6b9⟩ (by decide +kernel),
  checkedHints ⟨21490180889837, 8, 0x8425d97eddaf6dc9bd1f16866784bc746ef2616354784bcb0a970519e9c5c9f4788e1418f801ee1f09d89f3c3afbd⟩ (by decide +kernel),
  checkedHints ⟨21490247474413, 9, 0xb61a5663c5d984af57eddaf62731dce6aeeff60bf66db1631b1e8b093dfbd96f2c746cc8f4297f69f8b42a5c1467a71727d1e23e8a9bef18c993aad214c0a74f8e5c8b30e9d19cba167dc39bdcee9c556e857667c2cfe8ce2a67ce9f29c50c353882cc49e64f0a0c7c00f70fb3f7d16129caf5e1d⟩ (by decide +kernel),
  checkedHints ⟨21490249504487, 9, 0x20fb7629def87ddb6c3b710d9278947ccc733819dab7f1d051925094ec4a2a2cbe1ab70679a79ebb2d7941f223f8e9b1a32774e1f2605bfc7797acaba7ed261d47e1c2918e5fc4f327cf54e645⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank20 : List ProvedWord := [
  checkedHints ⟨21499538545211, 14, 0x4f3cc3319946c9344c25e37106dee6875c741ad4ecfac69e7c34d7517f643df577b3dc76cddfadbd8cef67763be1d93ffcd6a743ae3a47ecd7b06ecfdcd3b5f3d43fed17b71ec2a32b1a25e7bb11a49e7bb169edc4151bcf585d8879eec5a7a53d7ef6ede59f10b5bf6f2c8891ffcce29c453f23e8e89111df2689fdf4793086293145748f8387082c6c4e1a4c12624f03d1309b8ec6876576faf720d7f9⟩ (by decide +kernel),
  checkedHints ⟨21499555256891, 13, 0x871d06adbd8ceec77b3beeb184c6156ab8ee2fd91fb06ecd7b13b47f3d3df9ea1ff68bdcaf6a29b3695f44c5199277144ffffa3d6a767d6163011fd2e64dc8c7a3a8e0ce89063ec9fa5151d13bbe90b5bf74c6219d120bed86c86c6928a6f2779aa7c093e6308f457c1c793086293145748f838f50e1059700c5bc49e0787082c6c4e1a4c12624f03c7aa26e3b1fe5c76faecef0d⟩ (by decide +kernel),
  checkedHints ⟨21504124388279, 8, 0x90990995b7abb06def6c1f6ec6b7f783b9a3151c8559d90b35e4d0ced1c2831f003dc3c85d8aceecec35⟩ (by decide +kernel),
  checkedHints ⟨21563963050537, 14, 0xac66f3cc6631e371ee41b6875c77677c7753b3eb1132bbe6bbc3517f7d5d90f7e7fbd9ecf9ea1ff6c3db8f645f35aa47eea7b06ecd7bec9839d9dd8ef876151958d12f3dd88d24f3dd8b4f6e20a8de7ac2ec6f263cf762d3d29ebf7b76f2cfad1ec417db0d90d86d3bf7d44831994611fd2858d51d13097968891ffcce29c453f23e8e89111df2689fdf4793086293145748f8387082c6c4e1a4c12624f03d1309d8dc6877b9beb2ba0d7f9⟩ (by decide +kernel),
  checkedHints ⟨21593192471789, 8, 0x844dd949fb9ebb5eca9727ac49d56f3feda88decb7963106fb3275bd36d854b828cf4e2e4fa3c470a0c7c00f70f84a0d91539e1d⟩ (by decide +kernel),
  checkedHints ⟨21593326689517, 8, 0xa7182f98ade93505fb36d8e8d991e852fed3f16854b828cf4e2e4fa3c47d14dc9919db93215d99c2831f003dc3f4584af54e679⟩ (by decide +kernel),
  checkedHints ⟨21593328719591, 9, 0x8094f54734fe3a4a335660679a79ea1d446f6597941f223f8e9b1a32774e1f2605bfc7797acaba7ed261d47e1c2918e5fc4f327cf591539⟩ (by decide +kernel),
  checkedHints ⟨21593393798381, 7, 0x1269ba4cd8c2a5c1467a71727d1e2385063e007b87c27633caf5⟩ (by decide +kernel),
  checkedHints ⟨21593427352813, 11, 0x49c62bacbfb49fbb5ef87b2b66adebc797ecdb6bdb257ae3ee3b6e4f4d3d8f04712a93addf7f6c4c022bf4768e152e0a33d38b93e8f11da68219da385063e007b87b4d84fcea722ba83679⟩ (by decide +kernel),
  checkedHints ⟨21608361106669, 10, 0x20917daec5d949fbb5ef87b2698131b33a736d57ae8dccec2519ab3033cd3db55ea237b2c68fc8f2af0fbb6da3b99e0ee9eb7a4d41e9eb7a0053b27d6f49aef6b2ae9fb498751f870a46397f13cc9ebd6454e7dab0d⟩ (by decide +kernel),
  checkedHints ⟨21609078195943, 9, 0x1213054721512fa35880b1bdef5825b4f823dc7a194c0cff47b8a27e5a58c047f4a746033a2460e007a2405215622d5b9⟩ (by decide +kernel),
  checkedHints ⟨21672465564599, 6, 0x1714f62c3772c269c06c2831f003dc3f627cab5⟩ (by decide +kernel),
  checkedHints ⟨21672517487207, 8, 0x99546ffde2fbcebbde9cf9347f141406f658707d1d0589d9b185063e007b87a0bf14e4e7645⟩ (by decide +kernel),
  checkedHints ⟨22487113597879, 11, 0x112a75cc721bda4fdd6f663b471d6f8cced7abd697d9f6f57b075d1f68993549e8b6af243567ee67b1327eba954e7773beedb327453556981a476ca06c691f07d147168e9342bb3383c38363d4bf32fd1412bc90d8e57ac1f679⟩ (by decide +kernel),
  checkedHints ⟨22497791723323, 12, 0x729b9f078c777ce3fd6456e4cae76e97d8a66071feb437a6c8be4605eee83d882b9efd29d914c41d38ff5a1bd364532be57fa71466c79d737ba1db7580a5cbdcce8f29c156f0573dfb155a7eca7614a644352be0e83d943497b4fe9278da7f0708f9d4f06fcde83d83c38363d4bf32fcea71915b9febd3705⟩ (by decide +kernel),
  checkedHints ⟨22499730084711, 11, 0x80873c94dce59bc23e534cadcf6abdfaf619fe6ecfd531dd6f75db068a0915eacfbcebfadd14d55a60691db281b1a47c1f45d5f67d1f168f13dee774e743aadd0aecce4a56d1d25791f83ca73a70389b539e460c5bc49e64f078706c7a97e65f9bdf4504c2ef759e6b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank21 : List ProvedWord := [
  checkedHints ⟨22736507112349, 10, 0x1999eccd18c2dfb2f8f89e0e0078269b7f903eecef73bcf35⟩ (by decide +kernel),
  checkedHints ⟨22787297971099, 9, 0x111c86f7bc60131c873d57677c3b04656304bb21bdf56c85d53f69369a7139dc75821c92023b4d056494c51df33219da383c38363d4bf32f69a71de679ee6b9⟩ (by decide +kernel),
  checkedHints ⟨22925743623837, 9, 0x29b982bbb96f74dd86f61b1b12332e003856ecbfa97f13fc3dda9d58e7b9⟩ (by decide +kernel),
  checkedHints ⟨22967076946615, 8, 0x225cd2c71ce8d92f7a462f37158de9c463e8f11c086098f89fe1e431cff2dd5b9⟩ (by decide +kernel),
  checkedHints ⟨23008438420023, 9, 0x1043a73bc6dc75b8a6615d97dfd90c6393d67a4990ced3a02c9ed4f003da758521d76bbcb75⟩ (by decide +kernel),
  checkedHints ⟨23010315410589, 9, 0x1d9e61c34ebbe6d854711b0a0c7c00f70f78f7373b8d63abb5⟩ (by decide +kernel),
  checkedHints ⟨23010316131565, 9, 0x1106ecbf6ed7b61d9726853199de5b97db93215d99c4558f7333b039d9df0ec6772532a959fe8e229160633dd3964ea385063e007b8788ab1ee4b9e1d⟩ (by decide +kernel),
  checkedHints ⟨23010318290157, 7, 0x8c65a7c347003da6ac4b9ee679⟩ (by decide +kernel),
  checkedHints ⟨23010349161709, 9, 0x8389973c3a1cecec677c3b2eb1f7d726853199de5b97db93215d99c4558ccee4a6552b3fd1c4522c0c67ba72c9d470a0c7c00f70f115625cf0ebd5⟩ (by decide +kernel),
  checkedHints ⟨23150098126533, 6, 0x5466f2aedddcf60fb407646ea8c5637a71d1e23810c131f13fc3d62a3705⟩ (by decide +kernel),
  checkedHints ⟨23276062377783, 7, 0x204f97f47737ba1dd9550c7182a9e8e544f7e1f13c1c00f04c4ee353e5b9⟩ (by decide +kernel),
  checkedHints ⟨23284115441207, 7, 0xb1b87dfaaa617c57e77f6a766353e70fae54635a9d8f89e0e0078271a9f3cd5b9⟩ (by decide +kernel),
  checkedHints ⟨23288058287847, 6, 0x1e1312cc44785604304c7c4ff0f21e1705⟩ (by decide +kernel),
  checkedHints ⟨23680600900505, 9, 0x15d53ff7d5b7abb15ec1b60e338eced493de567603603d39a3801e429c7791e7b9d9d⟩ (by decide +kernel),
  checkedHints ⟨23681674644375, 8, 0x270d06dc76f7b61c603d39a3801e429b5de7b9d9d⟩ (by decide +kernel),
  checkedHints ⟨23687056661741, 9, 0x10765fb76bd8b19e3a367d6363c4b0ac2e9c615ea3909d4711e1585063e007b8790bc4b9e1d7aafbd⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank22 : List ProvedWord := [
  checkedHints ⟨23689270729965, 10, 0x40e767633bc9df0ec8878948b143a639a7298d9f9a7d1612bd4f7ede58f468c7b1308ce74f559b918aadd0aeccf095eba364d5ddfecdb6751c474df70af0b3fa338a99f3a7ca71430d4e20b3127993c2831f003dc3ecfdc857a9729cbd5⟩ (by decide +kernel),
  checkedHints ⟨23696438069909, 9, 0x20c8cf261cd8ed18c1e9cd1c00f21779e1bbd4eadd5⟩ (by decide +kernel),
  checkedHints ⟨23698579786653, 7, 0x47cf53b517b07c4f07003c13fcef3b3a07d⟩ (by decide +kernel),
  checkedHints ⟨23698586078107, 9, 0x23e4c324c23b5b479de7b9d9d056379eaec1b71dbd9ecde56760368c63e66a6386768e55ccfbd18b7a007c6f7217791e77af7271⟩ (by decide +kernel),
  checkedHints ⟨23743358567723, 6, 0x84e6179b8ac6f4e231f4788e33a0218263e27f878ce9080d⟩ (by decide +kernel),
  checkedHints ⟨23784478870045, 8, 0x5db306498271a9f5b24cf89e0e0078271aff3b3a7548fd⟩ (by decide +kernel),
  checkedHints ⟨23789847839287, 7, 0x71a66f3a367d7a4719375fa73bc6d86c7839d1950b3e8de801ebdb82779fe5b9⟩ (by decide +kernel),
  checkedHints ⟨23791457666871, 7, 0x46c98667c6ba3ba3620ae7dece760218263e27f87c4ee35fe5b9⟩ (by decide +kernel),
  checkedHints ⟨23792349945069, 12, 0xe5661bbd37fec8d0e767633bc9d923597efe7b094ccf9e4f4584af581bbbd3dfb11b7963d1a31ec4c2339d3d566e462ab742bb33c257ab2fd96fef46d08cade935ddfecdb767e610c1fa0cb3c8e420b2790c1fac7eeefb3a8e23a6fb857859fd19c54cf9d3e538a186a71059893cc9e1418f801ee1f67ee43f3abd6069729cbd5⟩ (by decide +kernel),
  checkedHints ⟨23792351976685, 13, 0x1429ac4c72321c1e935ddfecdb6cc7559b31f8ebdfec5ffb10a622f16a6fb30a6cce7bf6f468c7b1308ce74f559b918aadd0aecce2290cf55ea1d597ecb7f7a37e398da687f7e7b30b3c4af1d3128966134e0ce433d707bbbd81a7bf6b5d88db326ddef2f537df0fb9e9874d8fd2455ed21a6d976e4762f5061c1fa0c5bf77abd72aa77be1f76db0edb9798435bdf9df89b68fe7797a5e4fe76b7a424d777fb36dd9f98219eb07e99660cb3c8f3d4840b27cf52183f58fdddf6f07e3b3db188c54711fa3f2f537d9b1a32774e1f2605bfc762ffde167f4671533e74f94e2861a9c416624f32785063e007b87d9fbcf521f9d5eb22c0d4e4b9⟩ (by decide +kernel),
  checkedHints ⟨23807384362221, 9, 0x2429964d7adb5d1b99d8c4a25984d383390e0f56bb11b1a3f23cabc3eedb6fa326a82cc424d77b4623151c47e8e1418f801ee1e42bd6454e4b9⟩ (by decide +kernel),
  checkedHints ⟨23808101459255, 8, 0x2299b9517ff70db664ff949fd39d94ef1b60194f891f070e1058d89c349824c49e07827f9de5b9⟩ (by decide +kernel),
  checkedHints ⟨23812044296871, 7, 0x11b26dee666721d6b33b53b05b75b75547efab18b6cd599ec58c44709d857552cfa8fdd6d810c131f13fc3c27487859ed⟩ (by decide +kernel),
  checkedHints ⟨23813744888473, 9, 0x8a931e4642ef27101b1871d725c53f2c600790a71de479ee41af35⟩ (by decide +kernel),
  checkedHints ⟨23818031467421, 9, 0x2276a2f647f7733de0e7ee664b1825a767c4f07003c1242ef3fcf73b3a07d⟩ (by decide +kernel),
  checkedHints ⟨23818031498013, 9, 0xc71dccd5b457b06d9a4f2b346304873b3b6eda3194933e2783801e0921779fe5c77b9d9d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank23 : List ProvedWord := [
  checkedHints ⟨23818039856023, 8, 0xdccd9260e75ffdf0ed2c602c9ed4f003da7485de7b9d9d⟩ (by decide +kernel),
  checkedHints ⟨23818119748845, 10, 0x8b26ffdf0e767633be1d8a642be9a784af53dfb11b7964598deea51e31aab7adec266a9b6d0a609167f8b537d916f468c7b1308ce74e0e9ecfd449a326116755bb25c2a9d0337bbd56e85766784af5849858c631893eb7a43354db6751c474df70af0b3fa338a99f3a7ca71430d4e20b3127993c2831f003dc3ecfdc857a9729cbd5⟩ (by decide +kernel),
  checkedHints ⟨23819105209239, 8, 0xa48da7b17c396def877733258c12d3b3e2783801e0921779fe7b9d9d⟩ (by decide +kernel),
  checkedHints ⟨23819105209243, 9, 0x834d0e63aecedb7be1d802639a9d9f5a927bcacec06e92696304b4ecf89e0e00782485de479fe7677b9⟩ (by decide +kernel),
  checkedHints ⟨23833068078007, 12, 0x25ddd9f042613ee356eae5487bcee60d30346d3bbcb956eac2d55d1db75950c052ec2b4ec7200f3c6ad3a1c90ed8ec677dd60d66c9ec7242b4f61b1a57a42842e4f71aab6f5760db0d8d66b4e9ceca771d7bd64354f968f98e19d86dd4699167d91c033cd390a1ffd59d95316f864d8bfa7e19df7f608c6d1e19da7586c053191d070164f6a78dfd7dfd804b754b994a98fc8f99de46ac695b8d6e1418f801ee1eeced3a4280b8d4875badd5⟩ (by decide +kernel),
  checkedHints ⟨23833871254421, 8, 0x1de98d1b9586de8ecf8ff8eab31f13c1c00f04ef5fe48fdde5b9⟩ (by decide +kernel),
  checkedHints ⟨23833871256339, 9, 0x798f27d55b1ace1b7dc6c741395ff1e3b894df07c4f07003c131d7f9de479ee5b9⟩ (by decide +kernel),
  checkedHints ⟨23833871265075, 8, 0x1de31bcacec06c3e2783801e09fe7791e7b979d⟩ (by decide +kernel),
  checkedHints ⟨23880679558507, 6, 0x8b93648b3eb1048cef8ed88c363c1c747048f53e2783c5fec0078f504ac4f9⟩ (by decide +kernel),
  checkedHints ⟨23880730220263, 7, 0xbe4f68c98e8fd111f5ac2b2c984312cd2380b27b53e8fd0218263e27f87eb521a1d⟩ (by decide +kernel),
  checkedHints ⟨23880746993383, 7, 0x207ac2b22c4b30b27d1fbadb0218263e27f878f558c35⟩ (by decide +kernel),
  checkedHints ⟨23880797263591, 5, 0x458c5e6e2b1bd388c7d1e2384ed54b3ea3f75b604304c7c4ff0f09d21⟩ (by decide +kernel),
  checkedHints ⟨23880797324215, 9, 0xeb4dc273da09372ba7fdc56f37b1b26dee666721d6b33b53b05b75b75547efab18b6cd599ec58c44709d857552cfa8fdd6d810c131f13fc3c27487859ed86b07d⟩ (by decide +kernel),
  checkedHints ⟨23882280032439, 7, 0x762647737ab75647ad3b731c4cc00790f0b755eaab5⟩ (by decide +kernel),
  checkedHints ⟨23882464365463, 5, 0xbe8d9f0e7876963003c85de7b9⟩ (by decide +kernel),
  checkedHints ⟨23882514635659, 9, 0x10b9cb7c3e439eabb3be1d808724808ed3415f24dac6d1df26d34347003da6c24e27ccf3dc9d5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank24 : List ProvedWord := [
  checkedHints ⟨23882815854775, 8, 0x66784f891ec8d69d8c3a84cbdcdd7e65af7e1bf0007c2606f0bfd55add5⟩ (by decide +kernel),
  checkedHints ⟨23883051194830, 7, 0x5d88afa219a6c0be3b3ebe49ed1865149191e26b4d2f26447e8e1a3801ed3626c0a5ca35⟩ (by decide +kernel),
  checkedHints ⟨23883051194842, 6, 0x503251b4d98bc93da30ca292323c4d69a7104392458da682b2f26447e8e1a3801ed36269c605⟩ (by decide +kernel),
  checkedHints ⟨23883088518022, 10, 0x4cdcfc6ab5a9ab5f36d49fb36df0d84b1bb2ad6120db5db7edf56c331d16f14c5935a7f1ab106d69db0d8f1ab1451f8daab9bd8376cc9d4d85713b1bdcce9c215d99ea76849b311d2553243f631832df32e0327424da4624f02dfe1fe356353aad67999d⟩ (by decide +kernel),
  checkedHints ⟨24305431066807, 11, 0x40db5397ea106c63f89b6bf5d8cd559fb66ddf76d86a487e769aeea31f51918d975397e7e27330e67b17e6bbbf2ce7497c6c71ffe977633bbb2f6727a9f1adce6bf3b121765fb6d0c1f9706739d825ca7ee2e0ca73a73e529f04a6d5bcd3833b2efc747decb0867f8a3b9fc59b4bbb6438ee620aff97f8bf273be86332e063f64e19c8768c352f2166d2eec0c9870645788fd1c8b0e10091f538353f52f03fe2fcb2ea73d5785⟩ (by decide +kernel),
  checkedHints ⟨24316897841626, 12, 0x8f9fb33b0897667b427b6bd92fec37b7ed83119e6b654564298e4d69d67642ee5fe2d214cb4ff151f68b621b4b9a7f8b474b33f83fc5b28c3da31b4eb378b4b4a53ecce149b24d99d66fc5137107fd99d85a4416691cf36494564d24492bfd1f12b430c386568ce8fb4eb36f33063432651b47a8e00a686768eb37e209149111c62a2b531cd350f128a93223f4759a093a3268c52e30748e0ac0ba7c671857a8e1418f801ee1eb3513f1b8b0ecf682ed75⟩ (by decide +kernel),
  checkedHints ⟨24406573937006, 12, 0x10317413b55d9f1e98ee7afbbb2253fdf2e984551eff74fb7e3ef27b5e662bf565a2b3024bab968b1356371f53b6131853b28f21e56eb1b8a269a873b3b028c6282b0195727719a45470f20cff47b8e254773074768fb4e088fd1ee222a24bad430093d122298fbdadd36cd29aa385a71151372c0633dd3964ea3a240474561418f801ee1e091153a97558e2eeaed75⟩ (by decide +kernel),
  checkedHints ⟨24408423138099, 7, 0x8e4f1a6ec98efab6bc98593f3b604304c7c4ff0fa145af35eed⟩ (by decide +kernel),
  checkedHints ⟨24423480575285, 9, 0x1e9b73e658abe631ba7caf99503c38363d4bf32f6e7053eaa345ad75⟩ (by decide +kernel),
  checkedHints ⟨24442753060411, 8, 0x370d55416aa738d67bd25f0e2b56aab95069a714e4e76e3b0ca368e7169d808e0ac2831f003dc3ce3714e71ad0d⟩ (by decide +kernel),
  checkedHints ⟨24442771412539, 8, 0x119732145d51b11bd96524dc6a36997567d1b7a7a83ec088fd1dc6fcb249e519a482385063e007b879c59748517539⟩ (by decide +kernel),
  checkedHints ⟨24540814226523, 10, 0x162cc651bcfb75adbfbd9f693bbcf33e023fa573353e2c6e9398984748ea2a2b92cc629de4f19f129f188fd5387a70623d2bb56f857a8ecaba7ed261d47e1c2918e5fc4f327a8a7115dae579⟩ (by decide +kernel),
  checkedHints ⟨24616880505271, 9, 0x475998d9cf27d43919de4ec139308e8ac1e1c1b1ea5f9978267921bababc8b5⟩ (by decide +kernel),
  checkedHints ⟨24627389924069, 8, 0x905352d1d902adf67aed48637b1dafcb14376692695e801fb3d76a422d4b9⟩ (by decide +kernel),
  checkedHints ⟨24627558631211, 8, 0x26d2382fde97f4d2ffb5f8594f6ebfc2414888b14c8b71f995223a1adc6657ca856cb5372b43b8ad8da308e8ac1e1c1b1ea5f9979c6456e705b1d⟩ (by decide +kernel),
  checkedHints ⟨24627573818663, 6, 0x8a67e54f2a6542b62c4a778db6d1969c747b8868e007dc5622d705⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank25 : List ProvedWord := [
  checkedHints ⟨24629698258283, 7, 0x279519555ec2b60518721d7676272611d1583c38363d4bf32f048755e705⟩ (by decide +kernel),
  checkedHints ⟨24681455841646, 10, 0x462e8f76e21fbe2e38ba09764c775db14cac5335dc0515bf1fdcb411804dc5f90e767765983b50fec68f28c433c925a77e427772cc638143b50feca53524363c1c6285919f52474781412fc848e0ac015c352f8143b50fec4a3123e0e323801f02825f958a75c5deed⟩ (by decide +kernel),
  checkedHints ⟨24685595816302, 13, 0x1b5e799355ecdffb3edf8fbd5ecd99bb20da6bfbb5ecc773d62473aaa894ebc7f66bd837770c0593cadee289d5e87233bd9de2f60b1343388a8991d09da76c3a3f4a8ad85354704c8e88d8b293e10dd2691f57da2b13180093f52f03d77ed9574fda4c3a8fc385231cbf89e64f91d0488db8af2dcd75c9d⟩ (by decide +kernel),
  checkedHints ⟨24685599998830, 11, 0x43b20da6bfbb5ecc775db396c4f8148efdc43919decec3a1969e0504c8ea76c5949f086e9348fabed15800af91d77eed26f2324a5460057c8e83c8e801ebbf60f0e0d8f52fccbe4760504dc5796e679⟩ (by decide +kernel),
  checkedHints ⟨24688392674541, 8, 0x1567bfdf777341cdcad55f6ed10c551f13fc7507b078706c7a97e65f3d50fb7d4b9⟩ (by decide +kernel),
  checkedHints ⟨24688466341101, 9, 0x2be9bd5c6ecbd3589af457ec57b0a5fcdf41bedaf5bc5eefa6459b93457d11fe5810c131f13fc3d637d66752af35a5d⟩ (by decide +kernel),
  checkedHints ⟨24696270251307, 8, 0x14476460550e739c5edd33f2a61e722d2fb311f4df2a6542b6139308e8ac1e1c1b1ea5f99782645b1dc1579⟩ (by decide +kernel),
  checkedHints ⟨24696284906773, 7, 0x865432be542b6034704c51801e09b8af22d705⟩ (by decide +kernel),
  checkedHints ⟨24696284914759, 7, 0x122ccb8f9530f3f2a6542b6e3e6da31d1c1314600782563715e705⟩ (by decide +kernel),
  checkedHints ⟨24696287004519, 6, 0x54930e6c7688d8799950aded18e8e098a3003c12b1c1579⟩ (by decide +kernel),
  checkedHints ⟨24696551246707, 6, 0x2d89bb263beada067a34487363b011d1585063e007b8782579eed⟩ (by decide +kernel),
  checkedHints ⟨24696551254387, 6, 0x578ff3c8fbb263beada4b30e717b011d1585063e007b8782579eed⟩ (by decide +kernel),
  checkedHints ⟨24698216469351, 11, 0xab2f7fe526332e7697943afc17d5f886bc955b9ed57b33fcef7e602739764c775db046118f32795b8cadfb7ea27390e6c76174e090b1858ef7ee0915eacfbfad939308fabed1586241518cb7f0e286ba37538693362662de24fd4bf32f04e72bccf35c8b5⟩ (by decide +kernel),
  checkedHints ⟨24698216998251, 10, 0x55c601ccf382b739cecef17b33961d98ee7ac08d35ec1bb00470a8fa3a2460e007a24843a8f2dce0b5d579⟩ (by decide +kernel),
  checkedHints ⟨24698224759149, 11, 0x11b474faafb3cd73a364bdfb6e79effbee47d3e6654aadcf6abdfd4fb26ec98eebb6319c5d3b6fa018b7816f1630b1defddb7d15eacfbfad8265e528265ee284cbd25b230a972c9a339d3958c193a3b99c4c049f64f6a7b1fa189054632dfc38a1ae8dd4e1a4cd8998b7893f52fccbdb7dce679ae4b9⟩ (by decide +kernel),
  checkedHints ⟨24698350626155, 9, 0x2031a1ce0b9cecef17b0255df1575d90eac3b31d9b1a98caa99555ec2c79c88ed46c4e4c23a2b078706c7a97e65e090ea3ce0b5d579⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank26 : List ProvedWord := [
  checkedHints ⟨24698358482747, 10, 0x21156c77390ded87663b00738a98af47959f61db6d1fcf8f3e554f2ac3cd879f952aa65458cda308e8ac1e1c1b1ea5f9979c479c15b9ce4fad75⟩ (by decide +kernel),
  checkedHints ⟨24698358808923, 9, 0x957b02298f263439ce7676fdd94c7cc689ce4476887b13f8a2b298fa3801ff138e723cd755e6b9⟩ (by decide +kernel),
  checkedHints ⟨24762664881381, 8, 0x415bd589b6e18c34758c8f5c53003cdaac6e25ce8d⟩ (by decide +kernel),
  checkedHints ⟨24788715773165, 11, 0x1b699063c321e1daabedde8ecd7b00fd7ff7d121d7c85d97eddaf610a7c5adc9999c85e21d746fa1858d51c856bb7960a38049e427db6db188c54711fa385063e007b8790875d8973c3a0dafbd⟩ (by decide +kernel),
  checkedHints ⟨24788731501805, 11, 0xba7ccb6a554ebb55ed37bc6ec00f8b450e98e69d623727d1f8b5b93333ac5e21d41b746d136d7cbdfa01279f6ac56bb0ed8253cd2051d47c4a088fd1de2174e30af51c2831f003dc3de2b1b6beda5ce0afbd⟩ (by decide +kernel),
  checkedHints ⟨24788782357741, 12, 0x80d8f45215eb93a0da7bf6b5decb79691310a7c5a9bede8d18f626119ce9eab3723155ba15d99c843afb682fde8dfd100de8cd73a3fff5cd557b237f922922cd5ddfecdb63a4cb3f7213edb6d876c623151c47e8e9bef0b3fa338a99f3a7ca71430d4e20b3127993c2831f003dc3ecfdc86455ebeda5cbef539⟩ (by decide +kernel),
  checkedHints ⟨24788782877933, 11, 0x17f7371a41a8f7c7deaf743d8389a7322836dcee37b71da4723f557477edd9af610a7c5adc9999c85e21d746c6c642b5decb7962e2ef930127909f6876c623151c47e8e1418f801ee1e4322a725c836c72fbd⟩ (by decide +kernel),
  checkedHints ⟨24797023963801, 8, 0x824b312cd69ca6267ea3dc4e20d1ce2003ce3711e4ea8357ed⟩ (by decide +kernel),
  checkedHints ⟨24797292399511, 9, 0x102e2ada0db8edf8368a97d0ce1a3b4e80b27b53c00f69db8ece9d5de7b9⟩ (by decide +kernel),
  checkedHints ⟨24829589850525, 6, 0x4d8cb2cc25be75791cf57640f0e0d8f52fccbe7af55d5d⟩ (by decide +kernel),
  checkedHints ⟨24831381938393, 6, 0x1fad87317d9f3096710ebf058d51ce2f2f28c08e8ac2831f003dc3ce3b17ed⟩ (by decide +kernel),
  checkedHints ⟨24845594001565, 7, 0x8a498734db8dbb3b7eec6774b7b24a7d1c347f8d368a63e8e007fc69b6e2757b9⟩ (by decide +kernel),
  checkedHints ⟨24847114587763, 7, 0x9e9345d7e546c7ac5d1b52f45d51edfac04304c7c4ff0f45d01bb1⟩ (by decide +kernel),
  checkedHints ⟨24847114634983, 7, 0x2363195bac467695b111c8b0218263e27f87ac5eaa4d⟩ (by decide +kernel),
  checkedHints ⟨24861448342165, 8, 0x172312cdf7cc3bf3c9f4ca81a38efd91e9d5188c00f7df4da9d5b8bf68b5⟩ (by decide +kernel),
  checkedHints ⟨24861716908955, 8, 0x81e277138acec1a39c40079c6e23c9d5d9d7ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank27 : List ProvedWord := [
  checkedHints ⟨24863714945207, 7, 0x8d79ec4c1f31adf88fd1c727993349ab18d6e007bb3fc45aa4d79d⟩ (by decide +kernel),
  checkedHints ⟨24865743440347, 9, 0x20d55df0789dc4b7d38f576b3b84983470d1e852526b27801f42dc4e31d47955d7ed⟩ (by decide +kernel),
  checkedHints ⟨24865995099029, 9, 0x843181a3c33f476498ba77d19a3c33fc4563f8bb2531f47003fe21bb713abdc8b5⟩ (by decide +kernel),
  checkedHints ⟨24865995099035, 11, 0x23a18738dbb3be1dd8efbac369fe59a19c5dba1d9294cf86e9c6e2b3b218c0d1e19fa3b24c5d3be8cd1e19fe2710ac7f1764a63e8e007fc4374e3711e486bf6c75⟩ (by decide +kernel),
  checkedHints ⟨24865995099549, 9, 0x71b30e29be6fcbd48e800fe5ec77391d76437b0a324a7d1f97a1a3868f23bf1563298fa3f2f400f003e477e37161a437b9⟩ (by decide +kernel),
  checkedHints ⟨24865995099805, 7, 0x6e191dcdd90dec929f470d1fe2531f47003fe37161a757b9⟩ (by decide +kernel),
  checkedHints ⟨24889627640503, 7, 0x41c68aea7e28e85456e93fa3f1d003e85048b5ee5b9⟩ (by decide +kernel),
  checkedHints ⟨24891861572845, 9, 0x2036ad77b2c46de58429f16b726667210ebeda0bf7a36b135e9b68c424d4db63118a8e23f470a0c7c00f70f215eb22e8d2e539⟩ (by decide +kernel),
  checkedHints ⟨24899053161026, 7, 0x10396deec76f5b063e63c4a459b1808fe959936c4ee9d51c12b1da32a959fe8e0922c4a3123e0e1418f801ee1e0958ec7b9⟩ (by decide +kernel),
  checkedHints ⟨24899086846070, 10, 0x525d266a5ba7b9dc88ff554a645ad57674e330572fdcac36efb6cacd3976f36c6e21cb6f633b0259e5189a706704eefb71d96163011fa7515801fdbec2831f003dc3fa74129d539ee5b9⟩ (by decide +kernel),
  checkedHints ⟨24906603103975, 10, 0x2112643dcc355aede5ecb3eae4ec67763b368caa567fa3827ea916030ec9f957ebbfad808e8ac2831f003dc3c1322ac5b9ee539⟩ (by decide +kernel),
  checkedHints ⟨24906606249703, 6, 0x26d18e8e098a3003c12b1ee5b9⟩ (by decide +kernel),
  checkedHints ⟨24906636471888, 9, 0x14e31b10e6c76f5b6094fe33e5f6ca55333e85704a73cbdd14de944b3ca3134e0ce09d96251891f070a0c7c00f70f04a73ed7b939d⟩ (by decide +kernel),
  checkedHints ⟨24906895989997, 9, 0x8898269c857aad76237b2eb79842bd6f7e7e4643956db6fa326a82cc424d77b4623151c47e8e1418f801ee1e42bd6454e4b9⟩ (by decide +kernel),
  checkedHints ⟨24907710205660, 9, 0x17aa73fa460c685308cf1467c9a15d99d3999dd14de944b3ca3134e0ce09d96251891f070a0c7c00f70f04a73ed7b939d⟩ (by decide +kernel),
  checkedHints ⟨24907710213740, 10, 0x2f698a49825629ce8df2f6a29bd28967946269c19c1243b2f68caa567fa38248b128c48f8385063e007b87825629cfb5ee48fd⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank28 : List ProvedWord := [
  checkedHints ⟨24946125117623, 10, 0x4928d6feb505d132603dee7f71bf62e4c07bb3ffb003df5a82ebb293f75bd8167098d19f6282cbd64c2339d3f8e8049fe3a7d18168b4b9a5998b7893f37b8233f8e9e3a751b89f9bdd7adcfee37ecda4133892bf4766f42df929f47d6a01278093fc77b898049f9bdf5afc667b114c528099fb2f391cbef5d4f964e23f4724a6447e8fad4232774e54e0049e0780b27b53fc77349dd1bc7400fcdefad7e2bd417679⟩ (by decide +kernel),
  checkedHints ⟨24950092990939, 5, 0x8e268925fb4add31c51801e09a17b9⟩ (by decide +kernel),
  checkedHints ⟨24964646528363, 8, 0x21d4bfdf06d1847456d46007c4d38875aea3c9f5⟩ (by decide +kernel),
  checkedHints ⟨24966766136551, 9, 0x43d5f6d5aed46f65a44fdb4677dd662f29f64358e55faef17ded1954acff4704916023a2b0a0c7c00f70f04ac645beaf5539⟩ (by decide +kernel),
  checkedHints ⟨24966769281221, 9, 0xcccc0cb344873fc92fdbd6cda31d1c133d51460078267aac7f9ee5875b9⟩ (by decide +kernel),
  checkedHints ⟨24966769281499, 4, 0x22273b714600782685⟩ (by decide +kernel),
  checkedHints ⟨24966769281949, 6, 0x9f138a3003c133d7f961d⟩ (by decide +kernel),
  checkedHints ⟨24967028805277, 6, 0x27918b1f2f73b60f0e0d8f52fccbe7aeaebd5⟩ (by decide +kernel),
  checkedHints ⟨24968816730343, 8, 0x1015987333f633b6ed8898dfb5976930259a4708e55ccfbd18b7a007c6f74490e2e81f5b9⟩ (by decide +kernel),
  checkedHints ⟨24968816730349, 8, 0xbf330898dfb5976930259a4708e55ccfbd18b7a007c6f74490ff38ba07d⟩ (by decide +kernel),
  checkedHints ⟨24968822524569, 9, 0x1b860b7cc53133f51cb7db89c40fc63f393a15a762526b27801f429c6e23cf35d9d7ed⟩ (by decide +kernel),
  checkedHints ⟨24968822655451, 9, 0x43942f8798ea437677dd6c298b7cc53133f51cb7db89c5e7d1a4d5b7cff607e31f9c9d0ad3b1293593c00fa14e3718ea3c90d7ed⟩ (by decide +kernel),
  checkedHints ⟨24968822655895, 7, 0x942630c949ac9e007d0b71ee45af35⟩ (by decide +kernel),
  checkedHints ⟨25084603411918, 5, 0x1b49bc8c929518015f23a0e0f0e0d8f52fccbe05⟩ (by decide +kernel),
  checkedHints ⟨25088831262149, 8, 0x11f26757db7c77edb0a6dd1a2db2dcc0f0e0d8f52fccbe9b746c72434b9⟩ (by decide +kernel),
  checkedHints ⟨25088831269339, 9, 0x69b3a878c6319ea27d1847f4b10c30af51ce34dba3ec5499c6d7707bddf61c6b7bb5eca1a4bda7f493c6d3f83847078706c7a97e65e71a6d01a3c90d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank29 : List ProvedWord := [
  checkedHints ⟨25088831270347, 7, 0x1a6cc229fa5d89828ea39c69b546c38d6f76bd943497b4fe9278da7f0708e0f0e0d8f52fccbce34da3c90d⟩ (by decide +kernel),
  checkedHints ⟨25088831270350, 7, 0x11b1da4de46494a8c00af91d07078706c7a97e65f02d3690d⟩ (by decide +kernel),
  checkedHints ⟨25089734554647, 7, 0x1268cea3e8ff2c2831f003dc3c8762bcf75⟩ (by decide +kernel),
  checkedHints ⟨25090269329563, 11, 0x1051884dab6f7b3bc5ed7ac1f138ec4da9ced97beed85c99b6ec527bcbf683b66d934616354709a712179610ce79b146751f474484df9649394604709a8ad8598314c4afaced1c2831f003dc3c269c487626d7797ed⟩ (by decide +kernel),
  checkedHints ⟨25090302621851, 10, 0x1e99a18c47af2cfee88fb8638a3925159f94b93210ee9ac6d1c629b472165d38f4dd884ece860b1aa39c48447bdd5e5829eff743cf7fbaabd11f654b15f389ced97b149011c628c462a388fd1d139460474561418f801ee1e7121eebd3762ad579⟩ (by decide +kernel),
  checkedHints ⟨25090407141021, 8, 0x4536e36ecedfbb5eb0d8cda96f74dd86f6e63b8a4f6494fa3868ff1298fa3801ff1b89b576a757b9⟩ (by decide +kernel),
  checkedHints ⟨25090570001803, 10, 0x2f3cce1d24c1940c688f894340cf9c5dbaa365d19e6c928ac629d53c94c8f58d628524afbd386538a654e0ba72a71c1895e19da39c5e27a5456ba3783033d4738a8db99a9f163749cc4c23a47456caba7ed261d47e1c2918e5fc4f3279c5e2ad4869f5⟩ (by decide +kernel),
  checkedHints ⟨25090570004761, 13, 0x10151f4bac257cedd52d02a3fe5d13edd0ef25be0315c415ff2ebddd12f13ad06d3ea6d4e77ddb3c4ecb323e7fdd55ef8fb11f7d3b524c1940c688f894340cf9c5dba4928ae18e18f2198a70ced1ce2f1f6de5fb09d85c99b6bc48fb63ed076cdb38344837647ee2b6544047f4a8ac174f8947262a9c1a576adf0af51ce2e66a7c58dd2731308e91d15b2ae9fb498751f870a46397f13cc9e7178fb69b556a7d71b639⟩ (by decide +kernel),
  checkedHints ⟨25090570008731, 11, 0x438ca49832818d11f1286819f38bb7492515c31c31e43314e19da39c5e3d342760e2feeaaf447df8fb2a2023fa54560ba7c4a393154e0d2bb56f857a8e7173353e2c6e9398984748e8ad9574fda4c3a8fc385231cbf89e64f38bc7a6ab5ae579⟩ (by decide +kernel),
  checkedHints ⟨25090570008971, 11, 0x21c59a24a1bc55ae36f8f7c77fd73ddbcf31898134aa9d769bdd75e377493065031a23e250d033e7176e924a2b863863c86629c33b4738bc4276544047f4a8ac174f8947262a9c1a576adf0af51ce2e66a7c58dd2731308e91d15b2ae9fb498751f870a46397f13cc9e7178ab521a7d4b9⟩ (by decide +kernel),
  checkedHints ⟨25152325687015, 11, 0x414624b357fe8cadfa7485d7646cf5b5fda56c4ed09f627fd83ff6ddda94dd39ac547bddf6fd6029cbb6223c8d27fec8b0618529b16f12782fecbb7659b1677bd1aca7d7bd13f4086098f89fe1fd3b235620367abaebd5⟩ (by decide +kernel),
  checkedHints ⟨25154444866981, 11, 0x4a69958c024f89d415f9a1563cbf733da4731a1969c74709b42c4ebf24ffd82fcdcc6cfd0a0bfb31f74db4c9868e8ffd800f41426d0b13afcac57a9f5⟩ (by decide +kernel),
  checkedHints ⟨25156456880311, 9, 0x141fb0158c24fadebc667b151c46c2831f003dc3de2bd706f35d5d⟩ (by decide +kernel),
  checkedHints ⟨25158621402343, 9, 0x10dde836ad76236f2c4b6c2f76dbfa3188c54711fa385063e007b879080d0ebedbb1d5d⟩ (by decide +kernel),
  checkedHints ⟨25158628742887, 10, 0x9959e8fa236056795b82b3656eb178aaedafec67695b04b3c4a8a378ac4ba358bc60fd51ef77d934851e251293033d475888d9d10c3d241d38c5010ca9fa8a9f5248a6447da70a7424d988e92a9921fb18c196f9970193a126d23127816ff0f58bc406e36bd5⟩ (by decide +kernel),
  checkedHints ⟨25158637065959, 9, 0x2019803422f2f507b9ed8b939a43c833fd1f128223f471140c67ba72c9d470a0c7c00f70f1156203685c6d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank30 : List ProvedWord := [
  checkedHints ⟨25158637130983, 9, 0x8743151d63bbd11bba30447e8e1418f801ee1eb101af1c6d06dd5d⟩ (by decide +kernel),
  checkedHints ⟨25158637131379, 8, 0x3c530aa9d769bde376ac98e2f14b3e5f1c5e307ea8f6151ce223794669208e1418f801ee1e717880d55deed⟩ (by decide +kernel),
  checkedHints ⟨25158637131491, 8, 0x7a7cc44caa9d769bdaaf641faa3deefba630a8e715888d991808e314111fa39c728cd2411c2831f003dc3ce2b17880dc6d⟩ (by decide +kernel),
  checkedHints ⟨25160113216679, 10, 0x1509aaf4e7de4f75dddc30c6b4288d88ed8ae1f50bfdbc6d8f93034bf89f3db0a0c7c00f70fa1779d8ab558f4d⟩ (by decide +kernel),
  checkedHints ⟨25162314502363, 9, 0x101604bf9d6276f23047d5f6164f5df6007e75389086f5397ed⟩ (by decide +kernel),
  checkedHints ⟨25163609894426, 10, 0xbcf98114d89de31c878c72e5a0c66b7c2b478a27790e5b7bd9d88cc467f1eedef5ff6d346edd09d844c4d69a23b79610ce79a451911fa384d89d8c46749c33b4709d849378b9d26ecb8c1d2385063e007b87a25a6fc5398e579d9d⟩ (by decide +kernel),
  checkedHints ⟨25164237373495, 8, 0x4733f239ef873dda33b5eb297a73bdebc6d804bb2edba5e62526b27801f42d2f413dda2d7b9⟩ (by decide +kernel),
  checkedHints ⟨25165306948663, 10, 0x2fe9955c1b3aef0fd93478d77962f8734dadbd8cefbac035ba27fad3765bdbb6d326029fa5056f9e15f3a3151c19d12023a2b0a0c7c00f70f0488dfebddabcf35⟩ (by decide +kernel),
  checkedHints ⟨25166649045661, 12, 0x2002777b8341a3d2982706d9fe8722ba75bb3bc9de64c2abed4ebb4def1bbddf797e1b31a3d8947d18db28a8e55333e85711412abee0de5ec436e55a9f6b5ddb6c3b7cdf0a8e09dde88d8015c2c9f07e876a1fd8946247c1c2831f003dc3c13bbd78e0df6a63bcd7b9⟩ (by decide +kernel),
  checkedHints ⟨25166681806567, 10, 0x432b3d1f45888adda1c9d68cef276e49934851e251293033d475888d9d10c3d241d38c5010ca9fa8a9f5248a6447da70a7424d988e92a9921fb18c196f9970193a126d23127816ff0f58bc70503ebd5⟩ (by decide +kernel),
  checkedHints ⟨25168898034589, 10, 0x8349dc4d0333f5131cd0b836677fd60c329b3d5e473d72ad4fbfaef0760e8d0571d1a0ae67ea267a94ee3ad8a610c047ebfa8ac3841636270d2609312781e1418f801ee1e67e82685c6b22fb5⟩ (by decide +kernel),
  checkedHints ⟨25170871994171, 6, 0x4368c23a2b6a3003e269c43a9f5⟩ (by decide +kernel),
  checkedHints ⟨25172827309159, 7, 0xd0827da59c5753f14742a2b2526b27801f4282562c37b9⟩ (by decide +kernel),
  checkedHints ⟨25174979122413, 7, 0x470057f62b199dfb6c36300cf51d62236552b3fd1c8b0a0c7c00f70f58ec4b9⟩ (by decide +kernel),
  checkedHints ⟨25177186043623, 7, 0x856644990ecb797b46552b3fd1c1245808e8ac2831f003dc3c12b14e579⟩ (by decide +kernel),
  checkedHints ⟨25177189189351, 6, 0x4111d13b463a3826858aea7e28e854564a4d64f003e8504ac7b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank31 : List ProvedWord := [
  checkedHints ⟨25177219467118, 5, 0x3b46552b3fd1c12458946247c1c2831f003dc3c12b1⟩ (by decide +kernel),
  checkedHints ⟨25177420020269, 13, 0xda7e3e2267767f55cb71b410e9b4a0d89f6f77f53fd1f5e59f54e9fabfddbf11171b439b1df758f232aaf1e5d0557da9954def9b773dae8feafd74afbea7ed5e2ecf776edb113429a5260958fd5d1be5ed3931a59f4704bc7eafcb05470486fd11b0865519d38593f2ac36d4fb128c48f8385063e007b87827eabc563ed679c6d7aa7bd⟩ (by decide +kernel),
  checkedHints ⟨25177420475629, 10, 0x42c51b5d3d41f6ddd9efb0567159ec5cb4b0c2b4449ac7dae8fb35988930acf2b721f6bb10e7276063bc947f624333bd1be5ec029f63f2c8b4c4d9f64a32ce62e64db13ba7f4a251aa5c65387c9b4aed5b833d47424d988e92a9921fb18c196f9970193a126d23127816ff0fd8ac7dabd539d⟩ (by decide +kernel),
  checkedHints ⟨25177424402151, 7, 0x6466029cbb6223c8d22f03061849ebda5db0218263e27f87c8d58bd5⟩ (by decide +kernel),
  checkedHints ⟨25177424405805, 9, 0x816ecf94296fef46f97b1c4c2e4c8afd1c44791b3d48b5d1d24f034679ea01a4f18c49ed4fa157b4389f23dd0d810c131f13fc3e7ac8d58fb5e1d⟩ (by decide +kernel),
  checkedHints ⟨25177424409837, 8, 0x10e5b234087dac8d0e7276014e5db111e4691781830c24f5ed2ed810c131f13fc3e46ac7dabd5⟩ (by decide +kernel),
  checkedHints ⟨25177424410341, 8, 0x16a3a691be1cd8ef276014e5db111e4691781830c24f5ed2ed810c131f13fc3e46ac7dabd5⟩ (by decide +kernel),
  checkedHints ⟨25177437701047, 11, 0x40b27d7fb23da966fccdf9744e75917b9aedeed94ef2635e43bc7822097fbac793fabff83328f5fbdf8fbaeecd46e2f37c731915e2382647b4863118a8e23f4704e75008f9d515801f23d85063e007b87e750490e0dd5d5e639⟩ (by decide +kernel),
  checkedHints ⟨25177453366169, 11, 0x126661c92f497eec7793b5eb040c97b1cd0b836677fd742783b23991ed69356db6d25f60e8d057a151253b8eb01323de76c0474561418f801ee1e09a171a8aec8bed7b9⟩ (by decide +kernel),
  checkedHints ⟨25177454412695, 10, 0x19ace84f0763c8edb55b6eb41d1a0af42a2497a53b8ebbacc8b312f4139db91ee28c047bad4571936a32b6db685063e007b8792f41342e3591579⟩ (by decide +kernel),
  checkedHints ⟨25177454414651, 9, 0x72a6589fd68724bf763beeb91cc1d1a0af42a24a771d602647bced808e8ac2831f003dc3c1342e3591579⟩ (by decide +kernel),
  checkedHints ⟨25177474733799, 5, 0x1d898bcdc5637a7118fa3c470218263e27f8790bd5⟩ (by decide +kernel),
  checkedHints ⟨25177487316711, 8, 0x43882b7c85bb439d8d8ef276524f48d4a60ce42dda237b2d618c8d18c62ab26da70a722d0936623a4aa6487ec63065be65c064e849b48c49e05bfc3d62dda9cbd5⟩ (by decide +kernel),
  checkedHints ⟨25177487318247, 10, 0x2e7f90f917d7fa7a83edd7b6eecb303df963524f48d4a60ce43edaf5446f65a1a6e5a1126159e56e430d439c9d8ac6aaab172b0dbf6ec6468c63155936d3853916849b311d2553243f631832df32e0327424da4624f02dfe1eb1beaf553939d⟩ (by decide +kernel),
  checkedHints ⟨25177487318253, 9, 0x450dcff44be8da4232690b61ac51b7a7a83edbbb1cb535988930acf2b721f6bb10e7276066758a73a3733b524f48d4a60ce42237b2c6468c63155936d3853916849b311d2553243f631832df32e0327424da4624f02dfe1eb14e7dabd539d⟩ (by decide +kernel),
  checkedHints ⟨25177487836087, 8, 0xc8e60e8d05704cf529dc75c966251891f070a0c7c00f70f04d0b8d645⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank32 : List ProvedWord := [
  checkedHints ⟨25177487837459, 8, 0x323983a3415c134294ee3ac1a3c1c0991ef3b6251891f070a0c7c00f70f04d0b8d645⟩ (by decide +kernel),
  checkedHints ⟨25177487838109, 9, 0x33d30c536cbe36ca7685308cf1467c9a15d99e39a1706ccee473074682b8267a94ee3ae4b3128c48f8385063e007b8782685c6b22fb5⟩ (by decide +kernel),
  checkedHints ⟨25179252806503, 11, 0x262ebfdffab1bddceca77ddbfedf6fcc18dce439b1daf5dc4c991adf04bb24bfb31d8bdfa5a4c24f002df4d626c36acfbfadbe664e4c23d35d5f68ac3b2e08afd1f6b6424c88fd1e9a80127b53f6b61c20b1b138693049893c0fa6b134139ccf3dc8b5⟩ (by decide +kernel),
  checkedHints ⟨25179253335403, 8, 0x9e18a6389bb57621c875d9da2d5f7dc18cb32de8b025fdab13b3e72cf96f460fb54007ed544908751e579⟩ (by decide +kernel),
  checkedHints ⟨25179269437159, 8, 0x40a3a6a1ce4eec76163a6a0ac747dad888f4d40fd06c783d357ccc747a6a09a143e2783d35a142c9fb5b2526b27d35001f4d68504ac7b9⟩ (by decide +kernel),
  checkedHints ⟨25179303458029, 8, 0x120c830e767793b0e8f4db111e46917146264c24f5eda6d810c131f13fc3e46ac7dabd5⟩ (by decide +kernel),
  checkedHints ⟨25179303458221, 8, 0x10747a169b6111e7ac8d22d1474284c9849f42af6d36c295c07ed0d810c131f13fc3e7ac8d58fb5⟩ (by decide +kernel),
  checkedHints ⟨25179318879693, 7, 0x42a8c8412c3610c2a3e8e098a3003c124371fe7b9⟩ (by decide +kernel),
  checkedHints ⟨25179326202331, 10, 0x270c549f95eaa293b2cfca9950adaaf667f8b3e3d596f969e26eafbced87470d1e269c477dc0e1264470024f03e26b51801f1373a9c6e33c9d57ed⟩ (by decide +kernel),
  checkedHints ⟨25179326203233, 10, 0x644c077da2d066704dc43ae8dff59c8c119c6b3ad3c4dd5f61d1c34789a711df7032126447e8e1c20b1b138693049893c0f89a71b8c8a5c8b5⟩ (by decide +kernel),
  checkedHints ⟨25179326203339, 10, 0x845fcfbe5c856d57b3ad998e8b57199dff5b9182338d675a789babec3a3868f134e23bee06424c88fd1c3841636270d2609312781f134e3712e7057ed⟩ (by decide +kernel),
  checkedHints ⟨25179326203619, 11, 0x8f46233b88b5d9dd1b99d9758ca3a4b93f71eeb75a3d1ae3dd6eb55b4796dfdecfb046b8d96fa244763d6f2dc8c119c6b3ad3c4dd5f61d1c34789a711df7032126447e8e1c20b1b138693049893c0f89a71b8a722d7677f9⟩ (by decide +kernel),
  checkedHints ⟨25179326203691, 10, 0x148994f5fbdd2fbb1ec077da2d066704dc43ae8dff59c8c119c6b3ad3c4dd5f61d1c34789a711df7032126447e8e1c20b1b138693049893c0f89a71b8c8a5c9f5⟩ (by decide +kernel),
  checkedHints ⟨25179326203754, 11, 0x411870ee2710afee503bed168333826e302875d1bfeb01277196d59f7f5dfd6f3ac2460a3524149e4789a195c8c119c6b3ad3c4d8140ca3a3868f136051df412146047d5f68ac158993163c8ea48bcdd799b4b70057c8f134849911fa387082c6c4e1a4c12624f03e26c0a71b88752e5b9⟩ (by decide +kernel),
  checkedHints ⟨25179327579449, 8, 0x2008ef2304789babee1264470024f03e26b51801f1373a9c43a9f5⟩ (by decide +kernel),
  checkedHints ⟨25179339689197, 7, 0x1d86793d877158ccef46dac66c6d3563b2de5864caa567fa3dc48b328da3b4ec2831f003dc3ee2b14e4b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank33 : List ProvedWord := [
  checkedHints ⟨25179369510631, 7, 0x105754f8724bf763bc9d808e14aeb116207ed0dd518ac6f4e3a3c470218263e27f87ac67abd5⟩ (by decide +kernel),
  checkedHints ⟨25179459831611, 8, 0x488c5329f92f69f20b348e11d159793223f47231d519ac6d4bc0f89a710eadc9f5⟩ (by decide +kernel),
  checkedHints ⟨25179493254971, 7, 0x4e63ba392568dac668f134e2023bc8c11e26b51801f134e2ad43a9f5⟩ (by decide +kernel),
  checkedHints ⟨25181405161655, 11, 0x120c6f3f172ba3b86d80fcbfc763f56bb567ece77bd62c9a4f6fbbca3058d51c86bb59aad76f2f2a78c6751f47faacd5fbdfcb1f3355ebcf5bd9aaf5bd9aaf547a53d332774ec5980aacfe55f7b6fbb7c9954674e164fcab2da1418f801ee1ff559ad7690ec7badf5⟩ (by decide +kernel),
  checkedHints ⟨25181405220551, 12, 0x5f798aabf172add7a3ba1dc36c979bf76ddb474ca7bb23afbe66e29bcf763bca8f5fbdd77795322cd5b497decfb21ed799e555aecfa3d8a968a8e3898ab7d890d2fd8dec18d9936c4ee9d51c856bb1c93447e8ff2f28c5519d380ecb69f2603a35797c2c9e03b2da1418f801ee1f95721d8ef31d5f7abcdf5⟩ (by decide +kernel),
  checkedHints ⟨25181407323847, 9, 0x464650c546001ec2908b52e4c7686b75⟩ (by decide +kernel),
  checkedHints ⟨25181408822733, 8, 0x80a63e8e93d1d1ef6801f7dbf12e7b9c1679⟩ (by decide +kernel),
  checkedHints ⟨25181413584103, 10, 0x5c53214c4fe2e574770db6ebac96485e4ed120f6ecf7ec765fef861c8cef276b130023a47f4acc9b62774ea8e890926f173a4dd97183a470a0c7c00f70f44ec562bc9cedf5⟩ (by decide +kernel),
  checkedHints ⟨25181413639907, 9, 0x201cb76c3519dd8ef27612c7e942c6a8e8958bcb5c9849378b9d26ecb8c1d2385063e007b87a2563b16e5bb579⟩ (by decide +kernel),
  checkedHints ⟨25181413641267, 8, 0x58c6e55bae1b6623de4249814d13b1de43919d92c7e942c6a8e89c6af2c124de2e749bb2e30748e1418f801ee1e89de762bcdf5⟩ (by decide +kernel),
  checkedHints ⟨25181413648567, 10, 0x94fabe31afd502b3d8e350e467793b30b3d8fd539def5f76d2c7e942c6a8e895aede59d1954674f0da0b27c36e55a9f6124de2e749bb2e30748e1418f801ee1e89fabb1c6abcdf5⟩ (by decide +kernel),
  checkedHints ⟨25181413770803, 7, 0x174f75f0121c8ceec763d2858d51c138d5e5dc4e0a7193f2dce77ddb128c48f8385063e007b878271aec7b9⟩ (by decide +kernel),
  checkedHints ⟨25181413902055, 7, 0x202c6a8e0958bcbda32a959fe8e0922c0474561418f801ee1e0958ec579⟩ (by decide +kernel),
  checkedHints ⟨25181415932133, 8, 0x888c39fe467793b5eb364d7158e8dccec21e916e29c966b470ce0958843d22cd26001f6db8256371fe7b9⟩ (by decide +kernel),
  checkedHints ⟨25181416522855, 7, 0x6bb9d24c72dda32243919d914611c747448c1c00f44ac5796e679⟩ (by decide +kernel),
  checkedHints ⟨25181417178855, 5, 0x21f13c1c00f04ac7b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank34 : List ProvedWord := [
  checkedHints ⟨25181420326125, 8, 0x179f31e4f61dc5631d6677a366c321edc58a66c657aadbb3ecc59bc48bf9734616354769af2cca368ed3b0a0c7c00f70fb8ec5631d4b9⟩ (by decide +kernel),
  checkedHints ⟨25181420326459, 8, 0x4a4a1e375b2bd0b19b195eef2adbb3ec1c76273beede36d34616354769a71796328da39c5a7602382b0a0c7c00f70f38dc763bcc75⟩ (by decide +kernel),
  checkedHints ⟨25181421372465, 8, 0x11867e54aa9d77836c5de7e626f93389cefbb78db008ef1056174e30af51c2831f003dc3de271de5daf35⟩ (by decide +kernel),
  checkedHints ⟨25181421378717, 8, 0x179c57c78936f3eadbb3ec97de34c2a388d85063e007b87bc71abf6c75b9d⟩ (by decide +kernel),
  checkedHints ⟨25181421378733, 8, 0x17b6d5ba7df74334b3e8ef1c6bf2c117bb7bd62a388d85063e007b87bc71aac6e74b9⟩ (by decide +kernel),
  checkedHints ⟨25181421385909, 7, 0x21553aef9b7cc66462a388d85063e007b87bc6dae35b9d⟩ (by decide +kernel),
  checkedHints ⟨25181421573349, 8, 0x4799a7caaae561b61b18067a8eb111b2a959fe8e4585063e007b87ac763a34b9⟩ (by decide +kernel),
  checkedHints ⟨25181421634619, 6, 0xa58de942c6a8e71c6af2ee2794669208e1418f801ee1e71c6bb1⟩ (by decide +kernel),
  checkedHints ⟨25181421767321, 10, 0x119930e63afd5b1de4ed7ac2b6ec767d92fb3cae2ffd5d89cefbb60b1aa39c56bb796ca3023c36a2b2a8ce9c2c9f956a7d85063e007b87fd538ec71ac757ed⟩ (by decide +kernel),
  checkedHints ⟨25181421841639, 6, 0x78a6146cc9b62774ea8e1418f801ee1fb158df5⟩ (by decide +kernel),
  checkedHints ⟨25181421906103, 8, 0x168ee1b74bf7cbe1635475aede5954674e164fcab53ec2831f003dc3feaec71adf5⟩ (by decide +kernel),
  checkedHints ⟨25181421906999, 6, 0x1de37c9858d51de585063e007b87ec71adf5⟩ (by decide +kernel),
  checkedHints ⟨25181421962469, 7, 0x439586de8ec28d9936c4ee9d51c2831f003dc3f62b16e4b9⟩ (by decide +kernel),
  checkedHints ⟨25181421964487, 8, 0xe43029fc37eec28d9936c4ee9d51c2831f003dc3f62b15e63adf5⟩ (by decide +kernel),
  checkedHints ⟨25181422027827, 7, 0x2071eeae561b6058d51ce38d5e5b28c08e8ac2831f003dc3ce3bcec5b9⟩ (by decide +kernel),
  checkedHints ⟨25181422035127, 8, 0x1a9e74bf7cbe1635475aede5954674e164fcab53ec2831f003dc3feaec71ae8d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank35 : List ProvedWord := [
  checkedHints ⟨25181422035175, 8, 0x11f172b0db6eb051fd522fe5858d51d6bb7965519d38593f2ad4fb0a0c7c00f70ffabb158e8d⟩ (by decide +kernel),
  checkedHints ⟨25181422036071, 7, 0x2aa98b172b0db0a30b1aa3bcb0a0c7c00f70fd8ac5b96ed⟩ (by decide +kernel),
  checkedHints ⟨25181422036086, 6, 0x26861635474eaf2c34709d85063e007b87a75d8c35⟩ (by decide +kernel),
  checkedHints ⟨25181422037143, 10, 0x1056dd8ecfb25f663d9927bc717c39fab93b7eee97ef97c2c6a8eb5dbcb2a8ce9c2c9f956a7d85063e007b87fd5d8e355e63adf5⟩ (by decide +kernel),
  checkedHints ⟨25181422038039, 8, 0x91d4e66e63de5e2e55bae1b6346751ef21cbf76f930b1aa3bcb0a0c7c00f70fd8e355e63adf5⟩ (by decide +kernel),
  checkedHints ⟨25181423403061, 7, 0x85c5d976dad1868fb3d19f68c9ab69293593f67a003f67b42dc7bb779⟩ (by decide +kernel),
  checkedHints ⟨25181423535847, 7, 0x1285d1b99dff5828dcbd21efcb5a30d1f67a33ed19356d2526b27ecf4007ecf685b8ac4b9⟩ (by decide +kernel),
  checkedHints ⟨25181423535975, 7, 0x1152742e8dff5851b97bf2c34719f64a4d64f003e85b8ac4b9eed⟩ (by decide +kernel),
  checkedHints ⟨25181424387811, 8, 0x111190f767d91267179f5e58f5a1a23eb461a3ecf56271087a458007ecf4e2b1b8ec4b9⟩ (by decide +kernel),
  checkedHints ⟨25181430078007, 10, 0x23c58af5b6bcf7964abfba7fb69a8f4a7afdeebbbc9ec5ee7b1ce6c7633b6edb11964fcb3398ff2e4273bfed921d64fa3c4ed0936623a4aa6487ec63065be65c064e849b48c49e05bfc3c87baec6dabd5b1d⟩ (by decide +kernel),
  checkedHints ⟨25181430551075, 10, 0x40898735db6d6c7633beeb529993b0da460f8eeb93a751e4ef7596d86dcaab5dfd6c51ebf7baeeceea236f2cbdcd49128ff2711c12a5a229da59b07f2dd8995663f2f05704908a4808e314623151c47e8e09128c48f8385063e007b8782487baec7276dabd5⟩ (by decide +kernel),
  checkedHints ⟨25181430599731, 10, 0x214f5fbdd77793d87f5d8e73dd633b6edb11964fcb3398ff2e4273bfeda431d1c1313b128c48f8385063e007b8782487baec6dabd5b1d⟩ (by decide +kernel),
  checkedHints ⟨25181447263459, 8, 0x10f4a36300cf51c12b111bda32a959fe8e0922c4a3123e0e1418f801ee1e0958ec7b9⟩ (by decide +kernel),
  checkedHints ⟨25181447265517, 10, 0x1344c39c9d8cedeb60667d890e8dccec7a51b18067a8e095888ded1954acff4704916251891f070a0c7c00f70f04ac763ed7b939d⟩ (by decide +kernel),
  checkedHints ⟨25181453556973, 7, 0x9e4c36300cf51d62236552b3fd1c8b0a0c7c00f70f58ec4b9⟩ (by decide +kernel),
  checkedHints ⟨25181453618747, 7, 0x2e29e3569ddcb02c6a8e71c6af2ee2602382b0a0c7c00f70f38e35d8ab5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank36 : List ProvedWord := [
  checkedHints ⟨25181665296443, 9, 0xbc36c3c1bf2cc47f55cb6079ab2614689249814d13f1fabb10e63919d8fabb139df76f7ac963f4a1635474490ad76f2e626ac70da25b61b72afd6e28cea3e8e89f96124de2e749bb2e30748e1418f801ee1e8921c1bb18e579⟩ (by decide +kernel),
  checkedHints ⟨25181665299511, 11, 0x1acec79e8947b73f7f1f5dbef7cfea33de7ffd89ad6795c67c85cab75c36de1b61e0df96623faae5b03cd5930a344924c0a689f8fd5d88731c8cec7d5d89cefbb7bd64b1fa50b1aa3a24856bb79731356386d12db0db957eb7146751f4744fcb0926f173a4dd97183a470a0c7c00f70f4490e0dd8c72bcdf5d5d⟩ (by decide +kernel),
  checkedHints ⟨25181665300125, 12, 0x212f4e77bd7ddb79f307f2e5a7f21cf0efd58eb1cd8ef27613cbcfbedd5aede5843d15ee3b61c3a43f5497bb139df76f7ac7294f266895bf979fd6fd859c58be2299cb6ad9fde2ecb0ee7addb733c1bf335adf78e0df56db6d25f62bd818d2c7e942c6a8e89f6a42b5dbcb10321c1b33bfeb989ab1c36896d86dcabf5b8a33a8fa3a27e5849378b9d26ecb8c1d2385063e007b87a248706fb5d8c75e1d8e579⟩ (by decide +kernel),
  checkedHints ⟨25181665306807, 11, 0x7466124fbae8dc9a183379ebc61aef2a3d7ef7e3eebbbcaaabe72add7a3b86d8472e5a6f21cfd519de4ec7d5d89cefbb7bd64b1fa50b1aa3a24856bb79731356386d12db0db957eb7146751f4744fcb0926f173a4dd97183a470a0c7c00f70f4490e0dd8c72bcdf5d5d⟩ (by decide +kernel),
  checkedHints ⟨25181680908471, 9, 0x78af1f60cd53a4fad578b95d1dc36d8bf3ef30655c6d3781e8d7e75df36c0630e44a4c0cf51c6688d81c8ced0936623a4aa6487ec63065be65c064e849b48c49e05bfc3f26bc706dcedf5⟩ (by decide +kernel),
  checkedHints ⟨25181681028147, 11, 0x23330aab7275da6f78dde0da23ee985ab3cbc5cab75c36c44b0eddb73d6623de59598cadf47d249814d12f1de439eed19de43631945967c23fa50ba71857a8e890926f173a4dd97183a470a0c7c00f70f44bc71abb55e6faf35⟩ (by decide +kernel),
  checkedHints ⟨25181681030195, 9, 0x1629b91c679e22432aaabd7e529b222aab0c66f0fe391b0d78af2e561b6bc9c0f3249814d12f10e7bb467790dc8c5474488d849378b9d26ecb8c1d2385063e007b87a25e33caf2dcf35⟩ (by decide +kernel),
  checkedHints ⟨25181681031219, 10, 0x21e2f0caab7275da6f78dddcf6447557eb6714e7978b956eb86d9f55db73d6bc9db540f3249814d12f1b6a1cf768cec3b3dddbb6dc8c5474488d849378b9d26ecb8c1d2385063e007b87a25e33ce0d5e6faf35⟩ (by decide +kernel),
  checkedHints ⟨25181681031835, 9, 0x2022439b6b1d79ad8ef2766366f1b6d25f62bd8e462a3a2446c249bc5ce93765c60e91c2831f003dc3d12f1c1b73b1d579⟩ (by decide +kernel),
  checkedHints ⟨25181681035447, 11, 0x3b13199912e55baf4770db0e0f1a832b744ef21cfd5e6a33bc9d8cabbcad7753efeb6a93631945967c23fa50ba71857a8e890926f173a4dd97183a470a0c7c00f70f44bc71af35c1abcdf5⟩ (by decide +kernel),
  checkedHints ⟨25181681039515, 9, 0x12db497d98f62bd81598890e6daf35c9d8e462a3a2446c249bc5ce93765c60e91c2831f003dc3d12f1c1b73abcc75⟩ (by decide +kernel),
  checkedHints ⟨25181681039545, 9, 0x2bc773d8f6a0e6da8cef2763918a8e8911b0926f173a4dd97183a470a0c7c00f70f44bc7f9c1abcf35⟩ (by decide +kernel),
  checkedHints ⟨25181681160369, 9, 0xdb4cf99f725571bb4decebb3864be0b62f8736d727633b1860ccef1d1b99d85470488d8946247c1c2831f003dc3c12f1f6b837b9b9d⟩ (by decide +kernel),
  checkedHints ⟨25181681162905, 10, 0x279f99be7b4de2adb6dbdc92fb15edabb3ed0422b162b6956fd53cceb439c9dd8ecdc9a14c233c519f2685766778ccec2a382446c4a3123e0e1418f801ee1e0978fb5b9dc1bdcc75⟩ (by decide +kernel),
  checkedHints ⟨25181681291315, 9, 0x23b92aa75da6f78dd90342cfbb5e533e1cdb519df758cb01ef804bc5d9eeec2a3a2446c0474561418f801ee1e0978cf383579b9d⟩ (by decide +kernel),
  checkedHints ⟨25181681422387, 9, 0x2786554ebb4def1bbe6d878a0b378bb3dddbb6d9262260923188a1c8cec2a382446c4a3123e0e1418f801ee1e0978f733ce0db9d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank37 : List ProvedWord := [
  checkedHints ⟨25181681425047, 9, 0x3259dce76da0ac44cf1377f069a7c3cb6edb8da2721fd5b7b9bad25f61c605470488d8946247c1c2831f003dc3c12f1c1bdcdcec75⟩ (by decide +kernel),
  checkedHints ⟨25181681431197, 11, 0x7267ed32ab8dda6f675df36c306dd6bcfa64db6d25f62bdbd1d4f30e727763b186d9dcbe7479930ccfb97116677cbd85470488d8946247c1c2831f003dc3c12f1f6b837b931db9d⟩ (by decide +kernel),
  checkedHints ⟨25181681432733, 11, 0x878db692fb15ecc7b0232ab8dda6f675ddcf638304db52972b7c92615a045f6a09b6a1ce4ec61b6772f9d1e64c333ee5c4599df2f6151c12236251891f070a0c7c00f70f04bc7dae0dee79ac75⟩ (by decide +kernel),
  checkedHints ⟨25181681432749, 11, 0x7973b699934aa9d769bdf36f1bb7b4c0ad124d62090e6dae4ec67623147d636d746e677cbd9993cab0db53ed6bbfadce4c6967d1c12f1f96151c12236251891f070a0c7c00f70f04bc5636d7daf7373a7bd⟩ (by decide +kernel),
  checkedHints ⟨25181681433111, 10, 0x6db33b4dc89846db76f75b721fd5b5376eb497d98f67865571bb4decebbe6d8eedb6acacda47dda22db50e6c761d9eeeddb6151c12236251891f070a0c7c00f70f04bc679c1bdcdcec75⟩ (by decide +kernel),
  checkedHints ⟨25181681433113, 11, 0x26c63975e36da4bec57b31ed6de5df2aa75da6f78dddcf63bb6dabbb345735bfa47ed7bb5e36d439b1dbc8cecf776edbd8947d18db28a8e55333e85711413cbd85470488d8946247c1c2831f003dc3c12f1f6b3ce0dee79ac75⟩ (by decide +kernel),
  checkedHints ⟨25181681433121, 12, 0xcf26ef9ed4e9f378f2e9553aeee7b4def9b63c6db6333f698f6a33562f1767bbb76db9715be563123f8fd50e467763b1993cab0dbed56bba9f76db429a5260958e8df2f73931a59f4704bc7e585470488d8946247c1c2831f003dc3c12f158fb5fabdccf38da7bd⟩ (by decide +kernel),
  checkedHints ⟨25181681487923, 10, 0x4bd53df2aa75da6f78ddf36d2933bb439b6a33beeb01ddaf808a89767bbb018cf74e593a8e89011d1585063e007b878244576b83579b9d⟩ (by decide +kernel),
  checkedHints ⟨25181681490587, 10, 0x5739c75c9dd8efbad593b6d25f62bd8073018cf74e593a8e89011d1585063e007b8782445c1b73b1d579⟩ (by decide +kernel),
  checkedHints ⟨25181681498297, 10, 0xfe6639adb5c9d8cefbac03980c67ba72c9d4744808e8ac2831f003dc3c1222e0db9d5e7f9⟩ (by decide +kernel),
  checkedHints ⟨25181698996781, 11, 0x83627ed7621cfd5b1d8cefbac029724982763ed6db7a27f479556bb162457fdad77481bdabc487eabb3c3d9f26593cabed56bbb6dcc4ca49ec48413a37cbd852404718a3118a8e23f47048946247c1c2831f003dc3c1243b1f6bf56797aa7bd⟩ (by decide +kernel),
  checkedHints ⟨25181699004974, 11, 0x41a3436713486d96dcaaad7b95aefeb76db01ccf5b1d8cedeb6129cf54edb4eee59218e8e095dfb89d84b354a1a12df64a6c7e46c67ba70ecb834745748e1f2605bc13e3a251891f070a0c7c00f70f04cf521d8ab5ee739⟩ (by decide +kernel),
  checkedHints ⟨25181714715185, 10, 0x10b6a75a1cd8ec677dd73c61553aed37bc6ec8c6f1d299e2ecf776331b652f251f66704bc746c2a382446c4a3123e0e1418f801ee1e0978fb59e6e7706bd5⟩ (by decide +kernel),
  checkedHints ⟨25181714725405, 10, 0x875a0eed116da9d687363beeb9e33119553aed37bc6ede46f1764ded7626f6a0978bb3dddec4a3e8c6d945472a999f42b88a09e5ec2a382446c4a3123e0e1418f801ee1e0978fb59e6e7706bd5⟩ (by decide +kernel),
  checkedHints ⟨25181714725421, 12, 0x1264ddfe5cc1e3f54393adb1d8cefbacf6a004bc7dacf255537b3aeee7b2bba46378ac6db7a53021ac7da8f6b5dd1f57daac412f1767bbb10dbed56bba9f76db2526b104e8df2f73930a8e095888d94a6a486c7838c50447e8e09128c48f8385063e007b8782562f1f6bf5679c6d7aa7bd⟩ (by decide +kernel),
  checkedHints ⟨25304178433253, 9, 0x3559a14d0a60673dfb7a3463d8984673a7aacdc8c556e857667d8c2417ef46c12cf28c4d383390af53dfbd9656f456f4849a9b6cea388e9bee15e167f4671533e74f94e2861a9c416624f32785063e007b87d9fb90af54e4b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank38 : List ProvedWord := [
  checkedHints ⟨25319329377735, 8, 0x20447e8e63a9bef87d8232ed3a062ded3a03aa3b014c64741c0593da9e37f42831f003dc3da764549ab1⟩ (by decide +kernel),
  checkedHints ⟨25336223217847, 12, 0x5f9bafedff08bbc1e859fcd5beed9b63c1b36a7309e5fd97779dcde0d18f6ff53984bf3c2bc00fdbfcbbb4fc9a9fec6fbbe1b349bf565ff2319dd0b4bc07bb4f6727a9f1adf6ff5f9d8c259abb3d5bc498c9384a1fd2eec224e69d9934d3a5fd04d3833b4ec25f966a037b2c0c30593dd7ddf9f8cd566ddf762a35a35a3da77e537dc2b22c50d0ced3d8ccb818fd938674bfa464c6a3093f52f0d4bda759b4bbb179b8063dd3f64ee274c7acf0ce2861a9c416624f327a5fd0e10091f538353f52f03da75f9f8f0a9cbf5⟩ (by decide +kernel),
  checkedHints ⟨25337296894135, 11, 0x25d982bbaf8ec5f9ceacd4b7ba6edfb61f17e467dbafb0134e0cff17e73ab3501bd97cbcc30df9f88fc9163630298cf5f9f8cd566ddf775461f2764fc1ec0093c0f7e797a33edd7dbb27f13e4fe2cda5dde0f6064c38322bc47e8e458708048fa9c1a9fa9781ff17e73af0a9cf55⟩ (by decide +kernel),
  checkedHints ⟨25337296959667, 10, 0xf37c7fd260269c19ce24383d7e406f65af330ed1f938a166014df9f89c66ab36efbb85e1f764e127c9fc59b43b4bbbc1ec32927ee2e392ef9388f0afe5be66154fa4b21814ae91f0708e1c20123ea706a7ea5e079c485f9e1539⟩ (by decide +kernel),
  checkedHints ⟨25337298958519, 9, 0x41d315fd8e75e14b7ba6edfb63e2ebed346439d59a80decb7232c99355519089acd566d8ea3e8f9d7e58012781eebec2831f003dc3f3a90f0a9cf55⟩ (by decide +kernel),
  checkedHints ⟨25338471587053, 8, 0x43f5d1b3ebaa3423d8bb36bd831b326d89dd3aa3909d4711e1585063e007b8790ec5fa972fbd⟩ (by decide +kernel),
  checkedHints ⟨25351202346727, 8, 0x23658fdd1ae4c447a6b0ac7c4f07d6d001f4d412b149aa3705⟩ (by decide +kernel),
  checkedHints ⟨25351235835623, 8, 0x2919a4667dab10ed9e8eeb5b7f7b3df918b1d6da6d86c7838e8e093e2783801e0958c8d49aa3705⟩ (by decide +kernel),
  checkedHints ⟨25368522867052, 8, 0x41f5eedd1b2ebe6306d3dc615894fe8e0521b191c00f816e2b13ea8d4f9⟩ (by decide +kernel),
  checkedHints ⟨25383753887175, 7, 0x78a62931af562e3ecc7b0447e8e9bec053191d070164f6a78dfd0a0c7c00f70f69d58a4d⟩ (by decide +kernel),
  checkedHints ⟨25385826464110, 10, 0x57998ba314ba75588f74253aeeacb0035ba56e0921612ec92fecc7612cdb47b4608f7118a369c86c4b30311f4788fb4f714497585654567d1242898c858eddadd36c48c2d3a2486ee59d19346297183a470563a3384286d4e9636298093ec9e64f44a752eab1eed⟩ (by decide +kernel),
  checkedHints ⟨25387025745687, 10, 0x106fcc02787d15eb4fde75876c92cfa7a83ec27d914ca67897a8fe2a36296dcec549911fa394d1f97b9d85063e007b8794df880ac3b87d59da6d⟩ (by decide +kernel),
  checkedHints ⟨25392624960811, 7, 0x5c7777c3f2155cae6f715b01b1a23f470218263e27f87fc406855f6d⟩ (by decide +kernel),
  checkedHints ⟨25394292853017, 8, 0x12159be3de7f7d877677c3b1877abb59d80da2372a4fcf15c5915d1fa206bfd3de29800f388aeb0edc4797ed⟩ (by decide +kernel),
  checkedHints ⟨25400647727287, 10, 0x13f1e0f6fbb249e773231a73097e7851e0fe3356fbb42ced26727a9f1addf984f0bb1767ab60269c19e1383dd1f6037b2c3f3f1324e4b37e7e26da363186fc90a98fe26db356fbb0c9851a5f66d2a35a35a3da77e615916314f32fd46c932c9dd38731f319a5ed1e19d4c65d1f539cc60597893f52f66d0e10091f538353f52f03df9f8f0a9cbf5⟩ (by decide +kernel),
  checkedHints ⟨25401213678261, 10, 0x73b6def968ccb356b33a67fbd1ba9d868ad23239abf464d5d7d168da3c2b358e49174686712bb472199d8fff69c9846708cedbd26a42051c1476de812cc49e4c6dbd26a433544474df70ac3841636270d2609312781e04304c7c4ff0f6de90cceab59ed29d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank39 : List ProvedWord := [
  checkedHints ⟨25411851982567, 12, 0x5f37eea332d37cbdffe0ab7b9d57f5ee6557ff0025d7ed0ea3571db4fddced97b4230ea4bfbaded876fdb549ab1894af23cbe7174b38a4465c6a38cba318f89a95e8ae91f07d6d1c053ea97051d51bd3808afd1e23c6fd80b27b53e17f61c20b1b138693049893c0fa6b0904d0ea8d46a2d6b9⟩ (by decide +kernel),
  checkedHints ⟨25412925658309, 11, 0x8b9da6d3ef773b65edc7607dfbbee0f3b7d7bb9ed259de67f3d09f60ffd8164fd6d8dfba6d81b1a47c1c1e1c1b1ea5f997827477a681f586aae8b5⟩ (by decide +kernel),
  checkedHints ⟨25412925724387, 12, 0xb6ff9858c3474d45ad0eaaed2ed8edb7b11eef349d2ccbe581f6ffbf77182bfbe62d7caadcf6abda1415f221ec4c14630ae0cf51e9ad0ea8d8164fd6d8dfba6d81b1a47c1df26007c2413a3b43a3c8b549b5ca55⟩ (by decide +kernel),
  checkedHints ⟨25437441897895, 9, 0x858f2aa77be1f6a3b0ed858e8543fb7ebe8759381b23de31954acff4781b42eef48b6a4e8543fbf063f342af6d36c0389f64f7e647b002de87f7bbec2831f003dc3df9a1606ac645⟩ (by decide +kernel),
  checkedHints ⟨25456634113479, 8, 0xc74cad957d624becc7b3a300eda452f818764f01dcabc3ec111fa385063e007b87ac6458ea7bd⟩ (by decide +kernel),
  checkedHints ⟨25456651801829, 9, 0x222609a7215eab5d88decb1a3f23cabc3eedb6fa326a82cc424d77b4623151c47e8e1418f801ee1e42bd6454e4b9⟩ (by decide +kernel),
  checkedHints ⟨25461311738535, 7, 0x220c16d4d599ec44785604304c7c4ff0f21e17d7679⟩ (by decide +kernel),
  checkedHints ⟨25463012330263, 9, 0x1069edaf6e3e3ef57b7ecc5c439d7ff7c3b00593da9e007b4edc7675fb45a9f5⟩ (by decide +kernel),
  checkedHints ⟨25463408367335, 8, 0x7e34569f43f96d7d37cbfb94fbf9726223d358563e2783eb680b27b53c00fa6a0958aaef4d⟩ (by decide +kernel),
  checkedHints ⟨25467307296795, 9, 0x116607f8f05758d908f036fc39d9df0ecb8f5771db15ec72419fb89c406c1a7a007f8f4e3711e79a8357ed⟩ (by decide +kernel),
  checkedHints ⟨25467307297693, 7, 0x1464c001f717edd9d3ea07d⟩ (by decide +kernel),
  checkedHints ⟨25467387190509, 9, 0x101429f9637ccd52ccfcd3c257a9efd88decb42982459fe2d4df645bd1a31ec4c2339d383a7b3f51268c98459d56ec970aa740cdeef55ba15d99e120bf70930b18c63127d6f4866a9b6cea388e9bee15e167f4671533e74f94e2861a9c416624f32785063e007b87d9fb90af52e539⟩ (by decide +kernel),
  checkedHints ⟨25467387197677, 11, 0x4a61add8bb6ff36b1f3f21b9ea4fddaf6fdbead938cb95e9a3684e4b9e9eaafeee7d8d9ab7d9a9efd88decb3d1ec4d126192e40db9742bb33c2417ef97b0631893c866ab36cdb6751c474df70af0b3fa338a99f3a7ca71430d4e20b3127993c2831f003dc3ecfdc857a9729c81f679⟩ (by decide +kernel),
  checkedHints ⟨25469364803239, 6, 0xe7662d9b98c5b49a82db35444785604304c7c4ff0f21e1705⟩ (by decide +kernel),
  checkedHints ⟨25469404598821, 8, 0x835f567de75a8ec5a36b19a3908547d1c00f2156a8d4a76459ed⟩ (by decide +kernel),
  checkedHints ⟨25473563563579, 6, 0x7a8dd4688f0afe5e519a482385063e007b879c48539⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank40 : List ProvedWord := [
  checkedHints ⟨25473829641453, 7, 0x46599b93333ec612bd746f079ab374f935846493cbe4d66a9d4711e1585063e007b8790af54e4b9⟩ (by decide +kernel),
  checkedHints ⟨25478507337447, 6, 0x96265ff5d99ec223c2b0218263e27f87ac7d7785⟩ (by decide +kernel),
  checkedHints ⟨25482369073627, 6, 0x26c6151ce2b3b05063e007b879c40515d⟩ (by decide +kernel),
  checkedHints ⟨25483657668667, 11, 0x45aa47ef37bbed9f19f1dc7abb21ec57ee3b6163529b655319a6fc413ebf7cbd821b5182485a760247c1c552cff833a70164f6a7801f9bdc1243713e479a5d79d⟩ (by decide +kernel),
  checkedHints ⟨25483674816199, 7, 0x4114611c747448c1c00f44ac5c77d75b9⟩ (by decide +kernel),
  checkedHints ⟨25483675863763, 7, 0x81c9b8e8f5860e007a25c7763c35b9⟩ (by decide +kernel),
  checkedHints ⟨25486485689773, 6, 0x8001ff1e9ac3705⟩ (by decide +kernel),
  checkedHints ⟨25486493816551, 7, 0x84b33cde5fd6d111f6ac2b1f13c1f5b40593da9e007ed504ac705⟩ (by decide +kernel),
  checkedHints ⟨25486527305447, 7, 0x413a3e191e53e318993093d62bdbada1b1e0e3a3824f89e0e0078256323705⟩ (by decide +kernel),
  checkedHints ⟨25486577186605, 7, 0x3bd99e54ca856ee7b02da6f6cd5aa3051d51bd38e8f11c086098f89fe1f0941aa3705⟩ (by decide +kernel),
  checkedHints ⟨25486577198893, 8, 0x2795cdfb3ca99529ec2b6a5302da6f6cd5aa3051d51bd38e8f11c086098f89fe1f0941b63aa3705⟩ (by decide +kernel),
  checkedHints ⟨25486577201197, 9, 0x1236dfb7d5b3ca856ee7bf5f9816d37b66ad51828ea8de9c74788e04304c7c4ff0f84a0d51bed4a7679⟩ (by decide +kernel),
  checkedHints ⟨25486577202021, 10, 0x269235fb9dfaab3f71bd94effb6a3320ba2bef99995f2a15bb9ed55a4fd51935028ea8de9c9a8abc9f0457e8f11c0218263e27f878b6f0951a53b3db3c8b5⟩ (by decide +kernel),
  checkedHints ⟨25486830935277, 8, 0x20a31c8da38966134e0ced3562236314e238da769b0ac10ced1c2831f003dc3da6ac53939d⟩ (by decide +kernel),
  checkedHints ⟨25503665493421, 7, 0x476532f92537a728e963f8935298fa3801ff141a8d705⟩ (by decide +kernel),
  checkedHints ⟨25505951338854, 12, 0x478f41b67acc775db2106df0c44b7c026aaac53a9af60dd81463148c62290d8d033e369c45b8a24bac2ba860127a244531f7b5ba6da2321bb960319ee9cb2751d12023a2b0a0c7c00f70f0488a9d4baac5b9c9deed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank41 : List ProvedWord := [
  checkedHints ⟨25506085548398, 11, 0x6d7d35f736638a56f90b09764c77ddd81463148c62290d8d033e369c45b8a24bac2ba860127a244531f7b5ba6da2321bb960319ee9cb2751d12023a2b0a0c7c00f70f0488a9d4baac679c9d⟩ (by decide +kernel),
  checkedHints ⟨25506085564780, 13, 0x4f403d2b449d11e5ddabbed6ffe3d65fd98efbbbaed8b0baff8f5f9e5ef46cfafdb67f74fb7e3ef57be6cc1b4f71e6d83fb67fb43fb028c62918c4521b1a067c6d388b71449757e61582a39754ea2360e27d36c8c98093f52f2ea9d60fed9fed0feea18049e89114c7ded6e9b688c86ee580c67ba72c9d4744808e8ac2831f003dc3c1222a752eafcac72767b679⟩ (by decide +kernel),
  checkedHints ⟨25506089730926, 9, 0xd26e3f6bcc1631b4e89856023a2b191c00f81412b14eadc9f5eed⟩ (by decide +kernel),
  checkedHints ⟨25513890944711, 12, 0x2010c09b9dfde80da6d3ef6b7fdb2f6f93069efae94f56bd7ef7fbef5a7fbe6d69f952aa0375a79db73de8e7a39c9fadbf6a3d8049e09b9fdc6fde8f6f935cd53ffbeeb6c0d8d23e0f47e8693e8e02c9ed4ffdf41e1c1b1ea5f997eb504c8d01bebbd351a8b5⟩ (by decide +kernel),
  checkedHints ⟨25513890946279, 12, 0x44537e497f69bfb2deeb7ba6ed87602181373bfbd7e4fbdadff6cbdca4cf060969edaf5fbdfefbd69c5fccf2a5554a79db73d8049e09b9fdc6fde8f606c691f078bfd8693e8e02c9ed4ffdf41e1c1b1ea5f997eb504c8df5d01bd345aa35⟩ (by decide +kernel),
  checkedHints ⟨25520936924973, 7, 0x42c6453258c7c5b5d9316ddedaa3051d51bd38e8f11c086098f89fe1f0941aa3705⟩ (by decide +kernel),
  checkedHints ⟨25521058489671, 6, 0x2da3327ab125f6088fd1c2831f003dc3d6263a7bd⟩ (by decide +kernel),
  checkedHints ⟨25521117933934, 10, 0x1109bb24bfb31df7760518c523188a436340cf8da7116e2892eb0ac1bfd0c8e891141bfd44622c7698fbdada2321bb960319ee9cb2751d12023a2b0a0c7c00f70f0488a9d4baac679⟩ (by decide +kernel),
  checkedHints ⟨25521192709351, 5, 0xce529f163c4b79925f9c9a51833ac546c111fa385063e007b87ac539⟩ (by decide +kernel),
  checkedHints ⟨25521192830245, 8, 0x638d9f3a3ac98e8d0575894ef1b6088fd1c2831f003dc3d631cb0edd5⟩ (by decide +kernel),
  checkedHints ⟨25521192840471, 7, 0x46c63a3415ca771d61418f801ee1f8d526dd5⟩ (by decide +kernel),
  checkedHints ⟨25529946473739, 6, 0x917cd39358b95aab9bd8e7fd58fcf6e4d15f447f9604304c7c4ff0f5880df6d⟩ (by decide +kernel),
  checkedHints ⟨25529993991911, 10, 0x250e79db8bf717da8a22fd0e82abd373b4cafaf62bb717a0079ec6bb717aecd6f73d6493519947ad3daeefa7635c57d95617bc5f6151c8446d46c5c5c3d38e8f11e158946247c1c2831f003dc3c1243b151b43afd6b9⟩ (by decide +kernel),
  checkedHints ⟨25529997656807, 7, 0x1bccf3b32abebda5fe6529bb35bda36c44785604304c7c4ff0f219e6876b9⟩ (by decide +kernel),
  checkedHints ⟨25530010765031, 9, 0x41576fa1cda55809475d8b1ff2a7d33f2a554cabb77ebda8d15f085a7b5ddf4ec2165585ef17da94c00cf51d62a36029e15916251891f070a0c7c00f70f04ac762a36876b9⟩ (by decide +kernel),
  checkedHints ⟨25530061095863, 10, 0x22d9b3b737ed3c733cf3b60fa6542b7ebda11804c25d949fbadefab617170f4e3a3c47856251891f070a0c7c00f70f0490f0b3cc1f6b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank42 : List ProvedWord := [
  checkedHints ⟨25530061096759, 9, 0x22d98a1f4d32b13f7ebd856c4966217e45b667da2fb59660490a8f6fd62e2e1e9c74788f0ac4a3123e0e1418f801ee1e092101bc2c1f6b9⟩ (by decide +kernel),
  checkedHints ⟨25530062697141, 11, 0x1e5cf5b977cb4818390cd5f5fbf462daebe85a368f0acd639245d1a19c4aed1c867b66763ffd88399d33fdd4ef97baa3052648f35485b7dae9f2f9d6a5f2339084c9849e433545b44474df70ac3841636270d2609312781e04304c7c4ff0f6de90ccecf6ab529d⟩ (by decide +kernel),
  checkedHints ⟨25530064705255, 5, 0x2179b8ac6f4e231f4788e04304c7c4ff0f21f5d⟩ (by decide +kernel),
  checkedHints ⟨25530064765879, 7, 0x2a2982da9ab33d888f0ac086098f89fe1e43c2d7307d⟩ (by decide +kernel),
  checkedHints ⟨25531731628398, 10, 0x428f7c7deaf743dbd40beb0c7a90dac667d13497c4fe8cc6b18147adc4bae18da1c0beffed18c4a7f4702ac47a90d84a79c9b5fd1b4e3d615c9694f8c8e3d40093c0f003c7ac0ab1b89f27d679⟩ (by decide +kernel),
  checkedHints ⟨25532111066855, 10, 0x20a9afb8e79f2abebdd7591a743ae3bb9db2f67f7429eb4f687b00d8d23e0fadaf930164f6a7801f4d612099e7a68b555d⟩ (by decide +kernel),
  checkedHints ⟨25532127839975, 9, 0x435ccd7d6df29eff77373f89daf5a7bd3b186223c6fdc2b324c11cf89e0fada50c7a70164f6a7801e5bdc12b135da1d55d⟩ (by decide +kernel),
  checkedHints ⟨25532127844070, 10, 0xc6f9a9a6b132bebdbb775d64e9ac581b0a9f2e2bf08ca7b6bd51ebfb9b035894f6e30368df35af6e213aac4a7aa3d69eed18da73cd8abcbe292223ed3dc637ee1592481263eee58c1e9b6251891f07d6d4c9864741c647a6a02c9ed4f003e9ac0a094eab1a1d55d⟩ (by decide +kernel),
  checkedHints ⟨25533184808675, 11, 0x1f29ab18b18e4c14703cc2b3cadf4747916b43aabadbd88f6fdfe57cca84c5fbe291beff9532a55557b0d89a43a8fa3a2d687546c46eebcb5ef0a873eecbb8d5a0b7f02c9fadb1bf74db036348f83be4c00f848274768745a8f35ca55⟩ (by decide +kernel),
  checkedHints ⟨25537936164068, 9, 0x81f7d58d0ef35d1b3eb0c3f546c06c3930a0c7c00f70f7df687762b1ae4b9⟩ (by decide +kernel),
  checkedHints ⟨25537971244603, 7, 0xad4eea6e9efcf507dd64fa8f28cd2411c2831f003dc3ce29cdd539d⟩ (by decide +kernel),
  checkedHints ⟨25537991218987, 5, 0x8f23047f8800ff89c705⟩ (by decide +kernel),
  checkedHints ⟨25538019571895, 12, 0x1f8624cdb7e119557ebb1f2af97dbfb124cc87ebe55763e54cac4fdf36e11c230057e4c74314cfc98eec485d949fb7eda11e0f747df5762360360d190f60752bef2f909af5c7d98f6051a5fbed66d23133f7dafcc2b22c174e391b47867bed69db83fcccdb4da32f86a5e6db3554c65d1f539cc60597893f52fbed66d1b653ed3728cdb5e46d3469a6db35410ced1c2831f003dc3da6df6bf3f149bb19e6b9⟩ (by decide +kernel),
  checkedHints ⟨25538021636279, 8, 0xccf37a99eff956766fd32abb132bcdb1c9842eca4fdbf6e1184383d11b01b55189a84d66a85063e007b87ccf7e3b19e6b9⟩ (by decide +kernel),
  checkedHints ⟨25538021766199, 8, 0x1cefcafb079cf2236a360363b293f6fdb55189a84d66a85063e007b87ccf7e33cec6b9⟩ (by decide +kernel),
  checkedHints ⟨25538025297319, 8, 0x4088e45ec2b09a801e8bdf88b59e705⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank43 : List ProvedWord := [
  checkedHints ⟨25538040825703, 7, 0x38bcd46643ddd98edf33449e32d3ff46007dc563d3546a35⟩ (by decide +kernel),
  checkedHints ⟨25538047055591, 10, 0x13f4d9da55717db0f361e79db5dd8a279dbd34aa995c1b08c7b1c5e95dd856791812a376242ecbf6c151c8437e88da8da518fb521e4335f72ae2fb17170f4e3a3c47856251891f070a0c7c00f70f0490a8dd8cf3d36b9⟩ (by decide +kernel),
  checkedHints ⟨25538050725607, 9, 0x3f3e641955aeb2319d94dfdbf6d1b6f461d1e23888fad61580c9c367a7c294c49f64f6a7810c131f13fc3f5a90cf3d3705⟩ (by decide +kernel),
  checkedHints ⟨25538057475815, 6, 0x24699951318547d1c00f2146bd3705⟩ (by decide +kernel),
  checkedHints ⟨25538057733285, 8, 0xdd4df0cf8a35bab72c72b15bf6edc5f27dd949fbc6309a801e8bd2146b7555af35⟩ (by decide +kernel),
  checkedHints ⟨25538063828711, 9, 0x499f282aef2bb08a2c7f20caa99576ef06d468af8fb32169ed777d3b292868cd7d3ed5c4c459ec4fb56395717da94c00cf51d62a36029e15916251891f070a0c7c00f70f04ac762a36876b9⟩ (by decide +kernel),
  checkedHints ⟨25538063828846, 8, 0xb1717be10bb3ddd98eca4a419f6822cf627dab1cab8bec2a3ac5676a36029e15916251891f070a0c7c00f70f04ac762a3679⟩ (by decide +kernel),
  checkedHints ⟨25538067498727, 8, 0x407ac2b22c01a5f64fd6d810c131f13fc3c7aac687705⟩ (by decide +kernel),
  checkedHints ⟨25538067498862, 9, 0x2c5c5ef8b12bff6b3ef17d80538f58564586470b27c0ba7e8cf7a9312970057c8e04304c7c4ff0f8147aac546a35⟩ (by decide +kernel),
  checkedHints ⟨25538069859565, 8, 0x27df33e4f2f903b7472bd0a0c7c00f70f71ea8dd8ac6b9⟩ (by decide +kernel),
  checkedHints ⟨25538070381934, 6, 0x80a0c7c00f70fd8ac679⟩ (by decide +kernel),
  checkedHints ⟨25538070382030, 7, 0x2339972c57c50c353882cc49e64f0a0c7c00f70fdaa3d762b1⟩ (by decide +kernel),
  checkedHints ⟨25538086647991, 10, 0xa11a721c4c052176527ee7afab64a312942ccdb66abc1fc46daf064236d9aa4d414697d9b51899f7e615916174e391b4786769da98cba3ea7398c0b2f127ea5ecda086768e1418f801ee1ed35f9f8f0a9cbf5⟩ (by decide +kernel),
  checkedHints ⟨25538086680743, 11, 0x469bddf9e7d7ef8ef46cbaf97b4234e438980a42eca4fdcf5f56ca8de0fe236d783211b6cd5beec14697d9b51899f7e615916174e391b4786769da98cba3ea7398c0b2f127ea5ecda086768e1418f801ee1ed35f9f8f0a9cbf59ed⟩ (by decide +kernel),
  checkedHints ⟨25538088679607, 7, 0x1acccf7de261359aa93f733ec72622cc85d97ed9d47d1fe585063e007b8790f55e1539⟩ (by decide +kernel),
  checkedHints ⟨25538088743095, 8, 0x5ebabe5ceccb33c2bcdf8c3f65fe3b293f73d6fdbc1e64d599f66c61418f801ee1e43c2a73d56b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank44 : List ProvedWord := [
  checkedHints ⟨25538091888823, 7, 0x4173296703567ed97b04d66a8007fc606f0a2d6b9⟩ (by decide +kernel),
  checkedHints ⟨25538115760821, 10, 0x428a60ade7b5cb432b7856514c0adf2b7219ed0e42ae4edeb6fa33c8da3c2b392811863d6326b249a5a3932d2e29a19c4aed1c84ac142db46916cff0115fa3c478566932c779326b356a8c4d426b354086098f89fe1e2db90ab59ed29dc5d⟩ (by decide +kernel),
  checkedHints ⟨25538116794157, 7, 0x2146f2a15baeb3c4cfb567dc8de91b24c5b50598b6cd5aa3051d51bd38e8f11c086098f89fe1f0941aa3705⟩ (by decide +kernel),
  checkedHints ⟨25538117768237, 7, 0x21950adde67dbe024c845b7b26108b6cd5179b8ac6f4e231f4788e04304c7c4ff0f2141aa3705⟩ (by decide +kernel),
  checkedHints ⟨25538117768935, 5, 0x85e6e2b1bd388c7d1e23810c131f13fc3c8705⟩ (by decide +kernel),
  checkedHints ⟨25538117771805, 8, 0x1015606d4ef97b9eed746bdbdbf71bf60bdc8ec024c845b7b26108b6cd5179b8ac6f4e231f4788e04304c7c4ff0f2141a15606fb5⟩ (by decide +kernel),
  checkedHints ⟨25538117793333, 6, 0x4c462f3726a453158de9c9a898f8b297fa3c47349963bc99359ab54626a1359aa04304c7c4ff0f16dc8705⟩ (by decide +kernel),
  checkedHints ⟨25538117829173, 9, 0x14230aba3753b9eef3be9be2b050b6d1a45b3fc0457e8f11e159a4cb1de4c9acd5aa313509acd50218263e27f878b6e4343b5cfb5⟩ (by decide +kernel),
  checkedHints ⟨25538117838637, 7, 0x220cca856ebada46c93cbe2db818422db35444785604304c7c4ff0f2141aa3705⟩ (by decide +kernel),
  checkedHints ⟨25538117857972, 10, 0x12e4e7b567ed97bfeda9fd9064795fd2cda194949aa459ad390c0a9db4861462da2e2e1e9c74788f33d857a9312970057c8f33ecd2658ef264d66ad5189a84d66a810c131f13fc3c5b7814855a94ecf68b5⟩ (by decide +kernel),
  checkedHints ⟨25538124060391, 4, 0x4151f47003c8705⟩ (by decide +kernel),
  checkedHints ⟨25538124148917, 6, 0x85a368f0af58e18f58c9a829312bb472155189a84d400f9ab90ab529d⟩ (by decide +kernel),
  checkedHints ⟨25538124149425, 7, 0x4293169531c26496a36b19a3909c4447856f23047003ce242ad47929d⟩ (by decide +kernel),
  checkedHints ⟨25538174079342, 8, 0x406d3dc615894fe8e0521b191c00f816e2b13e727679⟩ (by decide +kernel),
  checkedHints ⟨26625444631399, 12, 0x14acc4339dfda1de6f6dd6258f04886717aadd24a29f4751fb4d19ac783c539e6b68c9a3cbeccf14f45ad94d0c723c2bb3386e4ea3b33a8fa629a92e526d19d38d4857ce9f8b58a66f73ba7155ba15d99c45a1ae49b679d1b2e4ceb6b7b9ebb5ecc77ed6a0c34628af3ddc549a7bb88b42e56b9cdee8764dd965537bf5ecebbaebb9ef68dc8f07d378532193618f9e6925aa30652be018f8cf74f31481de6e9598b368b28e4952bc970a60a38c592b4a32e2828e91f490723f8bc65c1d1fb2ed29818f53e1fa2be0e91c23c538519929c4c633ed21e8e52e00ee9f19f128d63fa304bd53828f92ab27c962033ef4e001469f067d2bb56f857a8ebceb3e05c58e4b995546251f53ea5d891a8e528aa703a58e0b354a01e4c72fd4e29702926e97b53f52ff8bc45a121adcd759ed⟩ (by decide +kernel),
  checkedHints ⟨26853132736231, 7, 0x88c953ef5adddaa8dcae6f6307003e849b5d746abf5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank45 : List ProvedWord := [
  checkedHints ⟨26862478034798, 11, 0x3992ef414d826e8647f376dea536e57fe536b6f6bd763b4ad8533d2454341ca6cc581bc0de5ae3b61619fa8ab27d95a7c23fa5cc99a48416691f0708eb34a6b09626125a49864d8b3c8e83b8d81b052751c415d66c6f653b02e9f19c42cf0af51c8c75466b1b52f03d66b8d61a176a355b9⟩ (by decide +kernel),
  checkedHints ⟨26898847188842, 12, 0x11c9ce4d799925d6341423fedd0eefe50667adfd00ce0a322be5f82ba8ba2b094ee37bfed8467a48c6c9a546c088323a0e1940015f0741cf3446cc52a3a93549b4576efa551b343d24d26ab4183a47091e8b5b2a18f928929947d24465c08a7197ecb828af83a4708fa288d611f99c65c928a3e97934a7c4b3488ec7cd24db11a527bdce32ea48a58633d182678cb925c2f69f5e66064d32fa5b8072e94b118fa358bb15c0af91d075143470ccea3e8f933a707339d38b93a8e0cfa2a8d988d49729074e549919f8b4a8eab306f77aadd0aecce1b1b12332e003856ecbfa97f13fc3f4511ac343dd5b985d⟩ (by decide +kernel),
  checkedHints ⟨27059810479207, 7, 0x27bcd6cbcf70db34a742e3b8eba9457c60ea29d93a8e007a8b43bccaedf5⟩ (by decide +kernel),
  checkedHints ⟨27174349177783, 10, 0x2649c3525fbb1de4ec676ba372b43b86de8edd46199e8685d1b99db3ac4fbb37463c9e756c4f3ad0bb2d56b27993349082cd23e0e11e85118ea8cd636a5e07d0b42637f96e7b9⟩ (by decide +kernel),
  checkedHints ⟨27174355469239, 10, 0x438da7386310ced3ba365e4da3befed093354cd1e19da7666b73dc8cfbbc98ecb466ecb557dfddd182c9e69dced80b27b53c00f69da17f96e4c6f7331⟩ (by decide +kernel),
  checkedHints ⟨27174477958711, 6, 0x583e661fb66fb743bba3292962829424a5a364741d29c1aced1c086098f89fe1ed3585b9⟩ (by decide +kernel),
  checkedHints ⟨27174486476983, 8, 0x24c6677e3bd1b06c6c37d78539d8f760d1efaf2fdb4ec6d9841c00f61e16facc7799ed⟩ (by decide +kernel),
  checkedHints ⟨27174600836023, 10, 0x10e3143f668770dbd1d9a1bb22873afb3a3733bce987ba3c9e756c4f3ad0bb263b42cf3266921059a47c1c23e75549918ea8cd636a5e07e75a1f67f96e7b9⟩ (by decide +kernel),
  checkedHints ⟨27238913934887, 7, 0x1d89968c34781ac346aba930b27af6801f03586cc7b9⟩ (by decide +kernel),
  checkedHints ⟨27264948378860, 7, 0x21ca8b1988d62e56d9c5fb7c4d491d1d849ffb083f6fb003c00fe9d6158df5e1d⟩ (by decide +kernel),
  checkedHints ⟨27265968909421, 10, 0xd24cf5a1eb7affbbd671a9daabfb6eecf7dc94c929c53f96b6fb0a5b9efd852b3e223e94d4b793fb42e3bdeb00c3ca47c23c538e0d50d23e0f7cb6fb886346f1367c29da3199392bc47e8e4a4c290a8725788fd1cf7d0e1058d89c349824c49e0782931a53b27b53cf7dbe6863995d⟩ (by decide +kernel),
  checkedHints ⟨27301141417286, 7, 0x29a320536b73b29d892cd0736d62cf93515cff6764ea3801ea29b58177961d⟩ (by decide +kernel),
  checkedHints ⟨27334562582215, 8, 0x778c072dbdd8ec3b2751c00f516393abc35dadf5⟩ (by decide +kernel),
  checkedHints ⟨27334688419015, 8, 0x31c634a742e3b8eba9457c60ea29d93a8e007a8b43bc9d53dedf5⟩ (by decide +kernel),
  checkedHints ⟨27385708680935, 7, 0xce517dfa49ec4de52cff4ed0baea56c4ed13fedbbb0c1c4fd1aca7d7bd003fa7685d746ac35⟩ (by decide +kernel),
  checkedHints ⟨27402351679207, 7, 0x40997a175d9acceffe6b7e6b340f775da10e6c772cf5be531d0baeb951d7450d42ebae56d913b557f6ddd8c1db7d87082c6c4e1a4c12624f03e85d761a8d5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank46 : List ProvedWord := [
  checkedHints ⟨27402351680743, 6, 0x1392b3ee54f59b95b66fb6276aafedbbb183b6fb0e1058d89c349824c49e07d0baec35⟩ (by decide +kernel),
  checkedHints ⟨27402351680749, 7, 0x213b5c8d8c77ca76bd6aafee21d91f11ce4f69e85658c1db7d87082c6c4e1a4c12624f03e86f96ede1d⟩ (by decide +kernel),
  checkedHints ⟨27402389458375, 10, 0x1e286ac6239c65369d92c34c82ffdfffc65f29dddf69ced972b8bf77db082ac5a76c36f89a923a3b0a6fb27feeb294f841da77b7d80593da9e007b4ea0ac2b198c351ed⟩ (by decide +kernel),
  checkedHints ⟨27403022634215, 8, 0x149fcc156edbec0ab7a193fae3b183b6fb0e1058d89c349824c49e07d0ef2c37b9⟩ (by decide +kernel),
  checkedHints ⟨27403022634439, 9, 0x2149d36b6f7c3beeb258d66b51d094327f69b5c7653b4e4c356774e30af51e869b56760aa348f838c1fafe87082c6c4e1a4c12624f03e8586cb5de579⟩ (by decide +kernel),
  checkedHints ⟨27406466920685, 8, 0x11f414fb08736d5bb633b07db2dbb3f7f5b1a53f0751d8497446eca72f924c323a0e0f0e0d8f52fccbd87975e36d7b9⟩ (by decide +kernel),
  checkedHints ⟨27406478744123, 9, 0x21c63b2fbfb76dbf6c123b654e4cd26ccf45bb13653bde29f7239c9a15ca8e72642bb33b4da9d8653ad218781a47925453f898515d23e0ed34c938631471aced1c3841636270d2609312781ed3687f9f67b9⟩ (by decide +kernel),
  checkedHints ⟨27406478751803, 8, 0xa31ce4cd24d95126a49ae9ce8d0af4213797b24909da8a7f130a2ba47c1da6939368ed3b0e1058d89c349824c49e0784da1fe7b9⟩ (by decide +kernel),
  checkedHints ⟨27406485062327, 10, 0x8035f66a7733b25eced369ce620d4e771d608677c9e5f69df676b586f62ecf80593da9e007b4e90ebb598ef3fcb75⟩ (by decide +kernel),
  checkedHints ⟨27406501077789, 11, 0x44763be11d8efdaf30e304f9f43001e236f979d8e579b1d3de90dfed⟩ (by decide +kernel),
  checkedHints ⟨27674377323367, 10, 0x27cd31768d89f10c71fd1ae6f64ddd0ece633e4fbd98fb2eda64ca8c858a667e39d1ba9db250b7d0b38aacbe42f96e0630721639e6567e98e9f21637b07a7347003c858e684f989df65b9⟩ (by decide +kernel),
  checkedHints ⟨27674377323374, 11, 0xce5cafc14cd6d3ef663ecbb64c98774e265470290a94714ccfc0b1ce8dd4ef98c3470ee9f94ac847e0af0290b1bdf14d24a518c1e05217c8c1e9cd1e05191c00f81485a18e4f989df65b9⟩ (by decide +kernel),
  checkedHints ⟨27825137522407, 8, 0x26b98618c31838f50b27eb6c00f1eb4343526bf5⟩ (by decide +kernel),
  checkedHints ⟨27825187854055, 6, 0x9ae7e0ce46c65cbf857a1183801f429c9aebf5⟩ (by decide +kernel),
  checkedHints ⟨27867306047671, 9, 0x40d635a75c9a730367b4277bfff197dc8d8cb97f0aebbfb012782f6007c0d4e67b66387d79d⟩ (by decide +kernel),
  checkedHints ⟨27867306047719, 9, 0x4bbf30d635a789e972713d4e606cf684ec81be3b25ece46c65cbf85789eaefec003d37606a733db3171d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank47 : List ProvedWord := [
  checkedHints ⟨27901104755943, 8, 0x87e5d935fdd6f68db9199926aa391ae5737b651d0976c60e007d0c8d26d9ea037d9⟩ (by decide +kernel),
  checkedHints ⟨27937578424039, 8, 0x4cdd95fb75edbbb26cc67e72fe64cd2420b348f83847231d519ac6d4bc0fa126d7ea07d⟩ (by decide +kernel),
  checkedHints ⟨27942257924651, 10, 0x8293196627f5559999eb7d69a4bdd4ec2d3979368e2282fb69d8f4ae49b0af51eb7ec392b13747746ca4196f997243b2cc05a5e64fe27f8788a429f2bc835⟩ (by decide +kernel),
  checkedHints ⟨27943758780061, 7, 0x1357d11b11d846728e812cc49e51d5ed85fdd91854b8e674670024f6a780b27b53ecfdc4b3bcdc9fe2a67ce9c0593da9e007d9fba8e82ecb5⟩ (by decide +kernel),
  checkedHints ⟨27944691828583, 9, 0x8151b8d21627746ea764598db29f5a5f2724860ee348510ce21637b07a7347003c8571b4313a7c98d⟩ (by decide +kernel),
  checkedHints ⟨27978031908667, 10, 0x84db5bd98eddb73d743392da9fc2d190a2879d0b44ff654cae0df36c5cfa1498af72ae75881b6568b09a2c746cc8f4297f69f8b42a5c1467a71727d1e23e8a6e4c8cedc990aecce1418f801ee1fa2c24e322b735cd75⟩ (by decide +kernel),
  checkedHints ⟨28094485922535, 9, 0x9cffe19fee77ab0d90d802a37a701d0593c07400f3edd05dea7cf7331⟩ (by decide +kernel),
  checkedHints ⟨28094604019863, 9, 0x4e666f19d561b0eacc667613180ac363a3019c00f0177998e1f67b61aa4d⟩ (by decide +kernel),
  checkedHints ⟨28098004260068, 8, 0x264edbe02839f72d7c4d491d1d8726ce4f3261c841c00f61c9ab1c157ab0d⟩ (by decide +kernel),
  checkedHints ⟨28099047097271, 8, 0xe0cf44c25e0df041c00f61c1b313e61aaf5⟩ (by decide +kernel),
  checkedHints ⟨28109730946315, 10, 0xa4791f41a94acf8af5a7efebb59ec3b622987184f0a7ded97b1eec6d99c6159c28049fc29c79b69b7a3d9e8cdb4db683b149011c62e519a4823c242a5c1467a71727d1e2385063e007b87c24e3c2c8dde645⟩ (by decide +kernel),
  checkedHints ⟨28109932272651, 8, 0x4058ea39c4daa8d80d856d3e6a338c243166a570d4bce30936d36d8a4808e31728cd2411e12152e0a33d38b93e8f11c2831f003dc3e127141af1⟩ (by decide +kernel),
  checkedHints ⟨28115104437479, 7, 0x9f269c7c2e4dc5f72360d18729ce4ec6c723546c5ed81dd31801fc2c8d4e46aa8d⟩ (by decide +kernel),
  checkedHints ⟨28134431807157, 10, 0x55a647faa5f9861cd8ef276398ef94e646f2fdccb2cb3549b3f7ce0f546c74789d85d3935a63003f7b7be53981aad46add5⟩ (by decide +kernel),
  checkedHints ⟨28141795443607, 8, 0x207ccc667da2fb49ecc1cc7a7b6e592fcc505a9d898f2fa0ac36083a0a003d0561989f3c2c35⟩ (by decide +kernel),
  checkedHints ⟨28149331334955, 7, 0x2424dd938bf6d1b7c2607353f6f126be1359aa003ce3c288eff698d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank48 : List ProvedWord := [
  checkedHints ⟨28159028366795, 9, 0x4b39fef356d38f57693b06d8038af7c071a7cfb586c36b4fd94d66f82cd71b45be662c6007a8ae34e3d351aaceef5⟩ (by decide +kernel),
  checkedHints ⟨28159226184631, 11, 0x8c3ea24f7b66333ed17daf6d27b217ce1afb221afb265537b89f6577300d6e95bcc6a74f92dee9bbb89b09d4ced972b75b86d8f90cbeb4ec9398cceea77cd79be2e9cc86d1e19d86d9574fda4c3a8fc385231cbf89e64f989f353bece1f785⟩ (by decide +kernel),
  checkedHints ⟨28186341558075, 9, 0x874cf3dcdfb83f61a2c4eeafba2f3b74f82c9fa2a0f6199c00fd173ac4e9c43a9f5⟩ (by decide +kernel),
  checkedHints ⟨28186610124599, 8, 0x8ce98007e75fe66322c1f5b9⟩ (by decide +kernel),
  checkedHints ⟨28186610128435, 9, 0x408c7429ce7521b0d269ce75d1b298ce39d446c003f3a9c539fe6621d5b9⟩ (by decide +kernel),
  checkedHints ⟨28188762069559, 12, 0x2cdfeb7fe7a276bd6a0fb45edd7be2d0f842f4fe6eff3f5de0eedb72374192b3fe40798f746182c4f2392b7217f9766b7bd6309b72fb47a2d186819b97a121746dd9d2df924bc9b47a169db218d1e0e1418f801ee1f4242ff3ecb739cf3539d⟩ (by decide +kernel),
  checkedHints ⟨28188762069563, 11, 0x15064acff901e63ddb6d86182c4f2392b7217f9ce5d9adedc8f58c26dcbed1e8b461a066e5e8485d1b7674b7e492f26d1e85a76c863478385063e007b87d090bfce73ecf3539d⟩ (by decide +kernel),
  checkedHints ⟨28190497119469, 8, 0x856f53936da0ec06149083c25f26007c258606a72bd679⟩ (by decide +kernel),
  checkedHints ⟨28190909553181, 13, 0xa6fecf8cce7fe7a87ed07dcafda2f6a245f15d3aed37bf5eddbb079f7d9ce406c46d3af38c04adc85363fe739766b7b0dedc8f58c26dcbed1e8b5a77f46042ba476ca94669dcbe199d0af4242bb3a5bf24979368f42d3b6431a3c1c2831f003dc3e8485fe739f676765af3539d⟩ (by decide +kernel),
  checkedHints ⟨28210057184999, 6, 0x2963e9a7a3e9ae5737b86d8706a8691f07052634a764f6a7d0f4d26d⟩ (by decide +kernel),
  checkedHints ⟨28252909815611, 11, 0x25719aae72cbdadecc775db5109f65ed109fb2bcdbaeb8c9d07f3d41f6cbed0fd8622cf86d3d0f16903372e7184dcfba36226d163a3c4ec2831f003dc3e1271917f961dc1679⟩ (by decide +kernel),
  checkedHints ⟨28253194700599, 8, 0x2026dcbed1cbce47da3e8a436819b97d1b0a0c7c00f70ffe662ebbecc35⟩ (by decide +kernel),
  checkedHints ⟨28255340086199, 9, 0x2037f5a7b09b72fb4740cdcb90b0ffba36258da38dfd2f391f68ed3a4360298c8e8380b27b53c6fe85063e007b87b4ecc7f9f65b9⟩ (by decide +kernel),
  checkedHints ⟨28278981465899, 10, 0x802ce87d932a9bdf36c359a55068d2a9c5d9adedfb73d690cb93849c447b1b29c5b8db17cca36e5d0af0938a55a9d8656fb1332b7849c447bda34268b0a970519e9c5c9f4788e1418f801ee1f0938a55fedf66b9⟩ (by decide +kernel),
  checkedHints ⟨28324479311243, 8, 0x2fc9a9270938d2fd3ef7bd7ddb849852404718b94669208f090a970519e9c5c9f4788e1418f801ee1f0938c8d59d1ed⟩ (by decide +kernel),
  checkedHints ⟨28326413338215, 8, 0x84b19f323d46a4368d3061a4ec6f7393003d2777946a7ccc7b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank49 : List ProvedWord := [
  checkedHints ⟨28332249849069, 8, 0x22b99d9f6be1ecded36da0eeb278c72c71db4db2edbe26a48e8ec2107003d85630345757ab0d⟩ (by decide +kernel),
  checkedHints ⟨28337309781622, 8, 0x2547f922dfb641bb35ef8fec593fcb73b52a33e1a5b8c3c8fa7efefd3cb3647fcba9312970057c8f7347a8a2988ce74e00d2fb27e9fbfbf5e59a0ae73b0218263e27f87dcd1eb02df5⟩ (by decide +kernel),
  checkedHints ⟨28337310800499, 6, 0x6126514c4673a700697d93f4fd0218263e27f878f5fed⟩ (by decide +kernel),
  checkedHints ⟨28339294733239, 8, 0x8131e5f59d91eb0d849d01da9f6083801ec293ab3b313e7b9⟩ (by decide +kernel),
  checkedHints ⟨28347781355239, 7, 0x110d6db537ed276ba372b8bf64dde6f618389fadbec6b29f5ef4b7fb0e1058d89c349824c49e07f4ed0c35a5d⟩ (by decide +kernel),
  checkedHints ⟨28352316739190, 8, 0x21b147e3ae6fece76e3b963131b36b0dbe4c647003e057e6629377945d⟩ (by decide +kernel),
  checkedHints ⟨28352563161271, 8, 0x44b1b651799b33b0b424bdce4da19d180cec2d0860e134007b0b4202cf6bcea4d⟩ (by decide +kernel),
  checkedHints ⟨28357079353147, 9, 0x10183a4768a40db2b45417e74e58b26164f93f6a6f6ff6a3db51cb18ef47a366741746c56341c0593da9e3bd0a0c7c00f70f416a6fced0bb5⟩ (by decide +kernel),
  checkedHints ⟨28357079354939, 10, 0x1631d0c4fbc1b76ef0fd8a3a0768b93d17074e2d56b7ba6ec0c1d23b45206d95a2a0bf3b4582c9f537b7fbc1ed47b6a39631de8f46cce82e8d8ac68380b27b53c77a1418f801ee1e82d4df9d38bb529d⟩ (by decide +kernel),
  checkedHints ⟨28359725315187, 6, 0x4010c131f13fc3cc77b9fed⟩ (by decide +kernel),
  checkedHints ⟨28364328436663, 10, 0x2bc98fb6629deea7decfdc8d808677c9e5f69d61a178561b37b517daf6d594a7c20ed3a02c9ed4f003da758685e16627ce0d⟩ (by decide +kernel),
  checkedHints ⟨28364462132679, 8, 0xca70fefad18c3263cbe97f56303586d8b3949c76c2fecbb6f89a923a3b0a6fbaca53e10769d0164f6a7801ed3ac2b181b31⟩ (by decide +kernel),
  checkedHints ⟨28365068044039, 9, 0x414cd97a8d56760360b27bcb2f6a767d6c93f9e6003d97b31de7f961b2d7b9⟩ (by decide +kernel),
  checkedHints ⟨28365335069623, 7, 0x1307259931e5f083801ec331c1abd4f9⟩ (by decide +kernel),
  checkedHints ⟨28368539594989, 7, 0xccccccacfb0b34777de333b25ec549e259a4cc9d472f2751e12c229210784be4c00f84b0bc4f915d⟩ (by decide +kernel),
  checkedHints ⟨28369362521799, 10, 0x9bd6a7733b25ec0e8e62036055bb8ec00fde6632d5daaf3bd7f9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank50 : List ProvedWord := [
  checkedHints ⟨28369363011271, 10, 0x101ab6f763b5eb074731fe51af5760367ced6fcccca1ef2436055bb8ec00fde4f998ef546b2d7b9⟩ (by decide +kernel),
  checkedHints ⟨28369363013063, 8, 0x42999f467cef2436001e7cef33196aed7b9⟩ (by decide +kernel),
  checkedHints ⟨28369363043047, 8, 0xbeff987e67e4655b801fbccc7f976bbd7b9⟩ (by decide +kernel),
  checkedHints ⟨28369363044070, 11, 0x2bc61dca4eef521b61bec984a3055bc0a93ae3b0c8e007c0a93bbc9f3dcef598bb5⟩ (by decide +kernel),
  checkedHints ⟨28369481935079, 8, 0x8e63151df99f91956e029d180ce00780bbccc67b5daef5⟩ (by decide +kernel),
  checkedHints ⟨28369492544967, 10, 0xef1f462be09a771b31ddf56760361461f9798ac7effb71d94ec32658b0d90d990fa3a0d8223f47e9d0164f04bfa7b0a0c7c00f70f4156331de65abb5⟩ (by decide +kernel),
  checkedHints ⟨28372616220103, 7, 0x4269da75676036263524c8ce8e3a3b4eb0d6529f083b4e80b27b53c00f69d6158cb5⟩ (by decide +kernel),
  checkedHints ⟨28372748340679, 5, 0x2269d676036f89a923a3b0841c00f6158cb5⟩ (by decide +kernel),
  checkedHints ⟨28373651687143, 9, 0x1aacd1b996e9da7bcab6df7b06d82d382adc858dedc778183d39a3d08c1c00fa12177946bbd7f9⟩ (by decide +kernel),
  checkedHints ⟨28373651687271, 9, 0x403546ba3753b3eb056fa7fcb706a8d637b71d94ecca3b6daa356dbef78183d39a3d08c1c00fa12141a98dde7f9⟩ (by decide +kernel),
  checkedHints ⟨28373657978599, 7, 0x11f46003f7998ff2c37b9⟩ (by decide +kernel),
  checkedHints ⟨28373658800941, 7, 0x16c4cc63a7cd7d363003ef959d3e7b9e1d⟩ (by decide +kernel),
  checkedHints ⟨28390348769083, 10, 0xa90d6f8af36ab5bd98eddb67f1c8b654a1a0c38ff3654cae0d8622cf86d3d0f16903372e7184dcfba36057a6befd779d644da2c74789d85063e007b87c24e322ff35cd75⟩ (by decide +kernel),
  checkedHints ⟨28392058981837, 9, 0x8764da876c6b36aa63be1ecc483357a5cc8b6af9fa0d51aa360361b6d8fb36d8d7ce5b717d876ce6ddad8a4841e12f93003e12c323546a0d78bb5⟩ (by decide +kernel),
  checkedHints ⟨28392125046155, 11, 0x2789be76afbb35c876c14d47bbdd6b90e19953dfef06c579fd1d352b7ce309ae7babb2d54c7665e45fb2a1d3038b2ec8b654ca9eff7836fcf96fbafd69fb65ef7afbb64b6857bf5d876fc8ee8c352f38f36d36f6b62920238c5ca334904784854b828cf4e2e4fa3c470a0c7c00f70f849c646c8a3db5cbb5⟩ (by decide +kernel),
  checkedHints ⟨28416725530807, 8, 0x20fcf8ec97b2633a3019f47dbe4c00f7e40598cf6bcea4d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank51 : List ProvedWord := [
  checkedHints ⟨28417061825998, 5, 0x36930c8e007c0a75639⟩ (by decide +kernel),
  checkedHints ⟨28417061858422, 7, 0x1628777d7b9c0a7dedc771d7033bcc92fce4d28c19d77f6a36191c00f81606a73311ed⟩ (by decide +kernel),
  checkedHints ⟨28417061858534, 7, 0x1628777d7b9c0a7dedc771d7033bcc92fce4d28c19d77f6a36191c00f81606a73311ed⟩ (by decide +kernel),
  checkedHints ⟨28417192707387, 8, 0x130f3a1c3f713eebad41c25c77bd7ddb4236ca72f726f47c5b0ac316057ce9cccf1368489b458e8f13b0a0c7c00f70f849c4f91ed29d⟩ (by decide +kernel),
  checkedHints ⟨28424154189037, 8, 0x13b92566b16abc3d8b18f26c30ac20e67f6259de6e4ff1533e74e02c9ed4f003ecfdd8563dcbb5⟩ (by decide +kernel),
  checkedHints ⟨28424155827655, 8, 0x5c93d5f546d67603630c2fef9bb131a926467471d1da758646d919c5c9f1326127b0af6c2feeb294f841da740593da9e007b4eb0c8d58cb5⟩ (by decide +kernel),
  checkedHints ⟨28424155890919, 6, 0x2c93aca53e10769d0164f6a7801ed3ac2b1⟩ (by decide +kernel),
  checkedHints ⟨28424189267515, 10, 0x88e6731f8d0e66ffba9fb11ecf133c4ce3e346499c7c6cd526b33ed59398a123b45611a2b0a0b45e51b24d05d1ba9d954b3e1074140593da9e007a0ac3e34e3c2f0d29d⟩ (by decide +kernel),
  checkedHints ⟨28424206092091, 9, 0x1a213e30d950df783648638861ca78afc24e223bc2e8dd4ecea6b7c5595be7172d81e73599e2709613887353f6f126be1359ab63ee67d8c3458a4841e12f93003e12c271e14477fb6b9⟩ (by decide +kernel),
  checkedHints ⟨28424206095931, 9, 0x265678c623ac21bd01b51b797c59a431c430e53c57e127111dd1ba9d9d4d6f8ab2b7ce2e5b03ce6b33c4e12c2710e461a2c52420f097c9801f09613888eff686f539⟩ (by decide +kernel),
  checkedHints ⟨28424271236557, 9, 0x10ece2f404daa98ef87b146a8dacec06c4b69afb8bedf7ec71727c4c9849ec3cdbb5b149083c25f26007c258646a8d78bb5⟩ (by decide +kernel),
  checkedHints ⟨28424287948231, 7, 0xf318c3cddbe26a48e8ec3236c8ce2e4f8993093d857b420e007b0c8d58cb5⟩ (by decide +kernel),
  checkedHints ⟨28424649788983, 13, 0x5daedbeae364bd3d8464f27b435dae0b6da0029d4da1aed705b6d35ef75bef60db213508656cad75faf653dbb76021bcfd775f1aed717ef37b26ee877fc6719ff39dd2ad59f3433a75d9fe7bab55adeebb61f93a1e3fa17f628e98ff2642d0f4eff2e3beed82fe6a5305fd5a4047e9ecc0c2385fd92450c095da3f4f642cd793433b470bfb420e96920ca7c0bd4f8d1a47c1d90c68f07e9d13180093f52f03c2831f003dc3fa768485fe77976b0d705a5d⟩ (by decide +kernel),
  checkedHints ⟨28424658046523, 10, 0x89bbafd95aeb29eddbbded17c3b3dd5aad6f75dbd133f27a2d0a0ae3beed830748ed1481b6568a82d17946c9341746ea7622ccd8c231f13cc9e1418f801ee1e82f8d38ef2ed705⟩ (by decide +kernel),
  checkedHints ⟨28424659027771, 7, 0x1564e62848ed158468ac2829cb0c3ac9b338f46cce82e8d8e0cc8e83841d050164f6a7801e82b0d4da1⟩ (by decide +kernel),
  checkedHints ⟨28424691058030, 11, 0x219f9a55c3f637b71da9fdef58b8999fab19bfec5896ff6351c3feac7a752ad0ee8d9f5e1f98f4677fe9c4da75868756337fdf75b2733e612dfed83cbfd3b0ac107e9d33fb1aca7d7bd2dfec0593da9e007b4ef4eb0ac68752aff6f75⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank52 : List ProvedWord := [
  checkedHints ⟨28424708376379, 8, 0x8c3cddad9529ef06c206d95a2c4d3960537168f46ccf09d1b1d1e2761418f801ee1f09a9b435d6b9⟩ (by decide +kernel),
  checkedHints ⟨28424723058235, 11, 0x375aebef9ea0fb43f6cbed5b9d9576ef06ebaeba695bb3e3599d96ab5bdbb6c199e1ff746ea76048f8399fde519a4823b4e80b27b53ccfec2831f003dc3da74e3e36badd529d39d⟩ (by decide +kernel),
  checkedHints ⟨28424725088059, 8, 0x8183a4768a40db2b454168b6a39631de8f46cce82e8d8ac68380b27b53c77a1418f801ee1e82d4d38d75⟩ (by decide +kernel),
  checkedHints ⟨28424725089851, 9, 0x30be61c6caeafeca7b76ec3b2d56b7b76d830748ed1481b6568a82d17946c9341746ea762b1a0e02c9ed4f1de85063e007b87a0be34e35d705⟩ (by decide +kernel),
  checkedHints ⟨28424725153336, 7, 0x4f13285aabb6c81b6568a72c7a3667d1b0a0c7c00f70fa9b435d705⟩ (by decide +kernel),
  checkedHints ⟨28802165801639, 7, 0x9cd6e5ccb3b1d24e92771306791bb2d859af6c0ec76476400f6abc8d4e79aab5⟩ (by decide +kernel),
  checkedHints ⟨28804620448110, 12, 0x131e7fdecae15fbedc9f572d5a98531a26b9daa7d5b90e76778bdb2758bfddd5d5267b89512af393fba3b6727562ddecd7b06ed8c5d7cb8daf7fba7dbf1f793d8c3cccad95c63f171fb2a345d7cca95555ed4530c54568ee60e8ed1f69c111fa3dc684ba8049f4263ef6b74db24945600a686768f42123a2b0a0c7c00f70fa1b897558d73abadc8d5⟩ (by decide +kernel),
  checkedHints ⟨28808898630503, 13, 0x1081d956e69aa78c892ea55537b55ecebbaeb3b197531ddaf73d7ed61984fbf6cb77b35ee8760dd914c166293b8d0c567159d0b96a58c2b515865388a71f418578adf18dd28cfab1c56e22dc6843999fb19d894c8b0b7c45b881bef36ed6fd7dd36c9a33cd9250b32628518518c1d23c53dc5159a465fd29b12c33347a530cc9e95f59da3d4704a5de2e64895f3a353e54f74e8930d6768f0ce22b4a60c67ba7c4ad59c430d5be15ea3b2ae9fb498751f870a46397f13cc9e22dc684ba8d56e6ba90d⟩ (by decide +kernel),
  checkedHints ⟨28808898638183, 12, 0x3799146a2393e6ba2dad96fc66655537baeb3aed57b777344e2f633ba0d92a3f43ddd8862e222d0db2355bbd9af60dd94272da631b11cbf15bab465f116e3421cccfd8cef17b12991616f88b71037de6ddadfafba6d934679b24a1664c50a30a3183a478a7b8a2b348cbfa5362586668f4a61993d2beb3b47a8e094bbc5cc912be746a7ca9ee9d1261aced1e19c45694c18cf74f895ab38861ab7c2bd47655d3f6930ea3f0e148c72fe27993c45b8d09751aadc90d⟩ (by decide +kernel),
  checkedHints ⟨28808898638187, 12, 0x1464ceb4a6308adee2893ad6e439d9dccfd8cef17b506c951fa1eee90d4431711168486db2ddecd7b06ed0312991616f88b71037de6ddadfafba6d934679b24a1664c50a30a3183a478a7b8a2b348cbfa5362586668f4a61993d2beb3b47a8e094bbc5cc912be746a7ca9ee9d1261aced1e19c45694c18cf74f895ab38861ab7c2bd47655d3f6930ea3f0e148c72fe27993c45b8d097521adc8d5⟩ (by decide +kernel),
  checkedHints ⟨28808898638189, 13, 0x2214ccc9947d4630dcbb3388b425d41b46a9d6f2f7a37edb464ceb4a6308adee2893ad6e439d9dccfd8cef17b506c951fa1eee90d4431711168486db2ddecd7b06ed0312991616f88b71037de6ddadfafba6d934679b24a1664c50a30a3183a478a7b8a2b348cbfa5362586668f4a61993d2beb3b47a8e094bbc5cc912be746a7ca9ee9d1261aced1e19c45694c18cf74f895ab38861ab7c2bd47655d3f6930ea3f0e148c72fe27993c45b8d097521adc8d59ed⟩ (by decide +kernel),
  checkedHints ⟨28808898638190, 13, 0x2451b7275abbf7f3f23bee5a298c22b7b8a26474eb5b90e767733f633bc5ec44aefd8c951fa15de90deeea2185c4455ded090db65bbd9af60dd9b53b8d950ba765684aaaaf675dd75894c8b0b7c45b8aefda262bf34c5be0c4764fa111437de6ddadfafba6d934679b24a1664c50a30a3183a478a7b8eafb456169dc8c455dfb91ed77d9a465fd29b12c33347a530cc9e95f59da3d4704a5de2e64895f3a353e54f74e8930d6768f0ce228efa1ab75dfb5df6d298319ee9f12b56710c356f857a8f23a02c9e097aefdc8f6caba7ed261d47e1c2918e5fc4f327aef445b8d097521adc8d5⟩ (by decide +kernel),
  checkedHints ⟨28819446711595, 8, 0x45b21c3916d972bd344f9654ca856d2343dfb5ef4ec003ce322d8ee0adcd75⟩ (by decide +kernel),
  checkedHints ⟨28819711018811, 12, 0x144645a93aedc2582e634563dfd95111d0d31a65537bc1b0adb6a83dfb1d31dcf5d76d87677724bf63ac3aeb9910ce2ebb6cb956ef743b287afdefc7df4ec17567cac71da3e26057a10e31dbcdbb5b091d15d16caba7ed261d47e1c2918e5fc4f3279c4175876c75b9f66b9⟩ (by decide +kernel),
  checkedHints ⟨28819715147575, 7, 0x4c661860d1c00f98f4da1a63705⟩ (by decide +kernel),
  checkedHints ⟨28823616619447, 8, 0x1071db343bd1d80d1e8467dec4c007d0b4371c9bcd5b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank53 : List ProvedWord := [
  checkedHints ⟨28823650042807, 8, 0x1a1316cd74743c28cfbb964be7434cf8b68307003e8726cf5e155af35⟩ (by decide +kernel),
  checkedHints ⟨28823868277687, 9, 0x291dd9f5c4fd925fb19dd8ef3a65c5d931d8347a119f7f46003f3ad0dc7d9c9adcf35⟩ (by decide +kernel),
  checkedHints ⟨28823931016039, 13, 0x11d8ceb7d7a63bb5ee7afdac3731599b972d8ac27df064c22b7116e342dc87275b33f763b19d844db94decebbaeb21d97145235ab436c88916af77413e79be5dd09f322cd6adc6d972addee876253fa3164cbe229cdb1da1beed6fd7d934679b24a1664c50a30a3183a478a7b8a2b348cbfa5362586668f4a61993d2beb3b47a8e094bbc5cc912be746a7ca9ee9d1261aced1e19c45694c18cf74f895ab38861ab7c2bd47655d3f6930ea3f0e148c72fe27993c45b8d09756e6e746ad75⟩ (by decide +kernel),
  checkedHints ⟨28823931023719, 12, 0x10a16e46e5cb4eb408675a15b458362397e2b7568cbe22dc5b9b9d4487333f633bc5ec226dca6f675dd7590ec5ae47e327ddd78b7149ee7196a18455ab436cb12c4f822ad54483a327c45a15abddd09f331677119f51581945aa5dd04f775aa22dc686d972addec4a7f462c997c4539b63b437ddadfafb268cf364942cc98a14614630748f14f7145669197f4a6c4b0ccd1e94c3327a57d6768f51c129778b992257ce8d4f953dd3a24c359da3c3388ad298319ee9f12b56710c356f857a8ecaba7ed261d47e1c2918e5fc4f32788b71a12eadcdce8d5⟩ (by decide +kernel),
  checkedHints ⟨28823931023723, 12, 0x10a16e46e5cb4eb408675a15b458362397e2b7568cbe22dc5b9b9d4487333f633bc5ec226dca6f675dd7590ec5ae47e327ddd78b7149ee7196a18455ab436cb12c4f822ad54483a327c45a15abddd09f331677119f51581945aa5dd04f775aa22dc686d972addec4a7f462c997c4539b63b437ddadfafb268cf364942cc98a14614630748f14f7145669197f4a6c4b0ccd1e94c3327a57d6768f51c129778b992257ce8d4f953dd3a24c359da3c3388ad298319ee9f12b56710c356f857a8ecaba7ed261d47e1c2918e5fc4f32788b71a12eadcdce8d5⟩ (by decide +kernel),
  checkedHints ⟨28823931023725, 14, 0x83265d4a7ed57edb7eecff741989339fa33bc5efe8df33dee745ad948861777115cae64ca3ea3186e5d99c456e6846a9753ad7e797bd1bf6d925997ffb73a53f6dbf767fb0a16e46e5cb4eb408675a15b458362397e2b7568cbe22dc5b9b9d44872fcccfd8cef17b089b729bd9d775d643b16b91f8c9f775e2dc527b9c65a861156ad0db2c4b13e08ab55120e8c9f116856af77427ccc59dc467d45606516a977413ddd6a88b71a1b65ca94fdb77b3d1c1fd02c997e0fdb8d088a5c5b7edf8ce4fcf88a1bef36c76ed6fd7d8b8cd2236083865014dc1a0f7183fa346b888ddd416f8ba7e29c3386a5f7183fb07eb6fdd9fec9a33cd9250b32628518518c1d23c53dc5159a465fd29b12c33347a530cc9e95f59da3d4704a5de2e64895f3a353e54f74e8930d6768f0ce22b4a60c67ba7c4ad59c430d5be15ea3b2ae9fb498751f870a46397f13cc9e22dc685f92eadcdce8d59ed⟩ (by decide +kernel),
  checkedHints ⟨28823931023726, 12, 0x2142dc9d6d064fb9690cee708f856d17739ad90d88e5f8add5a32f88b713ad6e5121cccfd8cef17b089968d495a9f775e2dc513dce32d4308ab568486db262589f0455aa8907464f88b42b57bba43413e662cee233ea2b0328b54bba09eeeb5445b8d090db65cab77b6d4ecab8a5d7eca8bb85bf42556e275dd75dcf6253fa3164cbe229cdb1da1beed6fd7d934679b24a1664c50a30a3183a478a7b8a2b348cbfa5362586668f4a61993d2beb3b47a8e094bbc5cc912be746a7ca9ee9d1261aced1e19c45694c18cf74f895ab38861ab7c2bd47655d3f6930ea3f0e148c72fe27993c45b8d097521adc8d5⟩ (by decide +kernel),
  checkedHints ⟨28823997866295, 11, 0xa0798e8e846af3539d94effb71d6818dcfcb86b67dcb45aa32ce85b90e46778bd84b2cfdc52c9b14f88d6afc6d9b4987464fd0ad5eeea4a633ea2be2e16f96ad0db2e541197e4b83b2e2973929a48c1c23a474560a559133fb17b26148aa7929c94fa8de9c5460d1c95c8af11fa38708048fa9c1a9fa9781ff1a16e46af351ed⟩ (by decide +kernel),
  checkedHints ⟨28823998128435, 12, 0x51182e3421576a8d539d94effb71d6224c176ca9d769bdd7590eef33396ad4c568cbe89b8b721cccfd8cef17b38a27c2d544b952e287464fd0ad572bddd0b56851273dccb54bba09eeeb5686e2e56d96ef688c8edb891dbcdbb5bf5f64928ac129778b992257ce8d4f953dd3a24c359da3c33d080c0a5c60e91d15b2ae9fb498751f870a46397f13cc9f437105d6e46a8551ed⟩ (by decide +kernel),
  checkedHints ⟨28823998259511, 13, 0x240f32846af3599e9ceca77fdb8eb284ebb4deebac2b643bdece2b3eee72552be15ab535a988adfe371a10e57a8cef17bc0c2da0b693599f6cdb5eda94d14810cf94f315690433a47082cda3a473cd92545319f52c6232ef1772a18c53fb13b6467d029772b45322992a4af8714e62ea57a2be0e91ee26870cb118a4c32e28d3e3a3b47da7394c01477a7d670ca014c4b697ee9de27946d6786768ff1206f130a4546223915fa3b24c132eb558a73935ab6c85063e007b87b95fe371a1e146af351ed⟩ (by decide +kernel),
  checkedHints ⟨28823998310771, 9, 0x22e30bd39d94ee37b8ebc9dddf5a9ad4bbbee56d96ef77db264ee30becbb6492369cca368ff1a169d80c0a5c60e91d158a93223f470a0c7c00f70ff8d0dc4175b91ed⟩ (by decide +kernel),
  checkedHints ⟨28823998325031, 10, 0x449661cfc717b2d0777d71a11aa53bfedc75c57f1f5a9a92742dc87233bc5ece2769372bf2cb8a1d193f42b55caf774c532d5f88c8c67d4579939c9dc685cadb2492030297183a47b8a2b6861870cad19d1f69c014d0ced1fe22a4c88fd1c2831f003dc3fe371a16e46a8f6f35⟩ (by decide +kernel),
  checkedHints ⟨28823998325107, 11, 0x41a8777f9ac2f4e7653b8deffb71d6e5b9f06675854869b82515978a0bbff8afe3eb53524e85b90e667ec6778bd97185f6ddefd7d976ce2769372bf2cb8a1d193f42b55caf774c532d5f88c8c67d4579939c9dc685cadb2492030297183a47b8a2b6861870cad19d1f69c014d0ced1fe22a4c88fd1c2831f003dc3fe371a16e41746af351ed⟩ (by decide +kernel),
  checkedHints ⟨28823998326839, 10, 0xa718f3f428df1beb4273bfedc75f444f8c86b57bbb42e54f8e14f8b54fa86e2e56d9bed85364fe25f9734734742edd69db91a62808fe9515806388f348793e8f8940a5c733a51958f0ae0cff1a1b89248da7328da3fc685a76030297183a474562a4c88fd1c2831f003dc3fe343714e5b91ed⟩ (by decide +kernel),
  checkedHints ⟨28823998326887, 10, 0x1268de2dc52966a4c14d1cfc6d9113f2ce51413ed38df26967eb57bbb1b9fc32eeb4edc5aa7d431bb71b65cadf6cf2d07e5ee29ca27fb71bdc7585364fe25f9734734742edd69db91a62808fe9515806388f348793e8f8940a5c733a51958f0ae0cff1a1b89248da7328da3fc685a76030297183a474562a4c88fd1c2831f003dc3fe343714e47b5b9⟩ (by decide +kernel),
  checkedHints ⟨28823998326898, 11, 0x93dcde7ee9296f9b053e89beb0bd39dc6f7fdb8ebe889f190d6af77685ca9f1c29f16a9f50dc5cadb2ddeefb65c9dc617dfafb05ec29b27f12fcb9a39a3a176eb4edc8d314047f4a8ac031c479a43c9f47c4a052e399d28cac7857067f8d0dc49246d39946d1fe342d3b01814b8c1d23a2b1526447e8e1418f801ee1ff1a1b8a725d5b91ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank54 : List ProvedWord := [
  checkedHints ⟨28840799571515, 7, 0x583a99b553b33d618678d5aae54333d4ef46c21bc8c11d8420e007b09c7c6d0deed⟩ (by decide +kernel),
  checkedHints ⟨28840829911991, 7, 0x260774743c2dcb01c8cec60e007d0e4de155af35⟩ (by decide +kernel),
  checkedHints ⟨28841048081335, 9, 0x42dd0df171764c77ed60e3fa0e7e49fa30d1c66d081c8cec60e007d0e4db8d0d9e57af35⟩ (by decide +kernel),
  checkedHints ⟨28841077441463, 12, 0x1616770c9af3549fba9fb99f68bef86e8b937c0127cdbada6355accfded6e476aee6f8ab59232c980f3389fc466ab5764c77ed6cacd69c039f924369c66c31866fc686e5fc31b4715b856ac4df1a10e4676963119778b814b828af83a471526447e8e1418f801ee1ff1a1c9aad67981b5caf5⟩ (by decide +kernel),
  checkedHints ⟨28841081111479, 10, 0x8cccb26949935a9fbe1b5298047a6309d19b249ac668ed6334709dc9b4207233b1838c1c27400f003c2768726ab55eb3cf35⟩ (by decide +kernel),
  checkedHints ⟨28841081119669, 10, 0xb34cc8e4a7959eefd0e6a7ec67793b224dd7d66da94c047011ef9a6309d92621b58cd1dac668e13b7cd0af55f18b6b36da8c68df291f88ee49c51c4709df9630718384e801e00784ed0df2bd55ae2ef35⟩ (by decide +kernel),
  checkedHints ⟨28948564165947, 9, 0x972157fa6b0efdac88c00b27b53dcae293186007b95da74e2157a6d75⟩ (by decide +kernel),
  checkedHints ⟨29027744769387, 8, 0x259e665557b0ad861a1d7676bd6229cbe10c00fa1b898d0ea35705⟩ (by decide +kernel),
  checkedHints ⟨29027752625979, 8, 0x38260003ce21d7056e4c69f5⟩ (by decide +kernel),
  checkedHints ⟨29075721384775, 12, 0x104667d184d11ba4c51824711b45ad946630639a751f446cb1342c777d990e0db9768eb4e292e52da3464d0aecce13446a24fa9d682fdf2f770cc63b8a6eaaf697efa77e3ef57b06da8ac0537c9927a6daebe8b682333cd924c29d4711dac4d62608c7aced1e19c4544b3509dea4c93d022b88d0c1c46a4f4db51583ea72fc4702b88d631a52605711a93d2299f2624ae45711a0024f03c46a4f4db45b70a6023fa5614d51d12236e4988cbbc5c1d9714b828af83a47655d3f6930ea3f0e148c72fe27993d122359adc4869f59ed⟩ (by decide +kernel),
  checkedHints ⟨29075723473735, 9, 0x10ec9d6daf75bdcf5fb5889914679b24e14c047f4a030297183a4711b714565a33c747da3d4711b04a5de2e64895f3a353e54f74e8930d6768f0ce23585354711b655d3f6930ea3f0e148c72fe27993c46dc68486d75⟩ (by decide +kernel),
  checkedHints ⟨29076976583335, 8, 0x9dbc57e46dcb56d9f47237fb648d11d84c9849ebda007c8dd88b5aeb31⟩ (by decide +kernel),
  checkedHints ⟨29079090434619, 9, 0x11654aa9eff75d6789871d5f67911b1d90dec048e11e9aa2b0667a6a003e9ae8a719e7621bd⟩ (by decide +kernel),
  checkedHints ⟨29079091368301, 8, 0x20654aaaaf65cfba368863a388dce658c00788dce6f9f6b5cd75⟩ (by decide +kernel),
  checkedHints ⟨29083522886935, 11, 0x41d6bb293f61bdbb6cc775db04d9af9553aef06c876f49ea4d853e63a8ed37fa9b551b11dad26131fe5ee37db73b39daa4d9f2e216d36dbeed9b61a384eda76849b311d2553243f631832df32e0327424da4624f02dfe1f7136bfd65af35eed⟩ (by decide +kernel),
  checkedHints ⟨29083523935255, 10, 0x7fa6b99bb2d5527eddb61bdd76c1dccc26d4476a37b2d693098ff2f71bedb9d9cec5c42da6db7ddb36c34709db4ee5b49f40dc8f23810c131f13fc3d86e26d7facb5eed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank55 : List ProvedWord := [
  checkedHints ⟨29086003127659, 7, 0x2d398b65375ca802c9ed4f003da74e2155b9⟩ (by decide +kernel),
  checkedHints ⟨29086003129435, 8, 0x2d39ad9beda16600b27b53c00f69d38a4d4e5b9⟩ (by decide +kernel),
  checkedHints ⟨29087035043053, 7, 0x3b46e86e49c51c47517e5d4a2be307514ec9d47003d45a1be79adf5⟩ (by decide +kernel),
  checkedHints ⟨29094169052087, 5, 0x8fca20aec2107003d84a6ab5⟩ (by decide +kernel),
  checkedHints ⟨29094199559095, 7, 0x2055b1de4ecb2babfb0adf14c3470d1fa768658c00f003fa7686e3cd579⟩ (by decide +kernel),
  checkedHints ⟨29094205850551, 7, 0xcccc0d1e66a0b72e3ba15f001e82ccd98f35⟩ (by decide +kernel),
  checkedHints ⟨29094223545271, 4, 0x1000f31b31⟩ (by decide +kernel),
  checkedHints ⟨29094232982455, 8, 0x4a1e4f9b269953e7cd5a995b2babfb0ad88ff12be2dbe3f7359d31a86c6f0b72cac62dbe3f6059fd18c1fa74007f4ed0e4de155af35⟩ (by decide +kernel),
  checkedHints ⟨29094316762411, 9, 0x488f3961d98ee44fa67654b2a65706c5371f114e5f086007d0dc7a6e723542ad75⟩ (by decide +kernel),
  checkedHints ⟨29094331418371, 8, 0x42a68c357cc676db75b7defcff68498ca856cc0e490d1d12307003d13711ab82f76a4d⟩ (by decide +kernel),
  checkedHints ⟨29094331426051, 9, 0x78bddbe3b263b61de2e61950ada726307003d13711ab828f6f76a4d⟩ (by decide +kernel),
  checkedHints ⟨29096262980455, 10, 0x15e3010fb262261cd0cf35ce7363b113228c10c46dc515834711a003c46dc6873955daeabc8b5⟩ (by decide +kernel),
  checkedHints ⟨29096263509355, 10, 0x8a046fe735d437a0dd9af60a261ccf382e73b3bc5ec496608613515868e00784da1d8e735d7055e5b9⟩ (by decide +kernel),
  checkedHints ⟨29096397137259, 9, 0x4a1859e6c34aa99555ed44ce2308d4484ec58c21801f42236e39cd75c1579⟩ (by decide +kernel),
  checkedHints ⟨29096404993847, 10, 0x11df98bb9d8e86f6c3b31dad4c1550aa995034711a29367c00f11b3116b829f56e6baa8d⟩ (by decide +kernel),
  checkedHints ⟨29096404993851, 9, 0x1119c2739f003fcfbe654aa829367c00f11a71ce7056e4fad75⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank56 : List ProvedWord := [
  checkedHints ⟨29096405320027, 8, 0x27eec082f99fc2b801e234e39cd735d579⟩ (by decide +kernel),
  checkedHints ⟨29097335367374, 10, 0x41b16aa5bdb0ee9bbbcee5fb898218e4d29e69e63ea48ffa5151d12c24baa363d1b0a26677cbd858a311a0e94ec58347448c1c00f4484d81497762ed4c7579⟩ (by decide +kernel),
  checkedHints ⟨29097337464014, 9, 0x106aa5bdb0ee9bb2d1cd2151e858546f2182184d81515974694ec5868e00784d8168762ed4c7579⟩ (by decide +kernel),
  checkedHints ⟨29175795418007, 8, 0x9dc69c9bf6c3591e9d5b968be68beed6c75816e5e10e3fad586d899c67c76476400f6abf0bdc90dd1b31⟩ (by decide +kernel),
  checkedHints ⟨29185296920795, 11, 0x201659819ea3d0e82e93694ee73d5dbcb00086098f89fe1f0ba93646bcec1f4eacb5⟩ (by decide +kernel),
  checkedHints ⟨29185296921235, 10, 0x6e2c3fe7e5a759d537c1a4c8b56c8dff05471659819ea3ab505dce7abb7961ac7248ba3433895da3e73236fbd85266930218263e27f87e0d91a9355acb529d⟩ (by decide +kernel),
  checkedHints ⟨29186236445339, 11, 0x8c3fb35f0a8e2cb3033d4756b33b237397961ac7248ba3433895da3c8d91ed6fef0679c66930218263e27f87e0d91b33aad65aef529d⟩ (by decide +kernel),
  checkedHints ⟨29193243722011, 8, 0x2ce9ae26eba91cdd743938bf76f291df0e2ec8007e7538fb2ebbdc9d5⟩ (by decide +kernel),
  checkedHints ⟨29220999905975, 8, 0x132307333f793b19d96f84be7135698ac6b4ec3604304c7c4ff0f56a2d7676468d5⟩ (by decide +kernel),
  checkedHints ⟨29224180581771, 7, 0x9b7b1ad879f6eb77b6259fd6e0b3001e7178acea4d7ed⟩ (by decide +kernel),
  checkedHints ⟨29226226027982, 8, 0xec3ebf159964c39d9db6f6a87fbd51b60cf93003cdac0bfbdd8bf6df5⟩ (by decide +kernel),
  checkedHints ⟨29226359196877, 8, 0x9eb99ff8ba544a79c637df27ed54b7ba6ece9b1bf7a3d8cc9d471d1d453b2751c00f516f9e9b23586df5⟩ (by decide +kernel),
  checkedHints ⟨29226359197123, 8, 0x58662acc44d3694ec6ab4dd8b19d93a8e007a8a7161a2d6fa9f5⟩ (by decide +kernel),
  checkedHints ⟨29227349835957, 9, 0x9ac69c9868f33685d1a3bf6e58d1b42ecfdccec5b2e54003e8591746ff3311ed⟩ (by decide +kernel),
  checkedHints ⟨29231595389671, 6, 0x26c637bdeb031aa385d3935a63003f7b7d88b5⟩ (by decide +kernel),
  checkedHints ⟨29231662498471, 6, 0x10b27c291fef65ec5f37c4b3ded0d4bc00f9ebc2a7331⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank57 : List ProvedWord := [
  checkedHints ⟨29235933479863, 8, 0xe74c5c7ebb068f4233ef626003e85a1b8c8b0d7b9⟩ (by decide +kernel),
  checkedHints ⟨29235935609783, 10, 0x10b13616d972b43bd1d80ab228cfb61bb979d4a7e44eca9d7615b17262bdcedb12b3e1f2764f50a2bd01d1326b27e76c2831f003dc3e85917f921b31a9d⟩ (by decide +kernel),
  checkedHints ⟨29235939804061, 7, 0x128157c000f917f921bdce8d⟩ (by decide +kernel),
  checkedHints ⟨29236185138103, 8, 0xb8f9fb1e74cb8bb263b068f4233efe8c007e75a1b8fb30d7b9⟩ (by decide +kernel),
  checkedHints ⟨29253116431931, 7, 0x418678d5aae54333d4ef46c21bc8c11d8420e007b09c7c6d0d39d⟩ (by decide +kernel),
  checkedHints ⟨29253233383607, 11, 0x142dafbe16cb95331be6731d8e8d7e47b746fc7626f8f986d938a76c8f6b9529fbd1dece8f968cc2b0e8fbd96f2c4339776cddb68c169e19d85f961b2d27d1cbbb149298fa3b0bf21a979776107003d85f9f8cc5391eda9d9ed⟩ (by decide +kernel),
  checkedHints ⟨29253250156727, 8, 0x56bc57c25333f317e47b746fc76309cef7ac4c797d9b586c352f2eec20e007b0bf3311ed9eda9d⟩ (by decide +kernel),
  checkedHints ⟨29253364941751, 8, 0xe900f7d6cd0ef47607353f793b19d93935eaec98ec0d1e8460e007d0dc57afb3dcc35⟩ (by decide +kernel),
  checkedHints ⟨29257431253901, 7, 0x238abff7cead8edfbb149f431aa7d1d05f967931d91d9003daae82df2757b9⟩ (by decide +kernel),
  checkedHints ⟨29257548202151, 7, 0x1224ea777ac5b6c2ced9c5fb26417ed3497c007a0b3db31a9d1ed⟩ (by decide +kernel),
  checkedHints ⟨29258833734893, 5, 0x7a1b92714711d45f97528af8c1d453b2751c00f51686f9⟩ (by decide +kernel),
  checkedHints ⟨29258833735111, 7, 0x2030759a2c6007a8b422d4eadf5⟩ (by decide +kernel),
  checkedHints ⟨29258839909799, 8, 0x56c763a22f994dd5d72bedd85c8c7c58c00f516622d7a6a4d79d⟩ (by decide +kernel),
  checkedHints ⟨29261761456311, 8, 0x16f18547286f116ac37b136a997478ce019ea38ec8ec801ed57788b598a4d79d⟩ (by decide +kernel),
  checkedHints ⟨29261959103411, 11, 0x210ce1acc667da2fb5ed972620b1adf14bcc6a768b61312bf27fe331a9d1eee432bb992b738d4eb0ddcb110d2b7a2c98e21d775f9992b7f89c746cc5d92a345f3b66a7bd1db3260a386738dcb61b0a3aa369208e72c549911fa385063e007b87fc686630d7d9ae785⟩ (by decide +kernel),
  checkedHints ⟨29261963201395, 8, 0x12d9bed80d1ce3eca2edcb75f62f80079c5d77d998c35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank58 : List ProvedWord := [
  checkedHints ⟨29261963201437, 6, 0x40ec801fecdf3ed7b9⟩ (by decide +kernel),
  checkedHints ⟨29262096894427, 4, 0x80079c7d9⟩ (by decide +kernel),
  checkedHints ⟨29431747987259, 6, 0x1506001e71c1bec9f5⟩ (by decide +kernel),
  checkedHints ⟨29432526442100, 8, 0x1116681898c156f057814176e76b2cc049e5bd8edd1ef526252e00af91c086098f89fe1f0282e8b5eed⟩ (by decide +kernel),
  checkedHints ⟨29443104835303, 6, 0x81a3ccdb96003ff9988b5⟩ (by decide +kernel),
  checkedHints ⟨29484058545614, 8, 0x24b6e2fb0eda8ed3d341aa360d4bc352f5de9b69b6e7a7cc6cf801f3d60541bb159d⟩ (by decide +kernel),
  checkedHints ⟨29487287880343, 7, 0x207fcc2b1ad3b0d810c131f13fc3d5a81f65a8b5⟩ (by decide +kernel),
  checkedHints ⟨29487781064859, 8, 0x20530146f89c585e5848e8ace58a494c7d1d8420e007b0fc68763dd579⟩ (by decide +kernel),
  checkedHints ⟨29488361016950, 9, 0xcf4de59bf2ed7fde6feee7673b0e29a47cbfa8c607eaefbd49894b802be470218263e27f87c0b3d4068b5eed⟩ (by decide +kernel),
  checkedHints ⟨29488362032758, 9, 0x9e59bf2e93ad7fde6fece7773b20fdc1edfac1a70fd6f4e29a4749d82cf98d9f49d03f72feaefb02c9f5bd36d36d8086098f89fe1ec293b3d4068b5⟩ (by decide +kernel),
  checkedHints ⟨29488616511881, 9, 0x8abda5fbf1f7d3b128de36c91fb06ef476544047f4a8ac174f8947262a9c1a576adf0af51ce2e66a7c58dd2731308e91d15b2ae9fb498751f870a46397f13cc9e7178fb69f5⟩ (by decide +kernel),
  checkedHints ⟨29495743595191, 9, 0x12a16be333b6dbef69bf6e2985635a719b23d61b24b3bed0e4676232e6061c4fb27d6f4086098f89fe1f7db9355a8b5d9d⟩ (by decide +kernel),
  checkedHints ⟨29495745675831, 8, 0x4cba1fc0e98c5635a719ac360568c1c668656e1c801e336855a8b5d9d⟩ (by decide +kernel),
  checkedHints ⟨29495745692342, 8, 0x26229feebdd35d6db6df7b4dfb6966158d69c66b0b0da0607233b183801f43935855a8b5d9d⟩ (by decide +kernel),
  checkedHints ⟨29495748267579, 8, 0x4db3aacec8ffb4da9ced3260d97dcb82fde8df8ef28ee8cdb421bc8c11d8420e007b09c4daff6f75⟩ (by decide +kernel),
  checkedHints ⟨29495839747351, 11, 0x2d5343f3764c76edb0deebb605342ce68ce63a8ec29f31d47b9ac2c1fd3ad51b11d83f2f7121b9bfbb9d9cec1d9d953d1b0a554ebbc1b7c9b28d23e5f5a743f586c277818a4c91c0593da9e1da5dda126cc474954c90fd8c60cb7ccb80c9d093691893c0b7f87a1fb7121bbccb5eed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank59 : List ProvedWord := [
  checkedHints ⟨29495840795671, 9, 0x4c266183fa23b51bd961f97b8e6feee7673b451b0b0d84ee5b49f40dc8f239777818a4c91c0593da9e1da04304c7c4ff0f43f586e3bccb5⟩ (by decide +kernel),
  checkedHints ⟨29495856847511, 10, 0x3b3a6f8478cfaaf697efa763c99e4d85d89ced97bb9d831b16640cf343287935a7158d69e26b0ec586e58fe8d85e588ed05916996298c43fc52849628d28c015f23a0e714fa3810c131f13fc3e26b0ec55af75c9d45d⟩ (by decide +kernel),
  checkedHints ⟨29495873562807, 9, 0x42af697ece7d8618650b4fcc773584276c367966c8ff965b49f40dc8f239cd796682b9cec086098f89fe1f735855af4da9d⟩ (by decide +kernel),
  checkedHints ⟨29495873596951, 9, 0x2ad3041c32868e1a3dcd61e5fb09d8219e5b9b539ddcedd461c4f26a6dacdb96d27d03723c8e04304c7c4ff0f6136bdd55acb5⟩ (by decide +kernel),
  checkedHints ⟨29495873620631, 9, 0x20c30b4e1dd086796ec29ceee7640c328ac6b4ec2c372da4fa06e4791c086098f89fe1ec2ad7bacb539d⟩ (by decide +kernel),
  checkedHints ⟨29495877747383, 7, 0x85a6ad3158d69d86c086098f89fe1ead45a8d5d9d⟩ (by decide +kernel),
  checkedHints ⟨29495877812887, 8, 0x65a60346ad439c9d8ac6b4ec3604304c7c4ff0f56a3545acb5d9d⟩ (by decide +kernel),
  checkedHints ⟨29496228671579, 8, 0x1589828f62c273b65ee37b184476f2d4186541631f44b084ec1664afa0f314926191d07a1051c9799f48e8ada8c00f89b42c371d8f75⟩ (by decide +kernel),
  checkedHints ⟨29496236774043, 8, 0x20146f89c585e5848e8ace58a494c7d1d8420e007b0fc68763dd579⟩ (by decide +kernel),
  checkedHints ⟨29499084115175, 7, 0x8aa2a7d13bd6086a2a2b3b2751c00f516845abb595d⟩ (by decide +kernel),
  checkedHints ⟨29499351903463, 6, 0x5f26ac7528af8c1d453b2751c00f516845adf5⟩ (by decide +kernel),
  checkedHints ⟨29499351903469, 5, 0x7a1b92714711d45f97528af8c1d453b2751c00f51686f9⟩ (by decide +kernel),
  checkedHints ⟨29500400223539, 9, 0x2071aea0dd9af65c981a388d388526cf801e234e33116b5d61a9f5⟩ (by decide +kernel),
  checkedHints ⟨29501104205006, 6, 0x15433e4c00f36b02ec579⟩ (by decide +kernel),
  checkedHints ⟨29501228977351, 7, 0x950e926a2d36dcef7adcc6f4a307514ec9d47003d4544b0d16a07d⟩ (by decide +kernel),
  checkedHints ⟨29501237104078, 7, 0x1813206d54b7ba6eca5e5f4a30928e0f23a0e764ea3801ea2c0a83586df5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank60 : List ProvedWord := [
  checkedHints ⟨29501237374155, 6, 0x2ad259c2dfabfa3b0f9aeaffd262c6764ea3801ea29c586c8d⟩ (by decide +kernel),
  checkedHints ⟨29501237374158, 6, 0x16a994bcbe9461251c1e4741cec9d47003d4581506bb5⟩ (by decide +kernel),
  checkedHints ⟨29501245922422, 9, 0x44e4c176e76cbd8049f1db4dbd1ef526252e00af91c086098f89fe1f0282e8b5eeda9d⟩ (by decide +kernel),
  checkedHints ⟨29501471862091, 7, 0x11d93ded36df31bd2bc8c11d453b2751c00f514e2836fa9d5⟩ (by decide +kernel),
  checkedHints ⟨29501471862094, 7, 0x70a837d0663469461251c1e4741cec9d47003d4581506aaedf5⟩ (by decide +kernel),
  checkedHints ⟨29501474088359, 7, 0x5259850f4a70ce13b3b2751c00f516622d61a9f5⟩ (by decide +kernel),
  checkedHints ⟨29501474088365, 5, 0x8cc9d471d1d453b2751c00f516f9d5d⟩ (by decide +kernel),
  checkedHints ⟨29501488639207, 8, 0x2b6317265d6fac73bd797ec2765d30d757adcee3ac2e9800f2eabd526df516b31⟩ (by decide +kernel),
  checkedHints ⟨29501488639213, 7, 0x868c6c6003cbadf2bd77adf5⟩ (by decide +kernel),
  checkedHints ⟨29501488639431, 8, 0x46d2eef950cdac737d4eaa8d9395abee237c9ef6801e6d6facc45aaaecb5⟩ (by decide +kernel),
  checkedHints ⟨29501488639437, 7, 0x12d923f60ddaf2693cc007a0dbe65aaaedf5⟩ (by decide +kernel),
  checkedHints ⟨29506485912503, 7, 0x992630ef6afb4a760839b68ba76f6801f7dac3bcab5⟩ (by decide +kernel),
  checkedHints ⟨29506516419511, 8, 0x6831865c98593c076e22bdfaef8a61a3868fd3b432c6007801fd3b4371917b9⟩ (by decide +kernel),
  checkedHints ⟨29506518549173, 8, 0x1020a4ba1564561bb96259b24c2b797d0519f01d15ed4fb314ccaeafee98c3bde9ec2831f003dc3d050ab22ff331⟩ (by decide +kernel),
  checkedHints ⟨29506519466935, 6, 0x9ebf3ded98df7640c20e007b092ecc785⟩ (by decide +kernel),
  checkedHints ⟨29506521301943, 7, 0x4f89ea4c2c9ebdb1da107003d8606f0b31⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank61 : List ProvedWord := [
  checkedHints ⟨29506522448309, 8, 0x15ee6034799a828efdb965a4c57a003d05917f9988b5⟩ (by decide +kernel),
  checkedHints ⟨29506522743709, 7, 0x2039ae4cb498af4007a0b229d5fe7b9⟩ (by decide +kernel),
  checkedHints ⟨29506535719845, 8, 0x788c5c9b0c8f586e658a494c7d1d86c7d820e6da2e9dbda007df6b0fc55abb5⟩ (by decide +kernel),
  checkedHints ⟨29506540438429, 7, 0x9fbb05d3b7b400fbedbe7877b9⟩ (by decide +kernel),
  checkedHints ⟨29506544632759, 8, 0x844e53ec37da1ce4eec7683cc451ad3b0c8f586ee5a0647732a7253c57deb7ded36dbeee5b49f40dc8f23a0fb061bd6810c131f13fc3fa7bb0f0aad7b9⟩ (by decide +kernel),
  checkedHints ⟨29506546467767, 9, 0x109661ce4eec7649c1f02d3b0c8f646b0ddcb69653fc26bdb1db03b64d33f90c60ec2107003d86878591aad7b9⟩ (by decide +kernel),
  checkedHints ⟨29506549842871, 7, 0x425935f0e727763b531a8647b72cc9a67c9af8fdfd18c1fa74007f4ed0f0aad7b9⟩ (by decide +kernel),
  checkedHints ⟨29506656928219, 9, 0x8700ef9119d5d9fb99dcf76b49a3180efd77b1acbe02c9ed4f003d0538c8a757f97ed⟩ (by decide +kernel),
  checkedHints ⟨29508579840871, 9, 0x61b3284ac237e8439ce6c76bd67ce77a1e653d3b671fc6c6ecb5531dae18f115ec36fd6d058972aa553fff53acfde660cf4223b068f4210c00fa1b8bc739aea2d7b9⟩ (by decide +kernel),
  checkedHints ⟨29508580369771, 8, 0x12b678bb8befeb61db01c98ee2f7b3b010c26a2b0d1c00f09b4263bb15e739⟩ (by decide +kernel),
  checkedHints ⟨29508720083419, 9, 0x7626ed99be0c857c4660c64368af7eb6d2cd1223bd8d65f003ce2f1ce7f9aea75579⟩ (by decide +kernel),
  checkedHints ⟨29736584682733, 9, 0x43df37657adaf6fdb424d3904d5399aa6db7c9964e127bf7b2c52537d829424a323a0f097c9896779b93fc54cf9d380b27b53c00fb3f784b0a72bd7d9⟩ (by decide +kernel),
  checkedHints ⟨29747704829671, 9, 0x126ccf89894c164fc3fbeb6ed6f3266921059a47c1c23918ea8cd636a5e07d0c0da1b82a8d⟩ (by decide +kernel),
  checkedHints ⟨29766563004718, 8, 0x325dc7d41ad906ec253fa38168486d28c21c0a8ac647003e05a1b89ae9f5eed⟩ (by decide +kernel),
  checkedHints ⟨29783856214381, 14, 0x611f5f64e60bad099543f4aaa6f6abdd7590999ad9f00ccf09b8d0d3506df1ea1fba367d7edba1e0dbe553ddfc86a0c855abddd27b990a2a1a7bbc24855ab436c94fdb77b35ec2a3975b97f462a397521525997521b8c991930127ea5e5d6e307f6cff6dbf687f623b6e30aca8acfd090a11242c76f36ed6e9b60c9c928ac326074768fb4e0311eb3c33b4784d090d8a4888e314c59dd1cc5e638ee62598478a784a2b5a4d895928633a92152e453cc9831bd38311915fa3c47da71d19c21436a74b1b14c049f64f327c2686e25d5f906dc9d9edb9d⟩ (by decide +kernel),
  checkedHints ⟨29783872975214, 8, 0x1589b48c369ee3425d41b61584a6b553935ab6cb77b06ec68e63f4f9946d1e8486c2474561418f801ee1f43712ea6bab1⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank62 : List ProvedWord := [
  checkedHints ⟨29792339169646, 8, 0x1198d559b5fddca2c62b1d56e27f5e466671eb02c9694f8c8e3d40093c0f003c7ac0a7c9f5eed⟩ (by decide +kernel),
  checkedHints ⟨29798858818343, 7, 0x22851b663b2e4dd7de1b8a5cbed63347a15eac639abc36307003e857aab5f66b9⟩ (by decide +kernel),
  checkedHints ⟨29800805766887, 11, 0x3b3e2f7c6c4ca955aeb55eda798fbfa7eeb517f7d5decf7adecbe03cd93a57c5476b5a151b18b3c1c60fad40593da9e007eb5a1d8bf551a93687705⟩ (by decide +kernel),
  checkedHints ⟨29800822540007, 9, 0x45d6a2fef67b22d46fbe4c618c1c7a8593f5b60078f5a151b43a93705⟩ (by decide +kernel),
  checkedHints ⟨29800822540142, 9, 0x5aa635576537f663b46d814f526b4f6f7fba1eeebe2be3d32518c1d847a8f58b7ef33003c7ac0b42a35269f5eed⟩ (by decide +kernel),
  checkedHints ⟨29831192555883, 6, 0x10223f47a1e1f6447956db60a0c7c00f70f38c8ab1⟩ (by decide +kernel),
  checkedHints ⟨29835488401127, 10, 0xe1fe675cf2aa77be1f61db51dba1984b131f74db81d951819568d840ca1a3b0ac6851d1f8eaefb7c4d491d1d86853c7577d841c00f61a1563312ea07d91705⟩ (by decide +kernel),
  checkedHints ⟨29839690789229, 12, 0x41420db4d4eb797bd1b3ebf6d844cbbb72c0badb24348535ec1bb0aaa6f675daaf606fbb5bf5f74db064e49b962922238c5316774731798e3b9896611e29e1242a2b886249aa3c241b4ed1cca368f0911486c443c8f348a8f8940c67ba72c9d4784854b828cf4e2e4fa3c470a0c7c00f70f8488b71a12ea435b99ed⟩ (by decide +kernel),
  checkedHints ⟨29839707500909, 10, 0xa535337af59410fb4fb97d106f39ff858fbba77fef87da23516cf975215626bd837621367f2af0fbcebb6d94263efd7dd36e28c0c9ed390d8223f47b8d0975949cc7e9f328da3d090d848e8ac2831f003dc3e86e25d562a35b99ed⟩ (by decide +kernel),
  checkedHints ⟨29839764561133, 8, 0x156fc1efba8c52420f097c9801f09614e40fabd679⟩ (by decide +kernel),
  checkedHints ⟨29839774085485, 11, 0x1b69a9a76d41b746f97bf6d9627ddd3bff7c3ef8a65ac8bf03485589af60dd8b0efdf1a3a7e28cb130095fa3b470447e8e42d0bb3a5bf24848e42a2b2166bc9a19da385063e007b8790b42b181aa35b99ed⟩ (by decide +kernel),
  checkedHints ⟨29839782450023, 8, 0x198602cdd931dfb5daf730a3eb50cf979c8fb475890d8223f470a0c7c00f70f58cc645eed45d⟩ (by decide +kernel),
  checkedHints ⟨29859391805159, 6, 0x1d2302a88decb0c1c00fa1f5d4e679⟩ (by decide +kernel),
  checkedHints ⟨29859609843431, 5, 0x20c1c00fa1f5dd5d⟩ (by decide +kernel),
  checkedHints ⟨29861723772647, 9, 0x8664cd2420b348f83847231d519ac6d4bc0fa1e9a07d26d55d⟩ (by decide +kernel),
  checkedHints ⟨29863404681579, 9, 0x15c9a8477fb2eefe7b67fcc74733fb69ec111fa3b3fed0bf3c3eca1b926fce550cfcce3954fb6db61c477fb2eefe7b42ccd3b4580b27b53ccfec2831f003dc3da74e2fcc8ab1⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank63 : List ProvedWord := [
  checkedHints ⟨29866403142187, 11, 0x81b34af6eb517f7d5d8af71db2631773b641f36cad523f60dd87267cdc54713fa0bef7b982a3b33dc54fe8714f491d38659d56eccf71d8d4ec3926d5bd4705f7f462a3dc54fe88d8b46d1c17db4ec392b13747746ca4196f997243b2cc05a5e64fe27f87dc7627c9aeb75d9d⟩ (by decide +kernel),
  checkedHints ⟨29867315103274, 8, 0x4e18caf36c2b64f2037b2c6aa1c4d55d9184e5820e007b0fc686794e705⟩ (by decide +kernel),
  checkedHints ⟨29867394466531, 8, 0x129fbbf7e8799a7b7bfdd7761863071ea164fd6d801e3d685db7a68d5⟩ (by decide +kernel),
  checkedHints ⟨29867444803239, 7, 0x1b298d8bb28dbf49c52e5f6b19a3d0ec6b26307003e853956afd705⟩ (by decide +kernel),
  checkedHints ⟨29867552806599, 7, 0x1793b3e9630d1d390df54c703446c007c0d4e6628d705⟩ (by decide +kernel),
  checkedHints ⟨29867700655335, 9, 0xe1fe67d1e553ed4ef7c3ed4762a375d5df63bf6032ad1b081943476158baed0a1d1f8eaefb7c4d491d1d86853c7577d841c00f61a1562ebb3191705⟩ (by decide +kernel),
  checkedHints ⟨29867700657389, 7, 0x1f9e66c63a3f1d5df6f89a923a3b0d0a78eaefb083801ec342ac4e7645⟩ (by decide +kernel),
  checkedHints ⟨29871674825797, 8, 0x21c4c29210784be4c00f84b0ec546cf2fbd⟩ (by decide +kernel),
  checkedHints ⟨29871789966263, 8, 0x1072642b95a1de8ecb86bd684e771d67930b6a2fb4574f84967ce8ca859f46f400f5ede84855ea2d5b9⟩ (by decide +kernel),
  checkedHints ⟨29871876152557, 7, 0x1026a9aa29210784be4c00f84b0af54e679⟩ (by decide +kernel),
  checkedHints ⟨29871976815853, 8, 0x43466ef446f65852420f097c9801f0961f9d4e4e7679⟩ (by decide +kernel),
  checkedHints ⟨29872776034487, 11, 0x205460cef3a33edd7da18cc2f3b9d69b406c46f65c91fc3f99d7f3ba1873ab5579d2dee9bb3979b0ad5f8785f2f7dcbcdcaad561b67476514c23828af83f2f467dbafbe6303285992be839e6cc516924a691e49028c28ae91f0769ac39d4447f960049e07f2f467dbafb1cc7d1d49da0a7ca63e8ed3586e8c5a394b802be470d1c00f69ac3f1ceb42f3afd539⟩ (by decide +kernel),
  checkedHints ⟨29872863707879, 7, 0x68b67f18e3ad15d3e6b6843003e84ba90a2d5b9⟩ (by decide +kernel),
  checkedHints ⟨29901644367627, 8, 0x10cacce26343911eeea6bccc0079c645a1a635fb705⟩ (by decide +kernel),
  checkedHints ⟨29901657738810, 7, 0x15d4daa839da1a39ceeab55764da86fdd18c345841c00f6138d0d39deed⟩ (by decide +kernel),
  checkedHints ⟨29901860765998, 9, 0xb5730199e05d5d5eb75746c564c2c9e4d4db4647003e055ebabb754f9eed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank64 : List ProvedWord := [
  checkedHints ⟨29903985267559, 9, 0x40fa311686e58547003c45a1216bad72dc9f5⟩ (by decide +kernel),
  checkedHints ⟨29903997841766, 10, 0x13fbbe3ecfb7abd911d0642ac5bbd9af60ddb48c369ee3425d615cc7e9f328da3d098fb21b0093e876b74db091d1585063e007b87d0975b8ac5b9c9d⟩ (by decide +kernel),
  checkedHints ⟨29904115298669, 13, 0x102869af8f6b906de5ef46cfafdb7798367d11b88a169765da996ffc652c9eca89bb17f736b9ddff98baf9952aa9bdaaf664e8217576d96ef66bd83763c547c024fa111485e6ddadd36c193926e58a4888e314c59dd1cc5e638ee62598478a78490a8ae218926a8f0906d3b47328da3c244521b110f23cd22a3e250319ee9cb2751e12152e0a33d38b93e8f11c2831f003dc3e1222dc684ba9f56e6b99ed⟩ (by decide +kernel),
  checkedHints ⟨29904132075884, 11, 0x54d3f1ee8df2f67d7edb3fbbe3ecfb7abd911d0642ac5bbd9af60ddb48c369ee3425d615cc7e9f328da3d098fb21b0093e876b74db091d1585063e007b87d0975b8ac5b9c9d9ed⟩ (by decide +kernel),
  checkedHints ⟨29935982087397, 7, 0x9b463a3b09afbf2c9aa083befa6da655c5f754626a135003e6aefbeb0ac705⟩ (by decide +kernel),
  checkedHints ⟨29936097236711, 9, 0x10c93529eb511b51b18b3c1c60fad40593da9e007eb5a1d8cf3d3705⟩ (by decide +kernel),
  checkedHints ⟨29936114009966, 7, 0x20fb567de2fb2518c1d847a8f58b7ef33003c7ac0b42a3679⟩ (by decide +kernel),
  checkedHints ⟨29936162271925, 9, 0x86a6be7626c6ca856ebae4b3298e13b10e72778bdfa4c4478566b1c922e8d0ce25768f7cec4be446f658e8ef2711e15810c131f13fc3ef94e55a8d529d⟩ (by decide +kernel),
  checkedHints ⟨29936163292053, 7, 0x365e9be0499ac668f7cd0860e007d0df2ad6876b9⟩ (by decide +kernel),
  checkedHints ⟨29936163305261, 8, 0x184a37c98c093358cd1ef9a10c1c00fa1be55aa8d9e705⟩ (by decide +kernel),
  checkedHints ⟨29936164287917, 8, 0xfcfb0f7d656f8dfa79dab2a6542b615aa354498fd6d972bedd94c724b68f8a711dac668f7cd0a488f8e8f42307003e86f956afd5e7705⟩ (by decide +kernel),
  checkedHints ⟨29936164288301, 8, 0x2469aca9950ad8a63925b47c5388ed63347be6852447c747a1183801f437cab57eaa3705⟩ (by decide +kernel),
  checkedHints ⟨29936164304437, 7, 0x73b3298e496d1f14e23b58cd1ef9a14911f1d1e8460e007d0df2ad53929d⟩ (by decide +kernel),
  checkedHints ⟨29936164344373, 8, 0x59d9a71d950adfa4c1266b19a3df343b12f911bd96183801f437ca72ad6b9fed⟩ (by decide +kernel),
  checkedHints ⟨29936164349741, 8, 0xdf1aca856ebad7c6093358cd1ef9a10c1c00fa1be55acf2a3705⟩ (by decide +kernel),
  checkedHints ⟨29936164352669, 8, 0x105ccd8d950adbd26093358cd1ef9a1d897c88decb0c1c00fa1be53956b236b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank65 : List ProvedWord := [
  checkedHints ⟨29936164353581, 9, 0x4fb3423d8ab50add7586c5d97eda36c093358cd1ef9a1d88307003e86f94e55acf2a3705⟩ (by decide +kernel),
  checkedHints ⟨29936164369076, 8, 0x1bec5fbf246b2a6542b75d7c53a6392568d03358cd1ef961d8d08be60511bd971dcd28c60ec281801f02d0df29cab529d⟩ (by decide +kernel),
  checkedHints ⟨29936170571495, 5, 0x10007bf54e705⟩ (by decide +kernel),
  checkedHints ⟨29936170587829, 6, 0x11cc77ca7332c3a3801f7ca72ad705⟩ (by decide +kernel),
  checkedHints ⟨29936214475703, 7, 0x1a0e83b668762698bd485a18eb05b517da2ba7c21801f43715ea2d5b9⟩ (by decide +kernel),
  checkedHints ⟨29936243776398, 10, 0x89463d687567623603638a74233ad3bb961b4e3d615fcbf89b218d1e0e3d42c9f57fb19ec2831f003dc3c7ad0ac55ae4ecb5⟩ (by decide +kernel),
  checkedHints ⟨29936297784229, 7, 0x21a33afa093358cd1ef9a15ea269a5f16d05b66a860e007d0df2bd55af35⟩ (by decide +kernel),
  checkedHints ⟨29936398447015, 7, 0x82d95aae573266921059a47c1c23918ea8cd636a5e07d0bcef35⟩ (by decide +kernel),
  checkedHints ⟨29969669470571, 10, 0x2124e28cd9448ce282dcfafc92f73ddace6623bde95fee9ffb323011c628223f4738a0bc3ed259ca4d0538d4fbb6de519a482395fec1cce8ce064fbde85063e007b87a0a7159d5880dfed⟩ (by decide +kernel),
  checkedHints ⟨29986256548173, 10, 0x10f2384a8fa10a23684fafdb6193589c9660d6768f0cf4213b21b1d1fa5486123c2446a2bbc9aa8ea033f11f12be7857ce8c54706784854b828cf4e2e4fa3c470a0c7c00f70f8488da1b8cf690d⟩ (by decide +kernel),
  checkedHints ⟨29986577223286, 9, 0x10f2cdf9749d21d39ddcec92ceb7a92cd02d6f77b4db7a9312970057c8e04304c7c4ff0f815275268b555d⟩ (by decide +kernel),
  checkedHints ⟨29990832244171, 7, 0x11c567c3a3019ce3abe8007e8e9c40559d7ed⟩ (by decide +kernel),
  checkedHints ⟨29992860649191, 6, 0x4055b9f3318dec003cf9988b5⟩ (by decide +kernel),
  checkedHints ⟨29993540006971, 10, 0x11a9867e4f83340515fbbef663da4eda9356adbd8ced2b62a1e53e14c3a73632a38339e93ca7074e2a3833b6f43841636270d2609312781e04304c7c4ff0f6de80aad46ad2ec1f705⟩ (by decide +kernel),
  checkedHints ⟨29993540036188, 9, 0x26d1cc4c056f02df263b63b1ad91251fb6d15fb71f643d828f12fcb0c8f349e93ca7074e2a3833c0b7c9c938a388f02fcbd49894b802be470218263e27f87c0b7c80a63a95705⟩ (by decide +kernel),
  checkedHints ⟨29993540036204, 10, 0x404c4adf3e02b0d15fb71f663d90f60a35f28d467763b1ad8147897e586479a4f49e5383a7151c19e05be4e49c51c47817e5ea4c4a5c015f23810c131f13fc3e05be40546a95697705⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank66 : List ProvedWord := [
  checkedHints ⟨29993540036212, 10, 0x80c0be0ac29f05adf263a33bb1d8d6c0b501457edc7d98f74bd8fc9d47f6e8a5a5c9ce4ff2f7c80a73b8dec147897e586479a4f49e5383a7151c19e05be4e49c51c47817e5ea4c4a5c015f23810c131f13fc3e05be40516a43a95705⟩ (by decide +kernel),
  checkedHints ⟨30031969529162, 6, 0xa1294fc64c58d07191da740593da9e007b4ec0a71⟩ (by decide +kernel),
  checkedHints ⟨30031969658181, 7, 0x2b3f30e8ecffa259de6e4ff1533e74e02c9ed4f003ecfdef9988b5⟩ (by decide +kernel),
  checkedHints ⟨30034231325398, 8, 0x1083eece80db9db2f7b3cf673131841c00f6101bbd60fb2d54fd⟩ (by decide +kernel),
  checkedHints ⟨30101776373479, 9, 0x1743308c8e615898fba6dc0ecf1d3c7562bbec0cab46c20650d1d8563428e8fc7577dbe26a48e8ec3429e3abbec20e007b0d0ab1989756ed⟩ (by decide +kernel),
  checkedHints ⟨30101776381221, 9, 0xb07cc6a69ac685b641bb35ec3ca33eb1a14c7d84ed593524a15869b7f137c4d491d1d868581a746c53323d0a746164fa15869b6323fd1b0c8f6107003d868581ab198dd5⟩ (by decide +kernel),
  checkedHints ⟨30102241941223, 9, 0x126cdc8c0b03f7d993349082cd23e0e11cba88c75466b1b52f03cbad0d0a4da07d⟩ (by decide +kernel),
  checkedHints ⟨30102246135527, 10, 0x40c28c9f8eac66283daefb032ad1b08194347615898fbc63e86a49869b6f89a923a3b0975191c68d869b6107003d84baac66342f4d6ed⟩ (by decide +kernel),
  checkedHints ⟨30102248232679, 7, 0x101a3d0a63ec003cbad0b3103ea4d⟩ (by decide +kernel),
  checkedHints ⟨30104791951597, 8, 0x9a667d1800fdded0df3713e48fd⟩ (by decide +kernel),
  checkedHints ⟨30106921441835, 8, 0x4f1311223622719f44dc7624bd84288d860e007a26e3b13e767579⟩ (by decide +kernel),
  checkedHints ⟨30107767935175, 7, 0x16af99abea3511b714daa84c9849ebda007c8d46bb17ed⟩ (by decide +kernel),
  checkedHints ⟨30110097872615, 8, 0x40655a361032868ec2b131f629261a6dbe26a48e8ec3034107003d8606ac66207d⟩ (by decide +kernel),
  checkedHints ⟨30112075486405, 7, 0x220799621ce4edf1352474761083801ec2b17ed96afbd⟩ (by decide +kernel),
  checkedHints ⟨30114177585723, 6, 0x78a65b511b92cc007db538ec4f9⟩ (by decide +kernel),
  checkedHints ⟨30168092904811, 7, 0x4fc6ed4f9ced976ae57dbb446043003e864501aed5b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank67 : List ProvedWord := [
  checkedHints ⟨30168335268679, 6, 0x402c9ed4f1dfec3841636270d2609312781ed3b31⟩ (by decide +kernel),
  checkedHints ⟨30168625780381, 8, 0x13499aa83554e55abb35bd9646194a1614e6e5b68cb7d8446d46f65e4314a7838c1e12c229210784be4c00f84b0d0a72ad679⟩ (by decide +kernel),
  checkedHints ⟨30168750247483, 6, 0x202831f003dc3ce3757d9⟩ (by decide +kernel),
  checkedHints ⟨30169048419559, 6, 0x10036845b6508eff783d8430e1058d89c349824c49e07d080d1ed⟩ (by decide +kernel),
  checkedHints ⟨30169366801645, 8, 0x45b25b2e55bbd91fb42ccc4742a36e49c51c47f96307003e86f901646fb6f35⟩ (by decide +kernel),
  checkedHints ⟨30169400225131, 7, 0x104ced923f7cc6c2e29faa318611d1587082c6c4e1a4c12624f03e84857e5b9⟩ (by decide +kernel),
  checkedHints ⟨30170273239911, 9, 0x2119831bd2e14c547b8a24b887ff446e98c431eb3be8d0ced1e8486f0b8a7ea8c618474561c20b1b138693049893c0fa1b888d9e6b9⟩ (by decide +kernel),
  checkedHints ⟨30170294088046, 7, 0x106d3975856314c531f13ec9f4db0a0c7c00f70f2eab1d5d⟩ (by decide +kernel),
  checkedHints ⟨30176487674277, 7, 0x7bbfd3e2eedd6c731fc40546bedaadbd8a35f16cfb76003ef9baa8d76331⟩ (by decide +kernel),
  checkedHints ⟨30176488247479, 6, 0x88cc1326127af6801f2376331⟩ (by decide +kernel),
  checkedHints ⟨30176500255973, 6, 0x34c8cf82a341c9a841cdb4e28d3ef4e02c9ed4f003c9aec2b1⟩ (by decide +kernel),
  checkedHints ⟨30176500810679, 6, 0x564671727c4c9849ec2bda107003d8646ab5⟩ (by decide +kernel),
  checkedHints ⟨30176518293307, 9, 0x39d98dfa0ce1f31b2ae7589c8e5fe8f0ac2831f003dc3fe34322b72ed6b9⟩ (by decide +kernel),
  checkedHints ⟨30176552748603, 10, 0x13e666aa1c5d99eb071727c4c9849ec271e6ddad8c272c107003d87e3432353976a1bd⟩ (by decide +kernel),
  checkedHints ⟨30176605505383, 4, 0x1000f46b31⟩ (by decide +kernel),
  checkedHints ⟨30176634998215, 7, 0x2a6467c151a0e4d420e6da71469f7a70164f6a7801e4d76158cb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank68 : List ProvedWord := [
  checkedHints ⟨30176635061710, 10, 0xa9ffc7c531ac5068d58defbb6da983958bf7793b664eb261a97cb1ed526a6da311815c20fb540593da9e007ed56141ab11aaa7ecb5⟩ (by decide +kernel),
  checkedHints ⟨30176682448615, 6, 0x105ed81d8c1c00fa191a8d539⟩ (by decide +kernel),
  checkedHints ⟨30176682456493, 7, 0x85b2ec96ca3556a18cfbbaad4f89af931aad6d972a284c684ed3269223e3a3d08c1c00fa1be51aab5f6d⟩ (by decide +kernel),
  checkedHints ⟨30176682456877, 7, 0x88d717dacfb91b1426342769934911f1d1e8460e007d0df28d55aa8d⟩ (by decide +kernel),
  checkedHints ⟨30176682517405, 7, 0x2419dd6972775b6db7dec97db98c5b6c7d94283427781d64e58c9a8b6d8fb0c1c00fa1be506ab531d⟩ (by decide +kernel),
  checkedHints ⟨30176682521245, 8, 0xa8a65d6db6a737dec97d850ec64684ec5f2237b2c307003e86f94e606ab531d⟩ (by decide +kernel),
  checkedHints ⟨30178594739047, 9, 0xae181dfb70c57ab3ecfa311686e5821801f4223485ce5576ba8b5⟩ (by decide +kernel),
  checkedHints ⟨30178740579607, 9, 0x201376527ec37b76d98ec048f71149b3e2da6db7dd868e13b69dcb693e81b91e470218263e27f87b0dc4dacb5eed⟩ (by decide +kernel),
  checkedHints ⟨30249039484573, 12, 0x144cef15fce99627855dbc1c3febfc7cffadfc0fffe30a62b1ad3cb599d9eb2351ffbbef75bfb61b011650db0ca7ff819e06bcfb9ccf59dfbf3fed3ac5eda6de8f703b01d9303e77d810c131f13fc3fa766767aece87591b2d55a9d5⟩ (by decide +kernel),
  checkedHints ⟨30249933931757, 9, 0x7873377b6bdfb580b309ad6f5076149083c25f26007c2587e757aa73c3afbd⟩ (by decide +kernel),
  checkedHints ⟨30251392965869, 7, 0x856f426ab199ec111fa385063e007b87ac57ae0afbd⟩ (by decide +kernel),
  checkedHints ⟨30251846540525, 8, 0xe319b4dd90ed878bb2d56d7b2daecb7965d1d6f4db629210784be4c00f84b0a0d91539e1d⟩ (by decide +kernel),
  checkedHints ⟨30251850733283, 6, 0x1f4875f4c9b092df1c49abc8c11c00f38f0a1d539⟩ (by decide +kernel),
  checkedHints ⟨30251913644261, 8, 0x10ecbc7daed7b005de5f26babaf136d879eff77c7d852420f097c9801f0961d8eaeaf5e1d⟩ (by decide +kernel),
  checkedHints ⟨30252509239015, 10, 0x40c29cececceccfd8cef276367606f9ff7b2de5cce60c34ba4d57b733d85265b49f40dc8f23c26a8c147546f4e3a3c470218263e27f87c25869778581a9ca55⟩ (by decide +kernel),
  checkedHints ⟨30257159638646, 8, 0x2749e9fbfbfb40c4c60ab782bc0a3d4fbddced6598093cb7b1db73fbd1ed4a8cf8696e30f23e9fba9312970057c8e3d4a2988ce74e00d2fb27e9fa04304c7c4ff0f1eb0282e8b5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank69 : List ProvedWord := [
  checkedHints ⟨30259148619943, 8, 0x80b5babbd486ee58d8f28f7add5fbfef7ac824cffe66003d05dea7ce8d16b31⟩ (by decide +kernel),
  checkedHints ⟨30260297653339, 11, 0x288c8be68906eefb6366e758a344737f44fed6fd82df5eff757d88b3448c34e73a8cefb6d353ebfeec389fb6e8fb33f7b3b246888c27d91b6c8377cc7cc7659aa4fd2b91b1972fe15d125bec8df6dee6b7eed8dabcc4bcebe33b7d43999fbd9db90ceffaf3b641bbf6ec44dcfefd7dd36dc8f98c22cf0748e30719dd5f6ba36338593e6fe8012781e33a2e9d37f400f19dcea8991b7d7b94e7f9⟩ (by decide +kernel),
  checkedHints ⟨30260679555862, 8, 0x16d67fcb8fbd9ee3b6dee6cc689b882fd9f5ff5f14c924ca368e8921b0926f173a4dd97183a470a0c7c00f70f44dc4dacf6a4d⟩ (by decide +kernel),
  checkedHints ⟨30260689241015, 7, 0x20bce47da3e0dd9d21bd9cc1418f801ee1e9364598c35⟩ (by decide +kernel),
  checkedHints ⟨30261509238222, 8, 0x105359b66db73fda0ec5ee6fcbdceca76caba7ed261d47e1c2918e5fc4f3278f6d36f0afbd⟩ (by decide +kernel),
  checkedHints ⟨30262834562285, 8, 0x12b27035db637b1eec093476ed6cbb6ac6369e1585063e007b87ac57ac0dc1639⟩ (by decide +kernel),
  checkedHints ⟨30271708665575, 7, 0x2285e5ecbaa318389fb5461d380b27b53c00fbdef429ca8d⟩ (by decide +kernel),
  checkedHints ⟨30271926703847, 6, 0x2fa31f6c2f618389fa3594faf7a007f4ed0a8da5d⟩ (by decide +kernel),
  checkedHints ⟨30276220627161, 7, 0x950cfb617b30a7e940c6a8f420bb834183801f430bb2365a9d5⟩ (by decide +kernel),
  checkedHints ⟨30276220631499, 6, 0xc4e66a3d6d89ecbb7e46307003e8617646cb5⟩ (by decide +kernel),
  checkedHints ⟨30276220631514, 7, 0xb0665d5676e634a3183c0a323801f02d0c2e82ecb5⟩ (by decide +kernel),
  checkedHints ⟨30279759631075, 7, 0x23898d5d96f2d6463472287393bac98593cfb7ebb0218263e27f87c8a35539⟩ (by decide +kernel),
  checkedHints ⟨30280430736103, 5, 0x248604304c7c4ff0f5ebb1⟩ (by decide +kernel),
  checkedHints ⟨30280514541287, 6, 0x1a6381e7cc67db0bd8d1810c131f13fc3c6aa8da5d⟩ (by decide +kernel),
  checkedHints ⟨30280514561849, 6, 0x2d0cd639245d1a19c4aed1f396a31f6e75810c131f13fc3f06ab5⟩ (by decide +kernel),
  checkedHints ⟨30284025534647, 9, 0x8fc80decb4eb261dafa5ddeb1c430f26ccf0998bf3a35e3a361b172b6c94fde8ed83131bf2c371ddf9f0d4bcbbb083801ec2fcfc6629cdd59ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank70 : List ProvedWord := [
  checkedHints ⟨30284042246327, 7, 0x2fa5abf6c94fddd6cb5f4bbb079366798bf3a36263cbecdac361a979776107003d85f998cf6e8d⟩ (by decide +kernel),
  checkedHints ⟨30284058795245, 7, 0x23557eddaf67867db6db51d852420f097c9801f09614e645e1d⟩ (by decide +kernel),
  checkedHints ⟨30284106826679, 9, 0x12d9a1de8ec09ac8f517d975a0d4beeb55b6fbda2ba7c21801f437106abd45ac35⟩ (by decide +kernel),
  checkedHints ⟨30284125896933, 8, 0x13a4de3c3ddaf65d115fade9b19aa149083c25f26007c258762bd7577d9⟩ (by decide +kernel),
  checkedHints ⟨30284541097529, 6, 0x8d19ac7248ba3433895da3e73993436db6c086098f89fe1f9cab5⟩ (by decide +kernel),
  checkedHints ⟨30284788602599, 9, 0x42c6189ce4e69332751c54784b0bcb14996d27d03723c8f09aa3051d51bd38e8f11c086098f89fe1f0961d8a55a5dd5d⟩ (by decide +kernel),
  checkedHints ⟨30284808472121, 7, 0x26866b1c922e8d0ce25768f9cb518fb73ac086098f89fe1f8355ac8d⟩ (by decide +kernel),
  checkedHints ⟨30284808483937, 9, 0x1053adbe217646b95589377edd94d797c086098f89fe1f7cc8d85d79dc9d⟩ (by decide +kernel),
  checkedHints ⟨30284918425319, 7, 0x8000f415274f9988b5⟩ (by decide +kernel),
  checkedHints ⟨30285099210935, 11, 0x1027ccc2cf6db24f6731eeecf673dd6b3da7317b48be7ec2db2e564ffb29fbd1dec7e7c5355cc2ef0772f89ccd7f559969366761b8861e4d99fe3314e5f9ceba363637c5f919f6ebec659be2fce7501bd966d182d3c33b0bf233ed86f326223bf3f2c3e4ec9f83d8012781efcf2f5d7d9f27f12eef07b149298fa3b0841c00f61f8bf39d6629ccf6dd5⟩ (by decide +kernel),
  checkedHints ⟨30288166390983, 8, 0x20746899eb0d4ea80db8a76cc36fdbbfa567f8a6086007d0cf53aa2d6facb5⟩ (by decide +kernel),
  checkedHints ⟨30288472966044, 7, 0x48793e164f01d4ef6fbf6007c8f61418f801ee1f9d706fb5⟩ (by decide +kernel),
  checkedHints ⟨30289213392519, 9, 0x2016b7577abf690ddcb96d53f795abe6f4c007ef5babfc8b596afdb31⟩ (by decide +kernel),
  checkedHints ⟨30289530489715, 9, 0x1f864e7e9f0cb253da305a786738b0f0ac36c86023b09cb149298fa3b0841c00f61f8d0f0b3171d⟩ (by decide +kernel),
  checkedHints ⟨30292499497366, 7, 0x33385f986b460a0c7c00f70fe1663bcc35⟩ (by decide +kernel),
  checkedHints ⟨30292767932698, 8, 0x76261c9bae838c71311d38baebb3ed79598e3dd623d81418f801ee1e7175d7edeed1ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank71 : List ProvedWord := [
  checkedHints ⟨30292767935347, 8, 0xae8c059b2f5d95eb6bdfb581126d1e851757adcb01418f801ee1e715ea8bb31eed⟩ (by decide +kernel),
  checkedHints ⟨30292767936653, 8, 0x12dac4f8d2cfa3fcb0a0c7c00f70f58c8a9cfb5b9d⟩ (by decide +kernel),
  checkedHints ⟨30292792883546, 7, 0x96930e6e7b33f7c3b11ed3108fbe4e3b68b163ec9c76eb6b218d1e0e1418f801ee1f425d5c77b9⟩ (by decide +kernel),
  checkedHints ⟨30293507870407, 8, 0x41d1cc7f9eaec06c000ffe6622d77acb57ed⟩ (by decide +kernel),
  checkedHints ⟨30293508392678, 8, 0x2cafe8121364caf721cfe93ae3b16d8ad98647003e0549ddea7ccc779⟩ (by decide +kernel),
  checkedHints ⟨30293571928759, 9, 0x1262b6717eeeb6a6398a2fb49ec068ec2829f372cb26083a0a003d05613e663c2e8d⟩ (by decide +kernel),
  checkedHints ⟨30293572223719, 8, 0x24c517da4f620b33ba9da099374ef841fb7d800f4158563313e785⟩ (by decide +kernel),
  checkedHints ⟨30293574058727, 7, 0x4826f99be26a48e8ec3d3a107edf6003d056158cc785⟩ (by decide +kernel),
  checkedHints ⟨30293627283687, 9, 0x226257fd96f74dddaf622ce63393ca39880bf7fd8b6c8c602b0d806741b3a3019f77d0164f6a7801e8280b31de51aef5⟩ (by decide +kernel),
  checkedHints ⟨30293637893575, 10, 0x10a660a6cc7e3bbeacec06c1f9798ac7effb71d94ec3265890db0dae4cd2cfa3f4efcb0164f04bfa7b0a0c7c00f70f4156331de65aef5⟩ (by decide +kernel),
  checkedHints ⟨30293641956982, 7, 0x8263191c00f816629377945d⟩ (by decide +kernel),
  checkedHints ⟨30296820157324, 8, 0x445356a162ad5eb6a8dd3d4ed41f773ee4a65a5a8c29358ef6ed1c51ac647b24ed184d77b63b98195ac668ec3f191ed0ab26a48bcdc3d38e8f11d87e5e51841e62810c48f83b08a4c24b493323a0e001f35761a158ab539d⟩ (by decide +kernel),
  checkedHints ⟨30296996584685, 8, 0x8f89a923a3b0f0fb1499c4c64741c151bd380e82c9e03a0079f6ec2b13e705⟩ (by decide +kernel),
  checkedHints ⟨30297021750509, 6, 0xa8a60238c57c4d491d1d8687218c1d8420e007b0d0ac705⟩ (by decide +kernel),
  checkedHints ⟨30297021757803, 7, 0x4073c3b11ee8a60238c57c4d491d1d8687218c1d8420e007b0d0ac7b939d⟩ (by decide +kernel),
  checkedHints ⟨30297063169261, 7, 0x288771358af5d9fbd1b99d8bd78a6af8074fb787d9f1352474761083801ec2b15eb22fb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank72 : List ProvedWord := [
  checkedHints ⟨30297079946477, 8, 0xa71f430a8b2f86adc19d857aecb13577b4926191d07078706c7a97e65ec2bd539e1d⟩ (by decide +kernel),
  checkedHints ⟨30297088333543, 7, 0x826a9aabdba29808e315f1352474761a1c8630761083801ec342b1e1705⟩ (by decide +kernel),
  checkedHints ⟨30297088335079, 7, 0xaf4dbd9b95b661b7edd84d53557b7453011c62be26a48e8ec34390c60ec2107003d868563c2df5⟩ (by decide +kernel),
  checkedHints ⟨30297088335085, 6, 0x21351e4c4d77b66ad14c04718af89a923a3b0d0e43183b0841c00f61a158af5⟩ (by decide +kernel),
  checkedHints ⟨30297088590631, 9, 0x432626bc36bdb734c5f5a5b47146b1b9ec9271fea0fb8ee60656b19a3b0fc6e7b4323d19f674f49dafbfda0fbb9f6f4626a6f689acd55ed8d1a51b93457d11d867afcb2c9e43183b0841c00f61a1a1563c2baeab5⟩ (by decide +kernel),
  checkedHints ⟨30297088596779, 9, 0x568cf5ae7faf5f4ed41f773edd7ba0c626a10e6a7eec77c3b607b47146b19263b98195ac668ec3f1a191e84d53557b6946e4d15f44761f9790c60ec2107003d868563c2ab511d39d⟩ (by decide +kernel),
  checkedHints ⟨30297088596871, 9, 0x1a499d3d4ed7dfed07ddcfb75ec9aa26bc3781ed1c51ac6498ee60656b19a3b0fc68647a33edcc749684d2f9350b1ded143bda4d66a8d1a51b93457d11d867afcb2c9e43183b0841c00f61a1a1563c2ab539d⟩ (by decide +kernel),
  checkedHints ⟨30297088596875, 11, 0x124661cdcf6a7eec7793be1d90c6b139de1bbccc893449af6fc4e770fef6fdc2fb5299d3d4ed41f773ec9aa26bc3781ed1c51ac6498ee60656b19a3b0fc68647a73b235619836272fef6cd5da34a37268afa23b0c8de17e5f0984c9849fc2af6f6fdc2fba29d31cd5c8630761083801ec343c2c8d589ceab511d⟩ (by decide +kernel),
  checkedHints ⟨30297797035751, 7, 0x1bbfe6de9db343b22ba7c21801f437106b0d779⟩ (by decide +kernel),
  checkedHints ⟨30297851986838, 10, 0x39be93bf13fe3ee5687775b298e63356fbbe1b1b460b4f0cec39beb0d8a494c7d1d85fbd820f9be800fcdf587e331c3ea4ec35⟩ (by decide +kernel),
  checkedHints ⟨30297851988851, 11, 0x54bf1f267f7bfbda93dc8fbbeec229886748fac692c65f86738f6fb4e7e9f0cb253da305a786738b0a0bfbde1586dfbcf7b450ef6cd549eefbb1e7afdef37ef21992648e023a0ac272c527b7d8e8e531f474158420fdbec0593da9e007a0ac3f1a1fdef0b3171d⟩ (by decide +kernel),
  checkedHints ⟨30297852004919, 12, 0x40f8d8ea4ec3571d9dfb01bd9644cccb723a618994f40ff7b6c798fcd549eefbb1e7afdef37ee4a646389a3bd143cbec282b0d8707d1d0589d954b3e1074140593da9e007a0ac3f198d8ef0b0d5c7539⟩ (by decide +kernel),
  checkedHints ⟨30297852004966, 11, 0x83e363a93b3bf6037b2c347317ef79bf763d9c8e637dda4f638a7d1f98cb261a3c33c4d6161b2b27d1c707d1fb7b13b083f6fb0e1058d89c349824c49e07b0fc663c2fef53995d⟩ (by decide +kernel),
  checkedHints ⟨30297852004979, 12, 0x41f1b1dc1eb8ecefd80decb05a346338c4dedf69cfd3e19450f2f9c58505e16c7586d29a1f4518e0fa39c50589d8614168b083f6fb0164f6a7801e82b09c7e3c2d8ecc5c7539⟩ (by decide +kernel),
  checkedHints ⟨30297852005078, 8, 0xcb1e0f33e2037b2c50f2fb0b0d8e0fa3c4ec20e007b0fc6629cf0bfbd⟩ (by decide +kernel),
  checkedHints ⟨30297852019099, 9, 0x343fc7fe165f2e4de7afdef37ec309cb041c00f61f8d0f0b43b87d11d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank73 : List ProvedWord := [
  checkedHints ⟨30297866666935, 8, 0x42a6b95b664ffbbade74c9a66f8cbfa07f73b630c20e007b0d4da1663c2d0d⟩ (by decide +kernel),
  checkedHints ⟨30297866668859, 10, 0x41bdb35527bbeed59354d8a341662848f53b3c4c46348f83e8a791823e8a82b0b51cb1d4d1df64936e5083d4d41658c0593da9e007a0b53584e3c2d0d39d⟩ (by decide +kernel),
  checkedHints ⟨30297866668951, 9, 0x9cab57f3a64c665fdced9a4c20e007b0d4da1663c2d0d7ed⟩ (by decide +kernel),
  checkedHints ⟨30297868469141, 8, 0x8e5687775b00ca1a3b0c8f6b7f61f6acf6083801ec293b22cc7dac35⟩ (by decide +kernel),
  checkedHints ⟨30297868732819, 8, 0x559029ce1badf4e28bf316b7f26bc5f019434761a191e935461a2c20e007b09c78598c357ed⟩ (by decide +kernel),
  checkedHints ⟨30297868733243, 8, 0xa526308c282d16552cf841d050164f6a7801e82b09c78539d⟩ (by decide +kernel),
  checkedHints ⟨30297868733299, 9, 0x11c417d68c4a6293151a19f59ce3dbec0650d1d86850591ea0ca5f0c282d16107edf602c9ed4f003d056138f0b3139d⟩ (by decide +kernel),
  checkedHints ⟨30298112035699, 11, 0x5278a7cf5a4ed75ed07db8f72bd85260e61ad4fdd8edb7be1df4435a8b65aec5273fb0b8646e1628887f6cb95a1ddf6dcc60650b3257d073cd98a863e4a24a651f4911970229c65fb2e0a2be0e91c23b08e63e8ea494c7d1d85cc6196926433b0841c00f61617e343c2c3511d39d⟩ (by decide +kernel),
  checkedHints ⟨30298120162163, 10, 0x4273f4f865929ed182d3c339c5878561b643011d868b249864741c1e1c1b1ea5f997b09c78598e0d71d⟩ (by decide +kernel),
  checkedHints ⟨30323717836007, 9, 0x1d69eb4ed986dfb76328e84055bfef7af93797c02c9ed4f003f5ad080a2d51adf5⟩ (by decide +kernel),
  checkedHints ⟨30323922748275, 11, 0xb27fb1c4dd73f153d3e477ef5b73edd7b65f7ec72332eb4e58d66e0c9bec8da1f8d377ed67d19af617d92599af79b435ec8dc9edd6a6fd994671e6d85f65db8a31c1f4738c4ec1418f801ee1e71f8c8d21daeb87d95d⟩ (by decide +kernel),
  checkedHints ⟨30325871087054, 7, 0x8fb60d180ae7fb36de318c8e007c0a02a0d46bfbd⟩ (by decide +kernel),
  checkedHints ⟨30325879643254, 9, 0x127263d4fbddced97b0093e3b6e7f74dbd1ed4a8cf8696e30f23e9fba9312970057c8e3d4a2988ce74e00d2fb27e9fa04304c7c4ff0f1eb0282e8b5f6d⟩ (by decide +kernel),
  checkedHints ⟨30331119633335, 6, 0x1020e6da2e9dbda007df6b0ab5⟩ (by decide +kernel),
  checkedHints ⟨30331171537847, 7, 0x42e4d842af0ac3732ce8e98f7b667ddf7685f3b2a32a292531f4761083801ec3f10abc2ab5⟩ (by decide +kernel),
  checkedHints ⟨30331171555943, 7, 0x9830e0fa3a0b13b083f6fb3c9801e82b0fc53939d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank74 : List ProvedWord := [
  checkedHints ⟨30333213561703, 10, 0x10b66bad0ec1bb35efb263b28db31d83c457b0dbf5b1a5368f424362f2751d1210c00fa178dc739aea2d61a9f5⟩ (by decide +kernel),
  checkedHints ⟨30333230875319, 9, 0x12b7d3e1e8c7eeb55b6fbd90f6f99a92689daa0bed86c60f73fb0f54560049e07dcfec007ed51eb4242ecec35⟩ (by decide +kernel),
  checkedHints ⟨30339761505323, 8, 0x21530a1b2a6542b61d1fc6847c6866accfb184e5820e007b0fc68785ae539⟩ (by decide +kernel),
  checkedHints ⟨30340818174615, 9, 0x286da9293be131e5f4178561b020e82800f415878598cb576da9d⟩ (by decide +kernel),
  checkedHints ⟨30340870879415, 10, 0x8263d8cc6d9badd4f641398f577bdb66cdbdcc333ae4d0598ec5f9f1d88c6cdac36f930164f6a7801e82bf331d8cf6a4d79d⟩ (by decide +kernel),
  checkedHints ⟨30341207174606, 5, 0x2191fb7d87082c6c4e1a4c12624f03e05d5d⟩ (by decide +kernel),
  checkedHints ⟨30348299011301, 7, 0x10c309aa31841df7d36d1357c5f754626a135003e6aefbeb0ac6b9⟩ (by decide +kernel),
  checkedHints ⟨30348334616123, 8, 0x4363e9efcf507db2fb78935f09acd5f1fb99f6308c282d16552cf841d050164f6a7801e82b09c78539d⟩ (by decide +kernel),
  checkedHints ⟨30348450039975, 9, 0x49876be94fd8f99cc6eabf2f1d1bf1d96ca54c7dca94fddd6c2637e586e3b9802b86a5ec2107003d85f9f8cc539a9d9ed⟩ (by decide +kernel),
  checkedHints ⟨30348487448245, 5, 0x2731df29cccb1638ee6007df29cab5⟩ (by decide +kernel),
  checkedHints ⟨30348531336119, 9, 0x1fab621a05ae5c5fa1a32d57b7f82157ac75ef5923df1fb45f60d1fe8fa768486e58c00f003fa7686e2bd45ac35⟩ (by decide +kernel),
  checkedHints ⟨30348560636814, 11, 0x4bde74ffae9db9eacede580ddef18f8f330c9eb6c92b46d0dac6789b59da3def461b6af4eac684e76e589da83eee7dbaf66b6ed6c447a7fec6d3f4ef36c2bf96819a59d538c1c239c4cd2cea9c11fa776b60440a7a48014d23e0f7bd6431a3c1fa775b440ce9f6b6ecb16f80b2e64e7c9b14c3c4fa9f64f02df7bd1430d4e20b3127993c2831f003dc3f6af4ed0ac4e755acb5⟩ (by decide +kernel),
  checkedHints ⟨30348622698215, 7, 0x2ec6cc9951819d526cfa0b23546c793003d0591a9ca35⟩ (by decide +kernel),
  checkedHints ⟨30348863098427, 9, 0x5946f15c82fefa76d06e58ce7fa77f385fcffe9e89daf5bf3d41f673d86471a3610ededfee8ff6a3d80b2cf841c77b315c82fef85c9a47d2478714a7d9724708ec22f26838651c4c8385fdba3168e52e00af91c77acc9ec4cf4e2a3f89895da387082c6c4e1a4c12624f03c8c75466b1b52f03c2feec343f3a87d⟩ (by decide +kernel),
  checkedHints ⟨30356855620533, 8, 0x472a893b6717eeeb648f586ee5ee4c8c6107414db4003d17a82b09f331a9d⟩ (by decide +kernel),
  checkedHints ⟨30356891110855, 6, 0x113447d03083a0a003d056158cb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank75 : List ProvedWord := [
  checkedHints ⟨30356941365974, 9, 0x4184a770fd01bd9665f8f8747edf6383e8f3bd89d841fb7d80b27b53c00f9deb0fc6c74a7539⟩ (by decide +kernel),
  checkedHints ⟨30356943930295, 5, 0x67798007a0bc2ab5⟩ (by decide +kernel),
  checkedHints ⟨30356950006106, 8, 0x4643183b0f6fd9f134a7083c7687082c6c4e1a4c12624f03d8685c77b91ed⟩ (by decide +kernel),
  checkedHints ⟨30356953367479, 7, 0x85cf68647b72cf13a11a3dedf1fb45f6fa3183f4edcf4003fa76e7b43c2ab5⟩ (by decide +kernel),
  checkedHints ⟨30356953373582, 7, 0xa98f8ff4a1b9edcb1f477bd183f4ec0b73d0647e9d9dfa1aca7d7bd003fa76e7b02d0ab5⟩ (by decide +kernel),
  checkedHints ⟨30356978116791, 9, 0x16d631f4e4fe2794682cc40516d918c0561b151e58d0501b0164f6a7801e82bc663bca4d79d⟩ (by decide +kernel),
  checkedHints ⟨30357022215623, 8, 0x207e5d63d3ae3b29d8d2cfa3f4efcb1a35ef7a7b0a0c7c00f70f41563bccb5⟩ (by decide +kernel),
  checkedHints ⟨30357192442772, 7, 0x894e679b950f9b66eb67c9889368f23db960a0c7c00f70f45ecc7dac35⟩ (by decide +kernel),
  checkedHints ⟨30357192444379, 7, 0xbc962fbafd29def5c7593185d68b2526b27c2fb0a0c7c00f70f2ea717ed1ed⟩ (by decide +kernel),
  checkedHints ⟨30357192444731, 7, 0x23ae9f27f999c5d75d9f6b6b6674f7e7b3bf597d9adb4587082c6c4e1a4c12624f03c2831f003dc3e17a7175deed⟩ (by decide +kernel),
  checkedHints ⟨30357192444787, 8, 0x24c31eebae976cb8b2fb3895bef93fccce33175d767dac089368f42cbd2eb72c30e77eb2fb0bad164a4d64f85f61418f801ee1e5d4e2ebb31eed⟩ (by decide +kernel),
  checkedHints ⟨30357192444827, 6, 0x11adb4587082c6c4e1a4c12624f03c2831f003dc3e17a717ed⟩ (by decide +kernel),
  checkedHints ⟨30357217392986, 8, 0x76215be086023c76d17f13e636472526b27c76eb6b218d1e0e1418f801ee1f425d5c77b9⟩ (by decide +kernel),
  checkedHints ⟨30357217608631, 7, 0x5c53191c92a1b9ec8f6e59cff3276cefdb9f66431a3c1c2831f003dc3e857abaeab5⟩ (by decide +kernel),
  checkedHints ⟨30357217614734, 7, 0x11e6d1f92473c57f8a658dcf686e589db73edb468c631410db4e14ff2d90c68f070a0c7c00f70fa158baeab5⟩ (by decide +kernel),
  checkedHints ⟨30357909810413, 9, 0x20623b8d0a8d9f47f1a121b043003e86f9b880a8d6574f9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank76 : List ProvedWord := [
  checkedHints ⟨30357916543159, 10, 0xef4d333ded3c6e0f677efabb01b1bdbe3f6f93cbf23ddeac362b1fafd99d80b27b53fc7ed127947bda003e6ae82f8ddeb31d8df5⟩ (by decide +kernel),
  checkedHints ⟨30357917533421, 8, 0x7da03f29b6196e03e077dfe66abfcd79be4e07440efb556deaec886c46007befb7c80bed77aa35⟩ (by decide +kernel),
  checkedHints ⟨30357917699783, 7, 0x4188c00f0145acc51aef5⟩ (by decide +kernel),
  checkedHints ⟨30357933687527, 5, 0x4001e829f331⟩ (by decide +kernel),
  checkedHints ⟨30357979972327, 11, 0x4f94cfcc763e3f68bed27b0137c7e1f3e65757f615b89f63e27ccefd80decb8ee641667753b10561bb961c1f47416276107edf602c9ed4f003d0561f8cc4f94e4a7785⟩ (by decide +kernel),
  checkedHints ⟨30357981528983, 10, 0x8d635ab87de14c3eb95badc36c059cd5f1fb99f693da4a7ac692c65f8671deb68c169e19d850561b1491d1ca63e8e82b0954b3e1074140593da9e007a0ac3f198e1f785a9d⟩ (by decide +kernel),
  checkedHints ⟨30357981530995, 9, 0x24efd987f3d65f72bd88a6219d23eb1a4b197e19ce3dbed39fa7c32c94f68c169e19ce2c282b0de43324c91c04741584e58a4f6fb1d1ca63e8e82b0841fb7d80b27b53c00f41587e3433171d⟩ (by decide +kernel),
  checkedHints ⟨30357981545174, 10, 0x87c677ec06f658e29f47e632c9868f0cf1358586cac9f471c1f47edec4ec20fdbec3841636270d2609312781ec3f198a73fbd29d⟩ (by decide +kernel),
  checkedHints ⟨30357981546598, 11, 0x3bc6f86431e51cc763f161c3f47bbdeb1f19dfb01bd9638a7d1f98cb261a3c33c4d6161b2b27d1c707d1fb7b13b083f6fb0e1058d89c349824c49e07b0fc6629cfef54fd95d⟩ (by decide +kernel),
  checkedHints ⟨30357981547063, 11, 0x36c6c5b3ee56a7bbaddf6c89dedff9eb2fb95edc939abe3f733ed27b3e33bf6037b2e4a646389a3bd143cbec282b0d8707d1d0589d954b3e1074140593da9e007a0ac3f198a73c2b8ec35⟩ (by decide +kernel),
  checkedHints ⟨30357981547123, 10, 0x8f8b8ecefd80decb549968d18ce3137b7da73f4f865143cbe716141586d146383e8e7141627618505a2c20fdbec0593da9e007a0ac271f8cc5c7539⟩ (by decide +kernel),
  checkedHints ⟨30357981554822, 12, 0x2b19df7f079be190c794731d8fc5870fd99e8f77bd61f1c1ee1fb3bf6037b2cf1b1df91e8b58efcd5f1fb99f6494c329c53e8fcc65930d1e19e26b0b0d9593e8f13b1c4c83841c77a1c20b1b138693049893c0f61f8cc6c77854e54fda9d⟩ (by decide +kernel),
  checkedHints ⟨30357998046067, 8, 0x154a0beb468c671edf69636141586c30a0b45841fb7d80b27b53c00f41584e33171d⟩ (by decide +kernel),
  checkedHints ⟨30357998568167, 7, 0x2195d5fdc4fb0ada09be66f89a923a3b0f4e841fb7d800f41585633176d⟩ (by decide +kernel),
  checkedHints ⟨30358043501709, 10, 0x286cc1a62bd35f77a66fff361a2bd01dadfdbefd9b1af7ce26524d9fbe68546e98e98f2f90a8ac0f4e68e00790b7cd080a8d77aa8d⟩ (by decide +kernel),
  checkedHints ⟨30358043503751, 10, 0xb51dd66adbd5def6c1b7bc6112e3bdeb524d9f44a8d81e9cd1e8421801f424280a2d51abcea4d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank77 : List ProvedWord := [
  checkedHints ⟨30358047722951, 11, 0x2d46db5b8fe20f56e3c1a43a4d5b2ddfface63eaee731de5666fa3017796aa5bdb0ec36331519f98fc78fe9b7d3e1f9798fc505015c7653b70632ce63bbeaced46dac457d0386710ce8290db0d97272532a3125722bf471526447e8e8288b336308c7c4f32785063e007b87a0bf19880bbcd36ef5⟩ (by decide +kernel),
  checkedHints ⟨30358049525198, 8, 0x224d2dee9bb61d9b1807315ea8ec1639a464759a2c6007a8b02fef56777aa35⟩ (by decide +kernel),
  checkedHints ⟨30358049653959, 9, 0x4b73030f64956600b8db746dfb6e665627dc966072dbd8d6c73397c1a380ac4600780b3116afda8d4eaa4d⟩ (by decide +kernel),
  checkedHints ⟨30358049686758, 9, 0x9af3c28b5f62379ee1fd809902b8ec5b626301586f18c647003e0501663bca35fdeef5⟩ (by decide +kernel),
  checkedHints ⟨30358051620301, 8, 0x837a6f94f3edf3a6ab6f5760db368c74751458c00f516f9e9aa377aa35⟩ (by decide +kernel),
  checkedHints ⟨30358051630535, 9, 0x946c37c85eaec1b7bdb3f79be8ff7a436163003d45e9b3116a8d546a4d⟩ (by decide +kernel),
  checkedHints ⟨30358051693931, 7, 0x144651386dfada23000f38bc526acef4d⟩ (by decide +kernel),
  checkedHints ⟨30358051782887, 9, 0x4992ddf98f57643da4ec9895ff74dd96f7793116731ddf6727f13ca341662028b6c8c602b0d806741b3a3019f77d0164f6a7801e8280b31de51aef5⟩ (by decide +kernel),
  checkedHints ⟨30358051793079, 9, 0x12f2622ce63bbece4fe2794682cc40516d918c0561b00ce836746033eefa02c9ed4f003d0501663bca4d79d⟩ (by decide +kernel),
  checkedHints ⟨30358051794038, 8, 0x456deaedc7da4ee045af9e7b87f640ae3b16d898c0561bc63191c00f8140598ef3fbd21d⟩ (by decide +kernel),
  checkedHints ⟨30358051858611, 11, 0x10fb9dd6f57643da4ee28d393f89e51a0b31014e27dec5b6649eb688c627ecb1a0a0282eb0d9ada3899c4175e5a8b1326164f1279d46e27a0a02c9ed4f003d0505d3880b31de77add5⟩ (by decide +kernel),
  checkedHints ⟨30358051892427, 8, 0xc2586fb54dd460049e07801fa3a029c51aef5⟩ (by decide +kernel),
  checkedHints ⟨30358051892430, 7, 0x52666318c8e007c0a02fef77aa35⟩ (by decide +kernel),
  checkedHints ⟨30358051917253, 9, 0xfe6d535f7dd5834873698fbe5356dff0b46001f7c80b3116aa351aef5⟩ (by decide +kernel),
  checkedHints ⟨30358051947531, 10, 0xe8e688c046761d18755b4e26bd06d80049e07801fa3a7161d49af17ed⟩ (by decide +kernel),
  checkedHints ⟨30358066335431, 9, 0x42b18b598a8deaed46d46607da2bd01d69fbadfdccba7c0049e07801fa3b3116aa3526cb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank78 : List ProvedWord := [
  checkedHints ⟨30358248917875, 10, 0x1149f366a1f9eb2fb75edc7b1e6724835992b785e9c7dadc8c9279af37c5d3990da3c339c4bad36b0d8d664434adf5b68be6cd5dd449f91fd18d6efccc95bc2f7e271a6edf26223fcb2526b27f36eb6c2fb0a3aa369208e72c549911fa385063e007b87fc684bafb33195d⟩ (by decide +kernel),
  checkedHints ⟨30358316191115, 8, 0x8a171d94ef7ac272397fa3c2b0a0c7c00f70ff8d0bc63915d⟩ (by decide +kernel),
  checkedHints ⟨30358382849486, 8, 0x43f2ffbd3ef653b71d8f76fa3655d3f6930ea3f0e148c72fe27993e06fef639⟩ (by decide +kernel),
  checkedHints ⟨30358383102427, 8, 0x748cd8fcb58bff1a6d3ef653b1eef7ac6b3221a56fadb45f366aeea24fc8fe8c6b77e664ade17bf138d376d2cf5b617d976c28ea8da48239cb1526447e8e1418f801ee1ff1a105df6639⟩ (by decide +kernel),
  checkedHints ⟨30358383135091, 11, 0x16919b1bcb58bf31f8d3683fe9f7b29def58f765d3143989cba2c3a3fcb2c8c6b3e27f36cc75b617d976c92435992b738b0d910d2b7a2c98e21d775f9992b7f89c6634dd924f35e6f8ba7321b4786738b0d851d51b490473962a4c88fd1c2831f003dc3fe34331f6417657639⟩ (by decide +kernel),
  checkedHints ⟨30358383135122, 10, 0x11cab77bbaddf6e1b7a466c6f2d62fcc7e34da7deca763ddef58f339241acc95bc2f4e2c36359910d2b7d6da2f9b35775127e47f4635bbf33256f0bdf89c6634dd9adb0bec9279af37c5d3990da3c339c417586cd8c98cea3713f9b75b617d851d51b490473962a4c88fd1c2831f003dc3fe3420bb31f6639a9d⟩ (by decide +kernel),
  checkedHints ⟨30846662743719, 8, 0xf919b1d9509ef266656e7b003b236027687b93dfd18c1c27400784ed0f4d51a35705⟩ (by decide +kernel),
  checkedHints ⟨30980443661020, 9, 0x42f73be52bec273e90eb8e9ceffb6be32f906d8af640a458086098f89fe1ec37c90ecce9ef639⟩ (by decide +kernel),
  checkedHints ⟨31003643703662, 11, 0x20fab96e8984952be15a523b89ac67b413b54fa873b3bc5ed3a647736a3cbfc5ac93588269ae4ee8df2f74d3791daf7fba7dbd5ec0c505686364a0e9c58d6282a75253261e9c0457e8f11f69e84ba8049f4263ef6b74db249183a75056032b14c04af0ced1c2831f003dc3d3ad097558e4ecf68d5⟩ (by decide +kernel),
  checkedHints ⟨31018995877655, 11, 0x295aedf20c68d2c60925fbb1d8d6d593a141ec524151f4704b0e753166164f6141ec20e007b0e75a1214ab07d6e705⟩ (by decide +kernel),
  checkedHints ⟨31023424013239, 11, 0x8d1b5cd6f73d7d5b31d8230024e2b7d141233bb1de4ef6354f848ed949319f011e29f45a2c324ecb22be857667d1b655d3f6930ea3f0e148c72fe27993e668252a90d6e7d9⟩ (by decide +kernel),
  checkedHints ⟨31031232630331, 6, 0x31515bebc9b087233b40cc20ac713191d072aa96c801ee576138f0d⟩ (by decide +kernel),
  checkedHints ⟨31039853167543, 6, 0xf34e866001f434348698d⟩ (by decide +kernel),
  checkedHints ⟨31113504364167, 7, 0xb2a6b7fd76c7695b329cdfcc3076eda3f4003c7ab76d0fae8d5⟩ (by decide +kernel),
  checkedHints ⟨31121944348359, 8, 0x24d591bcbe4d6a7ef86e8667ce53e95737b26ec365183ccd001f536852ad0d85d99d⟩ (by decide +kernel),
  checkedHints ⟨31155857917223, 6, 0x1c68d6f88b30e5868c3d6e4be1a3e3561a3571a6072003f1a8d561b31⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank79 : List ProvedWord := [
  checkedHints ⟨31155922928401, 7, 0x2659d94daa98ec6a61a9d0f31995b2a07363b041c00f61388d50def55⟩ (by decide +kernel),
  checkedHints ⟨31156258080615, 9, 0x8dc9b31b7266674aab1a1ac35bb746c0b61f2f2661b1da56fa8c20e007b0ac579a1ac3ac34b9⟩ (by decide +kernel),
  checkedHints ⟨31157986462997, 7, 0x12add9fb232f737e5d45b9d94ed2935255475019f88e151f47515842c734841d453b2751c00f5158487babb5⟩ (by decide +kernel),
  checkedHints ⟨31170096247243, 11, 0xaccd666b3a5f7d059dfa2cce3ef5b43a8dae3dbaf633fd3f79c8f9f99e0ed7f6b7eef7ef5b6c29d46f392df30a959348e11fd298a7c94d8a291d53e923e8c52e4c4f0748e11d668ce95fee0b4cbe332605741c0093da9ed7f6b7eef7ef5b6a87895676ac60e9c291918e652fed3def777d2f7ab3b0733a338193ef7bbbed3fe8319f6905d3e33e25ea3e49b5667a70033b56f857a8ecaba7ed261d47e1c2918e5fc4f327acd414674e3fbd61d⟩ (by decide +kernel),
  checkedHints ⟨31172235342283, 11, 0xace97df19cd1b657edc7b75ec0fd80c8e8380b27b53dafed6fddefdeb6ce9364be0c0a03f74f314319f6905d3e33e25f4ae86332f54fc93091f25154ef4e04530676adf0af51ca47e17ced4a6323bc9e65ef34c53e63e4a086f1c67f32fe1de461a9c793f23062de24f327b13d668ce9f515d61d⟩ (by decide +kernel),
  checkedHints ⟨31179363779035, 9, 0xd6f9b18c0164f6a7801e33a71eea3c98d55d⟩ (by decide +kernel),
  checkedHints ⟨31183785561549, 7, 0x21d976df64f03183801f437cb8d61a07d⟩ (by decide +kernel),
  checkedHints ⟨31207462018284, 7, 0x11cf61466b5027585fac10709d001e13ac3f3ab16ed⟩ (by decide +kernel),
  checkedHints ⟨31214239240220, 8, 0x58dc2beed446d6bb11dada6ce376437b05063e007b87db576bcd71acb5⟩ (by decide +kernel),
  checkedHints ⟨31216819508967, 8, 0x27b363b4adbd6d58c086f5a13edbbb651d0976c60e007d0c8d75d01bec8d5⟩ (by decide +kernel),
  checkedHints ⟨31218722817851, 9, 0x50733a8ce2b3ee46c047d5f745e9660b27995d07b563001f657cea710eadc9f5⟩ (by decide +kernel),
  checkedHints ⟨31220416020535, 8, 0x9cd4676bd621cda18347dadf6639b498ecfb5800f21d76b1ccc79ab75⟩ (by decide +kernel),
  checkedHints ⟨31220961829596, 9, 0x85ee77ca57d84874e7d45d39dff6cbe517b09f687ecc18b6d8fb66db9fed09395e8af640a458086098f89fe1ec37c90ecce9ef639⟩ (by decide +kernel),
  checkedHints ⟨31224460215015, 7, 0x231668cf97e3748dd765aa8ea3713e375cc60ab782b801f1ba035dabd5⟩ (by decide +kernel),
  checkedHints ⟨31224527061811, 8, 0xd76664fa7319c6bb437bd555b76594bfe536aa63baa3aececae350f7c00b7d2fb003ebb4e21bdeab31⟩ (by decide +kernel),
  checkedHints ⟨31224533484999, 6, 0x1087a458c20ac8b35b6841c97a293003c97ac342b1⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank80 : List ProvedWord := [
  checkedHints ⟨31224566910068, 7, 0x6836234e9942ecb55068f42d3b8a3083801ec3429d586c55⟩ (by decide +kernel),
  checkedHints ⟨31224594437420, 7, 0x235561d98ec369e056dfb22ca6620af9bfb0d4bc00f7e4a6c0b7cbb5⟩ (by decide +kernel),
  checkedHints ⟨31224626300683, 8, 0x11cac56e877d3ce7fe263c8c11c00f38c8bd37055e5b9⟩ (by decide +kernel),
  checkedHints ⟨31224634148387, 7, 0x81cd8ec6b6da38a3083801ec342b1c1579⟩ (by decide +kernel),
  checkedHints ⟨31224660756070, 7, 0x261caf87363b7ad80cc04ec0afd63a369fa00784ec0a036868d5⟩ (by decide +kernel),
  checkedHints ⟨31224969496295, 9, 0x2d13b19bb24db5bdb0eddb6321860fa2b0a0610799a003e66b0d0ac5796e679⟩ (by decide +kernel),
  checkedHints ⟨31225107580711, 9, 0x4c3c6be09ffa50c4e94ecc5986a5f42bda307003e862771a98d5e5b9⟩ (by decide +kernel),
  checkedHints ⟨31225170499126, 6, 0x1963963c870c6c324a18c32868ec34390c60ec2107003d86853a8d5⟩ (by decide +kernel),
  checkedHints ⟨31226768024939, 7, 0x40eb1bd94effb60007d08755e7051ed⟩ (by decide +kernel),
  checkedHints ⟨31227103630183, 9, 0x1e625fbe53bb9dc6f7ddb34e8be3626199c00fd141313b0bbebb3cff5⟩ (by decide +kernel),
  checkedHints ⟨31227177027427, 7, 0x100d1ce2003ce3312e70585d⟩ (by decide +kernel),
  checkedHints ⟨31227178534715, 7, 0x40e9874cca80079c43ae0a7d5b9⟩ (by decide +kernel),
  checkedHints ⟨31247018230711, 6, 0x8001f438d4c6f35⟩ (by decide +kernel),
  checkedHints ⟨31250910811879, 6, 0x8ac67ad09f6307003e85bb46abf5⟩ (by decide +kernel),
  checkedHints ⟨31250927605299, 9, 0x22e4ebb44762363d60fb567d9cc691f98d9fa151ec60e007d0bf322c1f53929d⟩ (by decide +kernel),
  checkedHints ⟨31251026600668, 9, 0xcce65f2f77e28c5c9c15c860539f5c74877fb610b8f613ed0fd97c836c57b70640a458086098f89fe1ec37ccce90e9ef639⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank81 : List ProvedWord := [
  checkedHints ⟨31251177150183, 7, 0x8a634af6c6b0db6da5ec4966f5a13ec086098f89fe1eeba35586a4d⟩ (by decide +kernel),
  checkedHints ⟨31252873433959, 9, 0x918dd93eeaec92feeb7b7edad209f2bcc153767d67fd6fe8a6023eb682b731b3f5369b6199c00fa9b13b430bbfd67929d⟩ (by decide +kernel),
  checkedHints ⟨31253090802925, 8, 0x207cd6541ffddcf7ebdca4e5207ef813ab2c60f17fb001e13b437cd0a07d55d⟩ (by decide +kernel),
  checkedHints ⟨31254759121564, 9, 0x168cd1b4f7db8f620e5bea6381439b1dbc8ef939dc16681801f02df31cb7579d15d45d⟩ (by decide +kernel),
  checkedHints ⟨31254759509703, 10, 0x8035f65c76c77c3b5eb17183545edd7bd9f1cfb8cc22ccd8c00f8e6625cb0d8eadcb8eb75⟩ (by decide +kernel),
  checkedHints ⟨31254775238343, 10, 0x85d8dbe0d786a2f6ebdb15b555cadd76b4d37d9f33bee8dff3d9e1dd8ed7ac477e9ff65a76001f1d586cc4b9e6add5b971d⟩ (by decide +kernel),
  checkedHints ⟨31254775759591, 8, 0x3333c6ed37b00d1f6b7d9000f21d76b312e5baf35⟩ (by decide +kernel),
  checkedHints ⟨31254784697052, 11, 0x10fa73fbf6cb7572b557476f3dab2f9be0d6a7eec76bd6ddbebfe62f73be52bec273e90eb8e9ceffb6236a2f6e3d97c836c57b205b1f645f2572f8086098f89fe1ec2cd6f921d3dec72f55b9⟩ (by decide +kernel),
  checkedHints ⟨31258834243015, 8, 0x2e530c29aa3ac6fabb56ed59d94c6e55badd46107003d856273b7d5dacb5⟩ (by decide +kernel),
  checkedHints ⟨31258963875559, 7, 0x41863071ea164fd6d801e3d685fabd5⟩ (by decide +kernel),
  checkedHints ⟨31259014223419, 8, 0x11a980b37e6c76f5b0ce60344762363d6fa31838ce800f19da101a9c8d529d⟩ (by decide +kernel),
  checkedHints ⟨31259014223475, 8, 0x5d264d661cbf363b7ad8534cf80d11d88d8f5be63bbe04e876bf58c1c60e13a746d3f400f09da101a9c8d529d⟩ (by decide +kernel),
  checkedHints ⟨31259315884903, 10, 0x4d2600d4bea6ed6d18c00fa9b13b43fd6174a7679⟩ (by decide +kernel),
  checkedHints ⟨31259332380391, 10, 0x67b1ffbe2666183e8b47e80093c0f003c7ad4da15e679c15b9⟩ (by decide +kernel),
  checkedHints ⟨31259332970151, 8, 0x303cee274363bc9da8ca7eaae6f64dd8f732df634dd96ab5bd8307d14007d4da1c6ac3686a55⟩ (by decide +kernel),
  checkedHints ⟨31259391248227, 8, 0x400593da9e007a8e9c6174b929d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank82 : List ProvedWord := [
  checkedHints ⟨31259399100135, 8, 0x1c9980c1f45a3f4003c7ad4da14ab43705⟩ (by decide +kernel),
  checkedHints ⟨31259450558267, 9, 0x13198f26ecd6f6c3b454f3971d94ec0c1c00fa1ce4796e7fa98d29d⟩ (by decide +kernel),
  checkedHints ⟨31259450803558, 9, 0x17698c1b8d31a95b5eb60cc1ad2863619240d1dc6b0d094cc30729ac240c00f815c6d0a7576a355b9⟩ (by decide +kernel),
  checkedHints ⟨31259456755357, 8, 0x1be309ffbf460bb9bfb71de9fcf6859f05d22c2339474096624f28eaf680b27b53c00f51d05dbe7fab0d⟩ (by decide +kernel),
  checkedHints ⟨31259524876091, 8, 0x54bede5627ef06c48d80079c5f9ce7a6d0d29d⟩ (by decide +kernel),
  checkedHints ⟨31259530106599, 7, 0x5832159f162f5a83ec27d891e43183b0841c00f61a158b768d5⟩ (by decide +kernel),
  checkedHints ⟨31259537448173, 6, 0x4cb30223f470a0c7c00f70f58a1f705⟩ (by decide +kernel),
  checkedHints ⟨31276710627127, 7, 0x162f2e9ebbe9a8f04abd197affd47146083f4e801e007f4eb0d0af307d⟩ (by decide +kernel),
  checkedHints ⟨31276710627175, 8, 0xf4e99f3530fd0f4b112fa8f557b5ddba7f8bf4245c51841fb7d801e007f4eb0d0ac7a6a55⟩ (by decide +kernel),
  checkedHints ⟨31282934010727, 12, 0x11f3f3764eb6dadaf75bd98ee7aeda608d955a7ed6bb85ef3ac0a5b88d04dced97b8deffb6d89d45b936ca023e8be976354f848ed949319f011e29f4511a0af12697c6e4ea3b33b0a6a8fa288de3184676e4c8cfc5a1c3854774e2ab742bb33b2ae9fb498751f870a46397f13cc9fa288da1eeb6d486d75⟩ (by decide +kernel),
  checkedHints ⟨31285038853575, 7, 0x51261d75cadb353dc56c74fa088fd1f1b41418f801ee1e9bab13dedf5⟩ (by decide +kernel),
  checkedHints ⟨31293193981383, 8, 0x42ce67ddadf561d51b1d46107003d85637d4e75dacb5⟩ (by decide +kernel),
  checkedHints ⟨31293252962779, 8, 0x1f2980f36aa63b735e5f5b6830d0f9532b655147e7f415820e007b0f9fda10def55⟩ (by decide +kernel),
  checkedHints ⟨31293252963559, 6, 0x1039c9dbd6f68e28c20e007b0d0ac579⟩ (by decide +kernel),
  checkedHints ⟨31293280634631, 9, 0x4e3258d6a329c5706bac31ad8ed57fdd933958adac763bfe55fd3001ffd46ad8ee0b4354698d⟩ (by decide +kernel),
  checkedHints ⟨31293305573559, 7, 0x11fd4d55db6b9354a47dac668e09fea02597b3e2783801e09feaad6ba8d5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank83 : List ProvedWord := [
  checkedHints ⟨31293326494951, 5, 0x1751841c00f6158bb5⟩ (by decide +kernel),
  checkedHints ⟨31293326495175, 8, 0x2e49ace67c7aa8df24fa8c7a916c598593d875b6107003d847aac65abb5⟩ (by decide +kernel),
  checkedHints ⟨31293336848185, 7, 0x207363b1ad8524151f4704b0c51841c00f61a121c1579⟩ (by decide +kernel),
  checkedHints ⟨31293339993379, 8, 0xd2f30a1e9a3570569fb29d9e54595f2a657a74cf96bda5f6001f4322f4d5e7051ed⟩ (by decide +kernel),
  checkedHints ⟨31293353626483, 7, 0x4163eaa1bdd1bf1d9a5aafc2f9c51841c00f61a10def559ed⟩ (by decide +kernel),
  checkedHints ⟨31293361882657, 8, 0x283cc38f953ca995c1b08fd258ce247e87363b7009fda3041c00f6138ac48fd1aa1bd⟩ (by decide +kernel),
  checkedHints ⟨31293361882990, 6, 0x8d4c48c126107003d846aac78fd⟩ (by decide +kernel),
  checkedHints ⟨31293361884355, 8, 0x120d28f98c7a86f546e5b7ad307a9161634dfdd6d841c00f611ea715886f539⟩ (by decide +kernel),
  checkedHints ⟨31293363062583, 5, 0x10347003e6235705⟩ (by decide +kernel),
  checkedHints ⟨31293363062631, 5, 0x10347003e6235705⟩ (by decide +kernel),
  checkedHints ⟨31293373945575, 6, 0x4c9302743b5fafe8c60e13a003c27684068d5⟩ (by decide +kernel),
  checkedHints ⟨31293373961843, 7, 0x27a9868c1dafd6307003e84068d5c1539⟩ (by decide +kernel),
  checkedHints ⟨31293380773603, 6, 0x4000f38e0a9cbd5⟩ (by decide +kernel),
  checkedHints ⟨31293697032759, 7, 0x42e7e9f6aa829b23ae8d58e0aec35ba083801ec35bb8d52ad0d⟩ (by decide +kernel),
  checkedHints ⟨31293697296103, 9, 0x1095376adcb76ccef46c3a8d2abb561d6e48b09e6020e007b0b0ebb54aadcac4b9⟩ (by decide +kernel),
  checkedHints ⟨31293697361127, 8, 0x1396ab7d993ea3083801ec2b15e5b92e679⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank84 : List ProvedWord := [
  checkedHints ⟨31293697361523, 8, 0x8a299f1868b083801ec2715e679c15b9⟩ (by decide +kernel),
  checkedHints ⟨31293697361635, 10, 0x40f2695679e6a4db33bd1ba0d2a60918c345841c00f6138ac5799e5b9ae4b9⟩ (by decide +kernel),
  checkedHints ⟨31293739501365, 8, 0x2bc607f9aaf58b254e87aa1f4cfaf2abd51ebf7baeec2c779330e8b4363b4ad88a7b132161a2c323a93559b8b42a3e8fa2b08b89ca5c015f238667003f45612104af307d⟩ (by decide +kernel),
  checkedHints ⟨31293739566007, 9, 0x16cd76f8ecb55adecc77d5ba0c2930b1d0f557abca8f5fbdd776114f62642c3458a482a3e8f3358503083ccd001f335848412bcc1f679⟩ (by decide +kernel),
  checkedHints ⟨31293805845559, 11, 0x44660ecb55c1739aded876edb2061a315ec94c0765b5a7ef3af626f2da2c12514b52fe47323052de0aff9751412cbded1808fe949319f011e29c4682b151d46c46d9574fda4c3a8fc385231cbf89e64f11b43fd546dced75⟩ (by decide +kernel),
  checkedHints ⟨31293814164759, 11, 0xa8994ccfa37e5d4559fb29db4fdff6df33123363bae67ef2751e67aa36e87b4874726bbda174e4d698f7b527acaba7ed261d47e1c2918e5fc4f327ccf446a8deeb5cd75⟩ (by decide +kernel),
  checkedHints ⟨31293873215027, 8, 0x115261bd51b11d88d85240470a8fa3d0b0e43183b0841c00f61a121c1539b1d⟩ (by decide +kernel),
  checkedHints ⟨31293873719143, 8, 0x2b8996343df55ebf7baeec524151f4704b0c51841c00f61a121e9abca8d⟩ (by decide +kernel),
  checkedHints ⟨31293873719150, 9, 0x2bdc7ef8b1330d0d8ed2b6bd790c8a724642c20ad68d0c619434761211490a8fa3b0841c00f61214eb42355b985d⟩ (by decide +kernel),
  checkedHints ⟨31293880551227, 9, 0x498dbb2afd1957d47aabd7ef707efa760a3a1a305cddcaaf2a1bf8280765b73ace261b1d0d0df2aa0d655b9071a1be54ca828ea8da4823d16caba7ed261d47e1c2918e5fc4f3279c5b9c1645b1d⟩ (by decide +kernel),
  checkedHints ⟨31293889971751, 8, 0x5c93a63123c8630761083801ec342b15e5875b9⟩ (by decide +kernel),
  checkedHints ⟨31293897311781, 8, 0x36531956ecfcafaf63531e4c111fa385063e007b87ac5796e587705⟩ (by decide +kernel),
  checkedHints ⟨31295286236007, 9, 0x20236aa63baed8c59d739c99c87363b3626199c00fd14139caaeaf33cff5⟩ (by decide +kernel),
  checkedHints ⟨31295286764843, 11, 0x5cbd3ffbe14a782872dccf21d7676bd609e7056e43aa8d88ecf29d518307003e87977bab73828759e479c5d⟩ (by decide +kernel),
  checkedHints ⟨31295291198877, 8, 0x441839d9de4eec8cbdcdf97516e7653b4a4d49551d4067e238547d1d45610b1cd2107514ec9d47003d456121eeabcbb5⟩ (by decide +kernel),
  checkedHints ⟨31295294525805, 9, 0xb2e655cc073b3b0e8f9c800fce6f96eb5c973dd679⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank85 : List ProvedWord := [
  checkedHints ⟨31295359633195, 8, 0x12879d8d2e697dd8f6e961fe52e055d65ce7ce6bbfab26001e712e5790eb829f5⟩ (by decide +kernel),
  checkedHints ⟨31295420392811, 9, 0x4164cc67fd739c146aa8d88edfd332aabd874c000fa1fea1d46ad75c1479⟩ (by decide +kernel),
  checkedHints ⟨31295425285533, 8, 0x159197b9bf2ea2dced67eca77946949a92aa3a80cfc470a8fa3a8ac21639a420ea29d93a8e007a8ac242837babb5⟩ (by decide +kernel),
  checkedHints ⟨31295425289373, 10, 0x165cc14790c84455bfed67eee76cbd9bdb33ecdb6292223f43d6a236151f470a8fa3eb55158718c547e49eb56151b188c0ae107d6a02c9ed4f003f5ab088a42837babb5⟩ (by decide +kernel),
  checkedHints ⟨31295425420317, 7, 0xb2e60a3c864222dced97b1490547d1d4561a49841c00f6111487babb5⟩ (by decide +kernel),
  checkedHints ⟨31295428249403, 11, 0x2286763a1d46a86f6c3b31d94c67d739d9dd8ec6b63fa8f34befa7763d82c9e0adce72a3623b0a1c15b969fb29d83a61d332a001e710eb82b73fd4793eabcd75⟩ (by decide +kernel),
  checkedHints ⟨31295428575579, 10, 0xacf3fe98abfabe634391e767635b69f3082bc6f6d3f653beed8c93a1ce4476001e71ce479feb5d557579⟩ (by decide +kernel),
  checkedHints ⟨31295485404523, 9, 0x402cc6af9fd8deda7eca77fdb19c82332aabd8048f83868e00784d048751ab82a4d1ed⟩ (by decide +kernel),
  checkedHints ⟨31295818912615, 12, 0x22f333551aabb35cd8efd5adecc773d62cae731b999555eee7bf5ec55ebf7b3ede4f6e49824a7773b8deda7ed97bfede31b627516e4db2808fa2fa5d8d53e123b6524c67c0478a7d144682bc49a5f1b93a8eccec29aa3e8a2378c6119db93233f16870e151dd38aadd0aeccecaba7ed261d47e1c2918e5fc4f327e8a2368739eeb63b5cd75⟩ (by decide +kernel),
  checkedHints ⟨31295828067783, 11, 0x10ecfd5adecc76edb9eb3c4d98f72842c3dd72763a692857c833ffc5642bf11f8b5393155bb3390b0f754abb3f733b26312935255475019f88e151f47515842c734841d453b2751c00f515848617579eea5cb0d⟩ (by decide +kernel),
  checkedHints ⟨31371411068647, 7, 0x153192aed6a4ed2c63ed794b3e82a8d98a56c1a3c2ea3ff6001e82a8d988d5a5d⟩ (by decide +kernel),
  checkedHints ⟨31385264332005, 14, 0x299aee03ce7a0f0bfafa3f7ffc9fb3f6d72deb7fff92b7c3b7df82f9cc68de8319f46824e37ab15edd1ecbb65c9b95b6d9f26e0e175cad5526ede477bf6db6088fd1e1743edb6d85063e007b87c2eac746c8dc15f7b42bd5a6d⟩ (by decide +kernel),
  checkedHints ⟨31387810798689, 6, 0x138bb3e463053916b2cba37ad4ed56423ef5a04304c7c4ff0f46def9e1d⟩ (by decide +kernel),
  checkedHints ⟨31392065194135, 7, 0x1de3949a074de55b63b6993055b9cec76476400f6abef275526e8d⟩ (by decide +kernel),
  checkedHints ⟨31422229257453, 8, 0x202f7774d41bfbf6f965ed066a49ef698fd8064f09d79e800f19de9a836f91ed⟩ (by decide +kernel),
  checkedHints ⟨31424175801795, 6, 0x9654b2a654eb6f23de546c796e53b791823801e71de47955d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank86 : List ProvedWord := [
  checkedHints ⟨31457563321707, 10, 0x1fa9f4cc436f4d69fbfad94cc6be99f1c6d166c6007b8d38a4de9a3556747961d⟩ (by decide +kernel),
  checkedHints ⟨31487284413367, 8, 0x82dff3e349a55d1bfa3183801f42957f999d6e679⟩ (by decide +kernel),
  checkedHints ⟨31489104364307, 9, 0x7caf1f414c224ce3fd6275e58093a189d39d80079c6277fa8f26368690d⟩ (by decide +kernel),
  checkedHints ⟨31489444416413, 12, 0x2a2c75f122800f7915d915d0deeb7b31df56c2c4ccce5938acc15bff383767767793ba0f066ada4bec57b8ed9956e7efebb91bfa30215d23b654a334ee5f0cce857a1c1a292ecabf5de0ed90c68f070a0c7c00f70fa1917f9d9d4abecf3539d⟩ (by decide +kernel),
  checkedHints ⟨31495119571345, 9, 0x9556fb70dbd1d847e9ceca778db2e2650bb2d5446d000fa16848fdeaa7547b5b9⟩ (by decide +kernel),
  checkedHints ⟨31503706228960, 9, 0x3dc47ef91f99b47146107003d86856273bdcdf5e1d⟩ (by decide +kernel),
  checkedHints ⟨31503877538743, 9, 0x46661c63e8dd931dbe8c00fa1687d9de7f9ee5b9⟩ (by decide +kernel),
  checkedHints ⟨31508659246823, 7, 0xf4cd54630713f6a8c3a70164f6a7801f7bde87a6bd5⟩ (by decide +kernel),
  checkedHints ⟨31529637121565, 9, 0xf0e66e30e1bc3adca2ec722ba45839571b6cdf6c573257a0db15ec7ccc00f45de1b1cc75e1d6e6f9⟩ (by decide +kernel),
  checkedHints ⟨31529649472439, 13, 0x64733750bf8da43a33beebb1d868d06ded767e635be4adc347f6746c8f62930d67a35d9168d0cedcfb34290ec72c37ec7bc723c73f6cd556eb287b1fcdf0ca7d8be0e57bec9ecc8e72bd56d06da57e4f8693647163f230498d6e95bbf33256f23aec80e27d93e47b0a0c7c00f70fa17d921dde746cc79ab75⟩ (by decide +kernel),
  checkedHints ⟨31529653404341, 8, 0x26e30d667c9e5f6e7d9dad8e586c89b67eaae8ed7263b2003c877d98e5b998b75⟩ (by decide +kernel),
  checkedHints ⟨31529653633975, 8, 0x9b6b7b63778a673eeaa836fe034fb96e468dee5d956cc0d1f6b7b96e7d98e4b6327eaae8ef62774f97cec800f06becf72dcef331⟩ (by decide +kernel),
  checkedHints ⟨31529653635989, 9, 0x41d5b66fb7a3b1633849fb3b5b1cb4ec01e63b2007fb31d7b9de663cd5b9⟩ (by decide +kernel),
  checkedHints ⟨31529653635995, 10, 0x4c2c577ed93ab7dbd1dc270b531bddd58f2cf9a081bd9ff01acdecef22bbdc82b03b2007fb31cf722ba71e6b2d5b9⟩ (by decide +kernel),
  checkedHints ⟨31529653666717, 8, 0xdc66bcafdb464315ce7dd630ebfc2c9876400ff66396e4868aeb75⟩ (by decide +kernel),
  checkedHints ⟨31549030861723, 7, 0x53c602b5e4608fb340e400fd9a719e63af35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank87 : List ProvedWord := [
  checkedHints ⟨31561716295019, 12, 0x81cd2be1d46ab2f4faa8dbcb7f4f7bf43d9bff7d3bb1ec0356793de875d5f7458d56bb6c3bedf9839d9d8d6fea67bf300b27b53c00f5de875fea7bdc5d9e4e27d479⟩ (by decide +kernel),
  checkedHints ⟨31562782164779, 8, 0x17718024a76003e87fa8f3dc9f559d⟩ (by decide +kernel),
  checkedHints ⟨31564065434446, 7, 0x8002be47191e47400f003e476052e7b9⟩ (by decide +kernel),
  checkedHints ⟨31564098571165, 6, 0x267459f767dac3a3f2f4007cf5be7aa90d⟩ (by decide +kernel),
  checkedHints ⟨31565886496999, 8, 0x846d95fb3df6c3dd31ea5f2f921a166247c1cab99f7a316f400f8def43fce2e81f5b9⟩ (by decide +kernel),
  checkedHints ⟨31565886497005, 12, 0x2e1ec666a0ef946d95fb3df6c3d96f30bfe99f0e767633b6ed91b17c051c5bd6924b1f64cf2ff13216691f0708e486859891f07e9d286f99828ef4e02c9e097801e5bdcab99f7a316f400f8defd3b4243fce2e81f679⟩ (by decide +kernel),
  checkedHints ⟨31565890920667, 7, 0x29acc2a3b0e2e9c5e592bf3610e767630d1610785f655ccfbd18b7a007c6f76138e2ecb5⟩ (by decide +kernel),
  checkedHints ⟨31565890922653, 7, 0x1634dd90dee7ad359de4f1771abcb6f1873b3be63083801ec3bce2ecb5e1d⟩ (by decide +kernel),
  checkedHints ⟨31565959277390, 10, 0x3e53f19b7755f1aa95ff76bdb1a7bbf6c8376dd62f375e66d2dc015f23f6fb003db7fb0e1058d89c349824c49e07f4ec0b7d7aa973dc90d⟩ (by decide +kernel),
  checkedHints ⟨31576848160951, 8, 0x43d9d0eb4ed5b63df98259ae6cb7cd2f6757eb002df9db003e7a80d1ede9b31⟩ (by decide +kernel),
  checkedHints ⟨31576948542219, 8, 0x96c6ecfb5f56cee7c7753b1631554b6400f72b9c7869733c9d5⟩ (by decide +kernel),
  checkedHints ⟨31623014194571, 9, 0x881c5553fe5afafcbf49352dce3a3b4bf77afbb70930c845be24f38d36f6b7a3d98a7c94d8a291d53e923e8c52e4c4f0748e11d9574fda4c3a8fc385231cbf89e64f38c8d59d1ed⟩ (by decide +kernel),
  checkedHints ⟨31623874216039, 7, 0x13bfcc0e66233b5eb9c996ba82e8d975f4e62930d1d05b5de9cc007a0b6bb31fe7b9⟩ (by decide +kernel),
  checkedHints ⟨31630514193644, 7, 0x41b727c1aeac439d9db68e2a91637b420e007b0a0d35d588d5⟩ (by decide +kernel),
  checkedHints ⟨31632480945565, 8, 0x3cd3d7cb2a75d9d6cd46ec9b13be5d96aa4c986a5e007cf529b7cb0d21afbd⟩ (by decide +kernel),
  checkedHints ⟨31636923877575, 7, 0x40f5c4ab2f0a6ac6c3adb269031aa3b08f521e49f518f522d8b30b27b0eb6c20e007b08f558cb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank88 : List ProvedWord := [
  checkedHints ⟨31650062868945, 9, 0x10058ea39c63959dbcbd23886cf8e8e71791823801e71be6391e486e8d⟩ (by decide +kernel),
  checkedHints ⟨31650828290231, 8, 0x4463706a6da125ec1839cda6d749882b801e7369b6867b61aa4d⟩ (by decide +kernel),
  checkedHints ⟨31651149175702, 8, 0x459d35fd96f7ed74dd8029cf556ab3b11d898e7ab0dccb7c985063e007b87cf556b2d546bf5⟩ (by decide +kernel),
  checkedHints ⟨31655613974073, 8, 0x481be768b18ce496791c2c9e164f1def27ea8f62b1a0e02c9ed4f1de85063e007b87a0bf3a7129d⟩ (by decide +kernel),
  checkedHints ⟨31655614745915, 10, 0x14a31b1338a5589ee8eef5b8ef1b695328389d415b7beebe1dc4e6002debda0bfbd1ec56341c0593da9e3bd0a0c7c00f70f416274e2957051ed⟩ (by decide +kernel),
  checkedHints ⟨31655614746041, 10, 0x10463626714ab13dd1ddeb71de36d2a72c82fc4e6002debda0bfbd1ec56341c0593da9e3bd0a0c7c00f70f416274e2957051ed⟩ (by decide +kernel),
  checkedHints ⟨31662559070661, 7, 0x858bb3c3da065b2e54c29aa3ac5677d46107003d85632d6fabb5⟩ (by decide +kernel),
  checkedHints ⟨31662674021479, 6, 0x28d9830771addaac65ee682bb76f27e9f003dbb5c6d0c35⟩ (by decide +kernel),
  checkedHints ⟨31662674023975, 8, 0x4f063768e35e7b43da5f60c1dc6b76ab197b9a0aeddbc9fa7c00f6ed71b43d35268d5⟩ (by decide +kernel),
  checkedHints ⟨31662680574148, 7, 0x11d9e1efbb9ad9bed8fccfc8cab7814860b340c00f816f9de62abb5⟩ (by decide +kernel),
  checkedHints ⟨31662738001507, 6, 0x200cf1544763d72c6f9f8be72b6cc56c0218263e27f87a36f7d539⟩ (by decide +kernel),
  checkedHints ⟨31662741134403, 7, 0x8285bb539b9d71d818cb27427547ac2769eb460e007d0b7686f5391ed⟩ (by decide +kernel),
  checkedHints ⟨31662741134405, 6, 0x5c9346d14b4a1216ed71d89daec9a36bd6e06307003e86f96ed1ed⟩ (by decide +kernel),
  checkedHints ⟨31662741144115, 8, 0x1a26b7c12e55372f4e2a929c7f138fa6b95b662b74bcfa74cf860e007d0f4d4e7fb61a8d5⟩ (by decide +kernel),
  checkedHints ⟨31662780875447, 8, 0x47634b1fb31caf3b5ac36567577cd5df641ac75b62ecf800f21d76babbbcaf331⟩ (by decide +kernel),
  checkedHints ⟨31662827766173, 7, 0x31c6614d51e39f648ff6b3b1c99d935fdfb5f83041c00f61a171af0ecb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank89 : List ProvedWord := [
  checkedHints ⟨31662915487830, 8, 0x3b3cd97dbaf6096715487586d02630c75a06007c0bbcdf549b3171d⟩ (by decide +kernel),
  checkedHints ⟨31662927781037, 8, 0x44195b65ffef67dba8e8522fe3ccf8c8ff46c3e3a107003d8685588aebf5⟩ (by decide +kernel),
  checkedHints ⟨31662931217510, 8, 0x4ebd826376b15487586cb15cbf6cc56c191c00f815daa4dbeb3171d⟩ (by decide +kernel),
  checkedHints ⟨31662948747350, 7, 0xe9661d75cadb315b05ccd8ce63415d841748ed2eda06007c0a0bb1cbaedf5⟩ (by decide +kernel),
  checkedHints ⟨31662949009478, 7, 0x230715597a5d7fdd872b6cc56c30c75a06007c0bbcbaedf59ed⟩ (by decide +kernel),
  checkedHints ⟨31666822645787, 8, 0x80e747de1d979338e355e7abb79601cf0ec61a2c20e007b09c5798ebbccb5⟩ (by decide +kernel),
  checkedHints ⟨31667092325145, 9, 0x406b331afb28bbdc9d596a0ac3aab3b1eb22e60ec801fecc728bbdc90d96a71⟩ (by decide +kernel),
  checkedHints ⟨31667121553821, 9, 0x7d8f1b31853547f671b4b7d8e567673358be49bda38a673bccf6fd2bf27df9992b7764d7f618a7c4f91ee7b61418f801ee1f42fb38d486cb5⟩ (by decide +kernel),
  checkedHints ⟨31683143736715, 9, 0x24b6857ad3f7f5dacf61db69296f852dce3a3acbdef5f76c993388049e71e6da6de8f6629f253628a4754fa48fa314b9313c1d23847655d3f6930ea3f0e148c72fe27993ce32347b645⟩ (by decide +kernel),
  checkedHints ⟨31683147607502, 6, 0x115938162af0b73b4636df0c8e007c0b157851ed⟩ (by decide +kernel),
  checkedHints ⟨31687639765385, 8, 0x13a3363294e62d44551e9385482cd23847f4a0ba7c4a393154e0d2bb56f857a8e71314f929b14523aa7d247d18a5c989e0e91c23b2ae9fb498751f870a46397f13cc9e71789f5⟩ (by decide +kernel),
  checkedHints ⟨31699152342429, 9, 0xef18146bddc8ff6819efdb9d94ef7ac6c62c642c247fb51bac99253c8ea493182a388fd1d8414a125191d070e1058d89c349824c49e07b090bc7babb5⟩ (by decide +kernel),
  checkedHints ⟨31699181637069, 7, 0x1028f03183801f437cef3c3a07d⟩ (by decide +kernel),
  checkedHints ⟨31699187928525, 5, 0x10007df3bcb0d⟩ (by decide +kernel),
  checkedHints ⟨31699253734862, 8, 0x8e8e2adceca773d34cf95f32a75b5df8cfb98c647003e059ebc2df555d1ed⟩ (by decide +kernel),
  checkedHints ⟨31714287147667, 7, 0x1138a3f43ac36adb1e4608e0079c7a6a733129d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank90 : List ProvedWord := [
  checkedHints ⟨31715260410038, 8, 0x2c1866d61b09d9f99f91956f02e6fecf93003df98177998ef5a9d⟩ (by decide +kernel),
  checkedHints ⟨31715561055531, 8, 0x819797c6c67171dbc8c11c00f38c73d347979d95d⟩ (by decide +kernel),
  checkedHints ⟨31718479706267, 8, 0x23127314747e9404778b0d16051f43da7c4a549cd25e4ea3b0908a48547d1d8420e007b090bc4e3bcc75⟩ (by decide +kernel),
  checkedHints ⟨31718523390615, 7, 0x1c0f1ff34ed45ed17ce28c5635a7c6ac37e0c086098f89fe1fdd55ae8d71d⟩ (by decide +kernel),
  checkedHints ⟨31719551187127, 10, 0x13e260bddc8662c39bfb39db2f6a49bf2c3613b06475240ac2bea97c298519e9d2532a3e8f11d85f97c9824a323a0e0a4c694ec9ed4f617e48663bcef5⟩ (by decide +kernel),
  checkedHints ⟨31719553280183, 8, 0x1030a969f947134632add8484e76191d4902b0afaa5f0a61467a7494ca8fa3c4761049464741c1498d29d93da9ec243bcd4eef5⟩ (by decide +kernel),
  checkedHints ⟨31719851863495, 9, 0x34938e33f27edd51b1d18d27057524de8e0aff9759a435c760615ea3aced9574fda4c3a8fc385231cbf89e64f51486c7353bfbd⟩ (by decide +kernel),
  checkedHints ⟨31719851866567, 8, 0x1714c18cfb482e9f19f12f51f24dab33d38019dab7c2bd47655d3f6930ea3f0e148c72fe27993d6690dd5d⟩ (by decide +kernel),
  checkedHints ⟨31719851875222, 8, 0x363e63fbb310b19fdd79ecc557a23ed68ea863f13586e65a4b31857a8eb3b1c19c8e23f470a0c7c00f70f89a2355aeaed75⟩ (by decide +kernel),
  checkedHints ⟨31719852020105, 7, 0x48a655ed2fd88fbe9d951011fd28019ea39c5676629f253628a4754fa48fa314b9313c1d23847655d3f6930ea3f0e148c72fe27993ce2f1a1d⟩ (by decide +kernel),
  checkedHints ⟨31719852055939, 8, 0x8492014da39c5e2c36adb3d28793a8e7159da8d98a7c94d8a291d53e923e8c52e4c4f0748e11d9574fda4c3a8fc385231cbf89e64f38bc662fbd⟩ (by decide +kernel),
  checkedHints ⟨31719856021702, 8, 0x81f95cc682bc0a323801f02c72755e777abd5⟩ (by decide +kernel),
  checkedHints ⟨31719856021915, 8, 0x46acc7899c7a6c72b3bba3a49bc8c11c00f38c73d3479d1b87d⟩ (by decide +kernel),
  checkedHints ⟨31719856023685, 8, 0x29b9f4ceaf89c9a96b98d057be4747003ef98e4eaeaeab579d⟩ (by decide +kernel),
  checkedHints ⟨31719856025035, 7, 0x1036338b8ede4608e0079c6391e74690d⟩ (by decide +kernel),
  checkedHints ⟨31719856049863, 6, 0x106c6007c73ec9d5a9d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank91 : List ProvedWord := [
  checkedHints ⟨31731275926727, 8, 0x1188e7a9d6c765aabb6fc8c02686c007d0cf53aac3ac37b9⟩ (by decide +kernel),
  checkedHints ⟨31731314361271, 6, 0x684f6261cd4fdd8ed2599873b6107003d8685e17b9⟩ (by decide +kernel),
  checkedHints ⟨31731339540826, 6, 0x5d268a3083801ec3421bdfed⟩ (by decide +kernel),
  checkedHints ⟨31731364564423, 7, 0x124b497d85c7653b4a4d490547d1d45610b1cd210751458c00f515848779a9d⟩ (by decide +kernel),
  checkedHints ⟨31731364597149, 8, 0x9926f11e2ecb0ef87b3df9858c848ff6b3b51bac99253c8ea493182a388fd1d8414a125191d070e1058d89c349824c49e07b090bc7babb5⟩ (by decide +kernel),
  checkedHints ⟨31731379244487, 7, 0x1599f5356fba8e6245931e5f083801ec33158cb5a9d⟩ (by decide +kernel),
  checkedHints ⟨31731380948423, 7, 0x4a49f36b526b1d5f5676a362c67c4d29c20f1da1c20b1b138693049893c0f6158cb5a9d⟩ (by decide +kernel),
  checkedHints ⟨31731383176903, 6, 0x2524ea776b586c0e1058d89c349824c49e07df549b31⟩ (by decide +kernel),
  checkedHints ⟨31731393498435, 8, 0x2e4606f546d676ebfe618394d6ed1b1b7694ef93f4f801eddae368437a3cdf5⟩ (by decide +kernel),
  checkedHints ⟨31731393891405, 8, 0xb8cfe8dbccb1bd6b77602ade8485c77818c1c00fa1be77961de1d⟩ (by decide +kernel),
  checkedHints ⟨31731393891790, 6, 0x27c9b0eb8eca772c69463076140c00f8168587779⟩ (by decide +kernel),
  checkedHints ⟨31731400183243, 8, 0x778eaf83cb70deb8eca76791823801e710deef23cdf5⟩ (by decide +kernel),
  checkedHints ⟨31731410405851, 5, 0x296d860e007d086f479⟩ (by decide +kernel),
  checkedHints ⟨31731410406301, 5, 0x71a65094ec60e007d0e35e1d⟩ (by decide +kernel),
  checkedHints ⟨31731411750343, 10, 0x6ca74f86b5def986a8a5dfe4fcb572b6cd4f715b0c4a2a3ac5da96fab3b51b329b8a6b16ab436a499633d4ac6ac6b19ead55d961d8731995fa3aefb9edaf3364a71359514932b713088fd1f69e850389e6575df73db38a53e89332a92cfca80aacff9532a1418f801ee1f657a1562ed65adf5⟩ (by decide +kernel),
  checkedHints ⟨31731466947283, 6, 0x94c6f23047003ce29cdf529d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank92 : List ProvedWord := [
  checkedHints ⟨31749395453671, 9, 0x850cf575db5fdbd6d2b6086f5ab7fec4ffb09f6ddd8ca3a105fd976c30713f46b29f5ef400fe9da191a0367abae8d5⟩ (by decide +kernel),
  checkedHints ⟨31751043816685, 7, 0x9d4742a0d27fec8be9ccf1d6dfed77d841fb7d800f415868541ab1⟩ (by decide +kernel),
  checkedHints ⟨31751164544819, 9, 0x2749a0982c9edbfda0f602c9ed4f003d05cea710ea7d5b9⟩ (by decide +kernel),
  checkedHints ⟨31751515682215, 10, 0xd098ac6794b3f13bdbf667505e9b314ad9f4c5630093e27505a1667b731b3e003d0589da157a9f5988d5⟩ (by decide +kernel),
  checkedHints ⟨31751515682221, 8, 0x276fcd05be767635b89d06fc27a77dcc6cf800f4162768541b7ca55⟩ (by decide +kernel),
  checkedHints ⟨31753526646967, 9, 0x9c57295bb26e93fecedadf2bc1dfe118e676da8cefbae98c2b1849f5bd99ec2831f003dc3d7ae0d4abcd679⟩ (by decide +kernel),
  checkedHints ⟨31757182983335, 8, 0xff732c300dc6ad3b996b101be8c630bf5841c00f6101bbcac55af4d⟩ (by decide +kernel),
  checkedHints ⟨31759754351155, 10, 0x10c9dce44762369d6002c9ed4f003d0538c8b07deaa3cc35⟩ (by decide +kernel),
  checkedHints ⟨31760819299694, 10, 0x578c9231ed89dd9db6f6bd695b0c667d49267c1302e8edcee37b05bdfe747b81dce4f28e05d1be5ec2c5188d074a762c091f070d1c00f09a09817f989d1edee5b9⟩ (by decide +kernel),
  checkedHints ⟨31761848146103, 8, 0x4563f5d766b7b9eb2ca9d77ebdbe8ccab53ec2831f003dc3edaf73dd79abb5⟩ (by decide +kernel),
  checkedHints ⟨31765767919815, 6, 0xae8d3b400d2fb27a36fadb0086098f89fe1e8db8f5⟩ (by decide +kernel),
  checkedHints ⟨31765807762668, 6, 0x4e9341a459bda63f608384e800f09d6141ab1⟩ (by decide +kernel),
  checkedHints ⟨31765942502163, 8, 0xe0e85f3627421c92fdd8ec041c00f61a14e322f721bd⟩ (by decide +kernel),
  checkedHints ⟨31765967801245, 6, 0x9146107003d868685e1d⟩ (by decide +kernel),
  checkedHints ⟨31766038451943, 8, 0x162cc1cd8edeb785992768dbd7231eb7612fe58e4b3ca31eb425db1863071ea164fd6d801e3d68646bae8d5⟩ (by decide +kernel),
  checkedHints ⟨31766038453485, 7, 0x2be34ece85d9f6b61d85189dbadb311a36bd6860e33a003c67685bb6f9e1d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank93 : List ProvedWord := [
  checkedHints ⟨31766076231111, 5, 0x1751841c00f6158df5⟩ (by decide +kernel),
  checkedHints ⟨31767941760827, 8, 0x563d80024f03c00fcea710eabc9f5⟩ (by decide +kernel),
  checkedHints ⟨31769886755542, 8, 0x8dd3beb1d5a76c365f58ed861d1a1cd8ec083b1620ae0079cd8163adf56eb31⟩ (by decide +kernel),
  checkedHints ⟨31769897435283, 9, 0x473355596b0dbd1d8d1f4bcbcfaf2c7ac9798183801f4243bfcf756eb2d5b9⟩ (by decide +kernel),
  checkedHints ⟨31769897435683, 8, 0x5557adf0975cac36c46d4ecdeb5bbb4b1f7525ec307003e87baff28badcb75⟩ (by decide +kernel),
  checkedHints ⟨31769899896347, 8, 0x3dd30e8f1a9c63abcb27267107363b45496f841c00f6138e35ee63acb5⟩ (by decide +kernel),
  checkedHints ⟨31769903366455, 7, 0x476a33b5eb1aced2731158e62ecb55068e1a3d0a4a4d64f003e8598ef2ed7b9⟩ (by decide +kernel),
  checkedHints ⟨31769904152803, 7, 0x249660d1ce25cf73b5a77333bfeb0007ecf4e2bc97331⟩ (by decide +kernel),
  checkedHints ⟨31769904185411, 8, 0x14c338f75af5843a4bdff59526f3e8f5898f6b586c003c874e33196a5cb75⟩ (by decide +kernel),
  checkedHints ⟨31769926699227, 6, 0x140c1cbd6c9a5853f4a063547a161c8630761083801ec3432d579⟩ (by decide +kernel),
  checkedHints ⟨31770153693421, 9, 0x9060b6aded49ebc5bab36cbc98736d5bb633b3a8f2acb6ad77f5b5519088d8a48547d1d8420e007b090bc6daf72bd4b9⟩ (by decide +kernel),
  checkedHints ⟨31770169422061, 10, 0x8b2cfb966b8dbb3f733b25ef97b5e985eb8db6d4676ddb0ded5edb36c111fa3a4f7eaa5276d4164fb6bbdacdb05063e007b87db55eab1b9dee4b9⟩ (by decide +kernel),
  checkedHints ⟨31770171310741, 9, 0x17b19d5b1daf5889f67eaae8edf263e4f2ffb3b5ac363b3ed6003c875dacc7796e79ab75⟩ (by decide +kernel),
  checkedHints ⟨31774194797805, 7, 0x2773a3733b92dd9f5e4d8687393b751841c00f6158b0dee4b9⟩ (by decide +kernel),
  checkedHints ⟨31774230318535, 6, 0x2bc9934818d51d8487a8c20e007b0ac65adf5⟩ (by decide +kernel),
  checkedHints ⟨31774248420649, 9, 0x244ccb9a5e94effb60e2ee6c7767ef46fface18233390e7bac001e71be6455e6c74b91ed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank94 : List ProvedWord := [
  checkedHints ⟨31774255743207, 8, 0x2fe58f87393b5eb014d63b3f7a3733b20f68e28c20e007b0d0ac645fe7b9⟩ (by decide +kernel),
  checkedHints ⟨31774258956007, 5, 0x2000fa1fe7b9⟩ (by decide +kernel),
  checkedHints ⟨31774289299931, 5, 0x185f38a3083801ec3421bd⟩ (by decide +kernel),
  checkedHints ⟨31774333339447, 6, 0xcb1eb725f0d1f1a98fb16302e94ec4b3003c1771acc7b9⟩ (by decide +kernel),
  checkedHints ⟨31774333339495, 6, 0x1068e63ef8a7cc63a70164f6a7801ebdbcc7b9⟩ (by decide +kernel),
  checkedHints ⟨31774341910711, 8, 0x11cc6aa304ab5fedf319f13c1c00f04ab5de526e4e8d5⟩ (by decide +kernel),
  checkedHints ⟨31774350247790, 5, 0x2206007c0bbcd0d⟩ (by decide +kernel),
  checkedHints ⟨31774350262747, 9, 0x4467abe601777b47931fb59fb63fd891a23b00078ce9c6468f3fd506f35⟩ (by decide +kernel),
  checkedHints ⟨31774358378215, 7, 0x22db537ef2863e0484c9849e095ed3e2783801e0991a937b9⟩ (by decide +kernel),
  checkedHints ⟨31774362830702, 5, 0xba8c20e007b0ac78fd⟩ (by decide +kernel),
  checkedHints ⟨31774362834349, 6, 0x858c107003d877958bb5⟩ (by decide +kernel),
  checkedHints ⟨31774417110755, 5, 0x2a63001e714e7b9⟩ (by decide +kernel),
  checkedHints ⟨31776322573159, 9, 0x4535ce637bb9d94efbb66739d4d7c39b1daf59a745f349c24c003e9ad0e73fccf3dcff5⟩ (by decide +kernel),
  checkedHints ⟨31776323102059, 9, 0x83faff23c8963b89ed51e7faff21c875d9d87f5d5f43a88ede580b3e49860fb54007ed5a1fe7fa8751e579⟩ (by decide +kernel),
  checkedHints ⟨31776327536029, 9, 0x420fea8712cbfbc8750e767793b59661d6e7653bdebf898f10872acb6fd6c0a3e87b4f894a939a4bc9d4761211490a8fa3b0841c00f612178875eeabcbb5⟩ (by decide +kernel),
  checkedHints ⟨31776395970403, 7, 0x2773a37b3f65d6034738800f38cc7b9ce7f9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank95 : List ProvedWord := [
  checkedHints ⟨31776395970410, 8, 0x2002382b191c00f814e21d5792e5b9⟩ (by decide +kernel),
  checkedHints ⟨31776410967277, 6, 0x279312304873e107003d8726ac4b9⟩ (by decide +kernel),
  checkedHints ⟨31778483153075, 10, 0x1aa9815987233bc9d990c60ec30da5519d38593f2ad4fb083801ec3f56871aaf3fcc35⟩ (by decide +kernel),
  checkedHints ⟨31778485765863, 7, 0x1d136c98667beee8dcced88c091f07bee88c75466b1b52f03efba09fe7b9⟩ (by decide +kernel),
  checkedHints ⟨31778487010231, 7, 0x10001f4263779fe7b9⟩ (by decide +kernel),
  checkedHints ⟨31778491796123, 9, 0x45e4ce38d5795aede5d060c30db45954674e164fcab53ec20e007b0fd538ef2bccb5⟩ (by decide +kernel),
  checkedHints ⟨31783006591643, 6, 0x43c8c11d05001e829c53929d⟩ (by decide +kernel),
  checkedHints ⟨31783056442293, 7, 0xc24ce261caf5c14d727ece36da1868fecc723b2f671b63b2007fb31ccc7b9⟩ (by decide +kernel),
  checkedHints ⟨31783056444309, 8, 0x1960e7cd0df47ecc72d3b1d97b38db1d9003fd98e662757b9⟩ (by decide +kernel),
  checkedHints ⟨31783357007419, 10, 0x24118f942d16258c0ae7473bd0259893c049f3bd61a14e2a3d830a0b42d16963083a0a003d0561a14e20377929d⟩ (by decide +kernel),
  checkedHints ⟨31783357011511, 9, 0x28399c685f963bc99d1f4e8049fd3ac2a3d820e82800f4158406d0bbcc35⟩ (by decide +kernel),
  checkedHints ⟨31783402936039, 7, 0x8f549bbcdeca17ada8a6293c1ea8c3a70164f6a7801f7bde852ac35⟩ (by decide +kernel),
  checkedHints ⟨31783415731771, 10, 0x10f1d27e77adcb8599c4e58d0af9514f898d0af3bd6103facbf753b142035b7fbceda0f60863167838c1e77ac281841c77a02c9ed4f003e77ac34203685fed29d⟩ (by decide +kernel),
  checkedHints ⟨31783418664679, 8, 0x11eae2fd93779bdc0f74beb9395fa0bfb5c4e8646bd6c024fd6d05fdc0edf477bd183f4e8d653ebde801fd3b432352ac35⟩ (by decide +kernel),
  checkedHints ⟨31783418925751, 9, 0x43d5c5fb26ef37b81ee97d7272bf417f6b89d0c8d7ad8049fada0bfb81dfd18c1fa74007f4ed0c8d4ab0d679⟩ (by decide +kernel),
  checkedHints ⟨31783419121003, 7, 0x1451b65a2cf89953818e849f14eab742b827d7ec1a4f07a168b551874e02c9ed4f003ef7bd0a09fed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank96 : List ProvedWord := [
  checkedHints ⟨31783419383179, 9, 0x343c7f7cbde609f2a79332a75b0349e0f42d0f68b297adbfda0f65af4e7dd51874e02c9ed4f003ef7bd2f68504f351ed⟩ (by decide +kernel),
  checkedHints ⟨31783486756583, 6, 0x1b89830713f5bb47ad09f63594faf7a007f4eb76d08d5⟩ (by decide +kernel),
  checkedHints ⟨31783486768691, 8, 0xbd19439bfb71de36f0b31a318389fa02c9ed4f003e77b42037fac35⟩ (by decide +kernel),
  checkedHints ⟨31783537088231, 7, 0x69ad2fa85eb695b5518c1c4fd6ed1eb427dd51874e02c9ed4f003ef7bb76d08d5⟩ (by decide +kernel),
  checkedHints ⟨31783537104443, 8, 0x323857c3837a706a79f6fd76b3ec68c60e27e80b27b53c00f9ded0c8a03539⟩ (by decide +kernel),
  checkedHints ⟨31783537104499, 8, 0x592743c231113f91c2ae4077f2b19f6fd76b3ee46f0b31a318389fa02c9ed4f003e77b4203617539⟩ (by decide +kernel),
  checkedHints ⟨31783537153735, 7, 0xf6fba5f012782fefb7ee07754630713f6a8c3a70164f6a7801f7bde86468d5⟩ (by decide +kernel),
  checkedHints ⟨31783537349558, 8, 0x245b51b3cfa1f3be97d76a7fa8fbf9428ffda76d28c60ec257fb40c0593da9e007cef605a156b07d⟩ (by decide +kernel),
  checkedHints ⟨31783537350458, 8, 0x250a3ff747fb4edcef34a3183b095fed030164f6a7801f3bd8168406ab5⟩ (by decide +kernel),
  checkedHints ⟨31783593515191, 8, 0x21a1af5a1d69d9493001ebd7b9a5d83ecc679⟩ (by decide +kernel),
  checkedHints ⟨31783753094887, 7, 0x10d4edb537ed2766c4fa75d75eb695b5966c59def46b29f5ef44fd0218263e27f87f4ebae8d5a5d⟩ (by decide +kernel),
  checkedHints ⟨31783955990721, 9, 0x2be3949a5f049d5eebe1d94d99d523f47ae5b77c60007d0df3d548fd3aa9cbd5⟩ (by decide +kernel),
  checkedHints ⟨31784488421179, 9, 0x22ab394ba07b970b3389cb1a15c77a324ca9e28ef330057263dcba15e77acbf753b277ab9393f547bf9ecc0d0718b3c1c77ac8634783cef528c0b1e4741c0593da9e3bd0a0c7c00f70f9ded080dfed29d⟩ (by decide +kernel),
  checkedHints ⟨31784492860689, 8, 0x87f6b8dd6d3dfef47b89ef0f98e7da28c789a15e84007d0ff69d583e8f6c8d⟩ (by decide +kernel),
  checkedHints ⟨31784492862926, 5, 0x4307056323801f02d09d5⟩ (by decide +kernel),
  checkedHints ⟨31787351573031, 8, 0xb09b1a65c87233beeb81d52f931c6dc758f93cbfeced6b0d8ecfb5800fd9ebb598ef25cb75⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank97 : List ProvedWord := [
  checkedHints ⟨31788416993851, 8, 0xa38c96304d4ec7c4f0769a50c00f614124bbbc8aeb75⟩ (by decide +kernel),
  checkedHints ⟨31799968271047, 7, 0x41972cfdf5dad2e5a7681cf86cceea76149b11d55b67526003f67bc36fa97331⟩ (by decide +kernel),
  checkedHints ⟨31799993044167, 8, 0x21d93ad994c9eaecb55030d4ae04d0d9f13c1c00f04cf53aac37b9⟩ (by decide +kernel),
  checkedHints ⟨31800033904078, 6, 0x841872ddbea3083801ec2b1ee4b9⟩ (by decide +kernel),
  checkedHints ⟨31800052702425, 8, 0x1078deab8effb61c7baf876000f38df29cbd51ed29d⟩ (by decide +kernel),
  checkedHints ⟨31800113368427, 6, 0x12b7d3eddae3b29d8f24cfb76acec4ed3d68c1c00fa16ed1e779⟩ (by decide +kernel),
  checkedHints ⟨31800152825033, 7, 0x22acc52dfa3214e437ae3b6aceaf8f23047003ce37c86f5391ed⟩ (by decide +kernel),
  checkedHints ⟨31800165436612, 7, 0x45b2e562b6146024d8662b14eb751841c00f6158cc65adf5⟩ (by decide +kernel),
  checkedHints ⟨31800180104251, 7, 0x12f7fa7d3971dff6c0a2be0e307cea0049e07801f9d685391ed⟩ (by decide +kernel),
  checkedHints ⟨31800186392123, 6, 0x94c715597a23b1eb11b372b6cc56c6191b5e4608e0079c597b7d539⟩ (by decide +kernel),
  checkedHints ⟨31800186395833, 9, 0x46754e5c77fdb714c000b7a95f07791823e750024f03c00fcea71be5391ed⟩ (by decide +kernel),
  checkedHints ⟨31800228219427, 9, 0x2634c6b3379765db76931f13c1da6943003d8504ef3ec835fe7b9⟩ (by decide +kernel),
  checkedHints ⟨31800233198519, 9, 0xcd66a1398d4fb098f2fd0b1cb0d8b18c8ff46c323d841c00f61a171acc706b75⟩ (by decide +kernel),
  checkedHints ⟨31800236573337, 9, 0x211d51ff64e2bcf35eaec7ac2b9b7919fde3765db6001e71de7d915dee79acb5⟩ (by decide +kernel),
  checkedHints ⟨31800237359891, 9, 0xa6e6398d790dee0d38acec7acca71c6bd6f2398acfb034738c72001e718e663837b90decb5⟩ (by decide +kernel),
  checkedHints ⟨31800237392397, 10, 0x2375c77fd921e916b2f1a739f67c258f1abb3ed6c6dbe6acf801eb3d8e7875c74574b9ee6f9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank98 : List ProvedWord := [
  checkedHints ⟨31800237392567, 6, 0x412cf6b586c003c8763998b75⟩ (by decide +kernel),
  checkedHints ⟨31800252572429, 9, 0x9938cf5b726e53d5ef8dafe979a36b2fb3a9b3f4930e277c94ec747003ef98e4eabceeae9ef4b9⟩ (by decide +kernel),
  checkedHints ⟨31800253484261, 8, 0x42f9e1d0e6a7ef8766c725352d47363ec8b8e326a9c676c9b1801f1cdf55ebc3b7cbd5⟩ (by decide +kernel),
  checkedHints ⟨31800371053079, 9, 0x4bc6adbb3ec1b61dc97c18e57ed98ade34d7261a3c72003e3998baeb7235546a4d⟩ (by decide +kernel),
  checkedHints ⟨31800387968173, 4, 0x2001f7cb0d⟩ (by decide +kernel),
  checkedHints ⟨31800388010710, 7, 0x2933081801f02c55de526b75⟩ (by decide +kernel),
  checkedHints ⟨31800396093159, 6, 0x903a9bf63208f810c131f13fc3dd746aa4d⟩ (by decide +kernel),
  checkedHints ⟨31800400284868, 7, 0x94f67ce562b6bc9934818d51d8487a8c20e007b0ac65af0edf5⟩ (by decide +kernel),
  checkedHints ⟨31800400317335, 8, 0x22858aad3b61b56d8c29aa3c731548ff6b3ba498e56d98adf83041c00f61a171adf596b31⟩ (by decide +kernel),
  checkedHints ⟨31800400547438, 6, 0x9518e56d98ad9363feff51841c00f6158baedf5⟩ (by decide +kernel),
  checkedHints ⟨31800421289671, 4, 0x1000fbeb31⟩ (by decide +kernel),
  checkedHints ⟨31804244732087, 9, 0x9ba6e574770db79edc33ba36166a73beeda06fa3610e6a7ec676ddb031a4f449ec5fe8147d0f69f129527349793a8ec242cd4f469aa93d1490a8fa3b0841c00f612166af1e1bbcdf5⟩ (by decide +kernel),
  checkedHints ⟨31804244996333, 10, 0x2b8980f3767eaf0f76bdbf6f8b3e5ecfa33ed6eab5dfd6ef33551b087233beeb0c3edd11b5ee652d3f28e8d057612178aa8c8446c5242a3e8ec2107003d8485e3dd5badb52e679⟩ (by decide +kernel),
  checkedHints ⟨31804246493895, 8, 0x4098f2fb75bea5cc7569db0dc773d9f643d855194306c764f70fd1add4b98eb31⟩ (by decide +kernel),
  checkedHints ⟨31804246632134, 9, 0x105e5e74874276c36d19855997b9a0af02a06007c0ae34875e75ba97331⟩ (by decide +kernel),
  checkedHints ⟨31804247248077, 9, 0xb54c56d719caf767d8c34b190873c3b2b182addc76007ef25cdf3dcc75e1d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank99 : List ProvedWord := [
  checkedHints ⟨31804247771931, 8, 0x41bcbb51e4ead16b8b55f1c9bb559da64c003ddaf0dde47921a71⟩ (by decide +kernel),
  checkedHints ⟨31804247877815, 7, 0x5f41cff318007b35eeadd67979d⟩ (by decide +kernel),
  checkedHints ⟨31804247951894, 11, 0x4336b7ceab4ed86d3b69ae92f9fd36e528cecb550fcb9ceffb6323801f02ef37d5dac756ea53b31⟩ (by decide +kernel),
  checkedHints ⟨31804254752374, 11, 0x433fdcf9179ff355585bedf1fd8dad8ed836c08d17b53b25ee2acb7de4723d45f6e7fb24969d8946247c1d8516d231e5f91eb4ec323b9fd001ee7f60561412ed7f921dee5b9⟩ (by decide +kernel),
  checkedHints ⟨31804255569639, 7, 0xaa76b7c24366706b53b99dacb3b6d2db55b4091f07231d519ac6d4bc0f04835fe7b9⟩ (by decide +kernel),
  checkedHints ⟨31804255601159, 8, 0x43c9ae4f1a835a9d92f60f89e0ec2d24c867003d8504f7506bfcb75⟩ (by decide +kernel),
  checkedHints ⟨31804255603259, 8, 0x8635a9d92f6f06d34e778db1f13c1da6943003d8504f75fe63ab75⟩ (by decide +kernel),
  checkedHints ⟨31804256813603, 8, 0x9b268531a4c138d5dad4ec30dd91accecb550e262adc138db001f43bcbb5fe7b9⟩ (by decide +kernel),
  checkedHints ⟨31804256815579, 10, 0xa98d429d5eaed6772db04ed7c8eabd7c3b0e26ed7d7ee677c462526b27801f42d0bb5fe63af7275479⟩ (by decide +kernel),
  checkedHints ⟨31804256816017, 10, 0x2076a095e4eaf576b3b1eb039b1daf5f0ec131e358eb53b99d80d4e7653bc6d86aa003e85dac75de7f93abdccb5⟩ (by decide +kernel),
  checkedHints ⟨31804256823667, 7, 0xf2e6231825dafafdf2f7c462526b27801f42d0bb5fe7b9⟩ (by decide +kernel),
  checkedHints ⟨31804258943927, 10, 0x942d8ec677dd6bd6bc9b24daad0dcc31c530d6e33fdde662d55d9cc981471aced1cb46867a1586cf932526d4e224fe8d9fe27d93c2831f003dc3e8598ef2ed79ab75⟩ (by decide +kernel),
  checkedHints ⟨31804259471047, 10, 0x2d33184cc4a4589a40c6a8ec33158ba8c20e007b0ac6632d579beb1d4b9⟩ (by decide +kernel),
  checkedHints ⟨31804259568877, 8, 0xb866d56d7b61d8adbb3ef866073c3b19df51841c00f6158f725cc75e1d⟩ (by decide +kernel),
  checkedHints ⟨31804260945977, 9, 0x438befdadbdd7dfad953aef9b62adf7df7667addb7f5319715f231d08736d467605063e007b879c6daf73bcbf5b9d⟩ (by decide +kernel),
  checkedHints ⟨31804261376219, 8, 0x1014c395e4ce2bcf576b5dbcb01a8a63faa7106a1caf5830c36d16083801ec3f54e20d5bacb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank100 : List ProvedWord := [
  checkedHints ⟨31804261542107, 7, 0x40e7876269031aa3b09c579eaec073c3b1868b083801ec2715e63acb5⟩ (by decide +kernel),
  checkedHints ⟨31804261605595, 7, 0x80a61caf26715e7abb79607cde841aa079dc4e841a8721868b083801ec27106abccb5⟩ (by decide +kernel),
  checkedHints ⟨31804262222535, 9, 0x82fa9727576b5a76c36546714eaab75b66fb60ac6007dae9d56ea5cc75d1b31⟩ (by decide +kernel),
  checkedHints ⟨31804262854227, 9, 0x20f19d506ad3b09db4a665547ed74e275579eaee5b763319180079c4eab0dee63a8f331⟩ (by decide +kernel),
  checkedHints ⟨31804263042285, 7, 0x117c66c6007df25cf731d679⟩ (by decide +kernel),
  checkedHints ⟨31804263105095, 8, 0x27953aeceb6035b1daf5871376a0d6a765d6068eed76b4003c1abb598ff3dcf35⟩ (by decide +kernel),
  checkedHints ⟨31804263105173, 9, 0x4f2a75d9d6c06b63b5eb05a7055bcc41a9cef1b6068eed76b7626003c1abb598ef3dcf35⟩ (by decide +kernel),
  checkedHints ⟨31804263107035, 8, 0xbb4c3d7426e0c4a4d64f003e8538bb5ee65a90d⟩ (by decide +kernel),
  checkedHints ⟨31804263107483, 8, 0x203b5de65af720afb8c8c6003ddaef3dccb53890d⟩ (by decide +kernel),
  checkedHints ⟨31804263108039, 8, 0xf97f9f76fcd9f76bc3b5eb0cb32526b27801f42cc7f961bdcf35⟩ (by decide +kernel),
  checkedHints ⟨31804263138934, 8, 0x90e6098fb976a43bc7eb0d8aaadd60c8e007c0a43aed78fd6eb31⟩ (by decide +kernel),
  checkedHints ⟨31804263139046, 9, 0xc098429931973dcbb5dade3f586f4660323801f0290ebb5e3f5ba97331⟩ (by decide +kernel),
  checkedHints ⟨31804263440539, 8, 0xbd26dcf576f2c7ac0388350e6f26f23047003ce20d579eeadccb5⟩ (by decide +kernel),
  checkedHints ⟨31804263465690, 8, 0x154983c8c11d8503003e05388356eadccb5⟩ (by decide +kernel),
  checkedHints ⟨31804263473875, 8, 0x4439db2f3de8ef626286791823801e7106b316eb2d5b9⟩ (by decide +kernel),
  checkedHints ⟨31804263924243, 8, 0x23c60c6c9c6bf31eaec7adac64c78d586c003ce38d6620d65ab75⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank101 : List ProvedWord := [
  checkedHints ⟨31804263959195, 7, 0xb24c000f38f755e63acb5⟩ (by decide +kernel),
  checkedHints ⟨31804263989431, 6, 0x21f2797f6b586c00790ecc7bab75⟩ (by decide +kernel),
  checkedHints ⟨31804263989485, 7, 0x20dfe7c1a6000f21dbe7b92e679⟩ (by decide +kernel),
  checkedHints ⟨31804279153565, 8, 0x3639ff4d659ff57ef74bed9264773e8f13b1d91d9003daaf7cff5b1d79d29d⟩ (by decide +kernel),
  checkedHints ⟨31804279154461, 9, 0x2753b5e61ccdb989d8b26003d86bceff5be4a75f7a7bd⟩ (by decide +kernel),
  checkedHints ⟨31804280671772, 9, 0x123fee7d3bf31aab8cdd9e1ec8148b206007c0ae36f961a8baf578fd⟩ (by decide +kernel),
  checkedHints ⟨31804290107867, 7, 0x34261aa8949ac9e007d0b436ba75479⟩ (by decide +kernel),
  checkedHints ⟨31804290108317, 6, 0x114273b29d876476400f6ab8271a9d5⟩ (by decide +kernel),
  checkedHints ⟨31804507343470, 10, 0x984c87b6f4f77d6cd55bed825d817fb71d660db2a58d841353b5d186540d8581b1f13c1da6943003d8504b092eef3c7e8aeb75⟩ (by decide +kernel),
  checkedHints ⟨31804507351142, 11, 0x118321d046375aab6cb0bc7f77db397320521d39f7fb71d6c18c2609e5ed746195036158b1f13c1da6800f614130292eaf58ebbcb7579d⟩ (by decide +kernel),
  checkedHints ⟨31804511303917, 9, 0x4b8d2bdeaef67d8af6a49f7333bd9fbe5efc8fb7db130e787633b5519088d8a48547d1d8420e007b090bc7b9b6a5cc75⟩ (by decide +kernel),
  checkedHints ⟨31804511334637, 9, 0xbb8fcaf7f2dad7f52ce54a8fbeebfaf261cb76c676aa32111b1490a8fa3b0841c00f612178f736d4574b9⟩ (by decide +kernel),
  checkedHints ⟨31804515320503, 8, 0x55d987c9e5f6e75776b63961b2aae8ec873000f21dd5dde5b998b75⟩ (by decide +kernel),
  checkedHints ⟨31804515321501, 8, 0x205e5b98e45748b2f58001fbcb73c3a2badd6f9⟩ (by decide +kernel),
  checkedHints ⟨31804515322375, 10, 0x12bb306ae3b63be1daf5df4e58e1b5887beb0b4eb2d2bb8ebf8a1bf33003f79d5dbeb1d6625cb8eb75⟩ (by decide +kernel),
  checkedHints ⟨31804515323419, 10, 0x23c6451ba6a9fb66fb62a2023fa529899fa8e71791823801e711e7796e5c741ab75⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank102 : List ProvedWord := [
  checkedHints ⟨31804515323541, 10, 0x1184c1afb363be1daf580003ef998f0ec758e5b97deb75⟩ (by decide +kernel),
  checkedHints ⟨31804515451559, 8, 0x3ab9812cebb757967e39dad61b1cc682b90e800f21d8e7576625cb75⟩ (by decide +kernel),
  checkedHints ⟨31804515680910, 8, 0x5026adbb3edbc61863ad03003e05de7b92e78fd15d⟩ (by decide +kernel),
  checkedHints ⟨31804518799923, 11, 0x8c6c63fdcfb20d6a77b3f64bdd4f35b6fb636fab690f60db09185f249a6304b4ec4a3123e0e1418f801ee1e09615fadcee0d6eb1d7f9⟩ (by decide +kernel),
  checkedHints ⟨31804518938683, 9, 0x172e703a56d21ec57b3099a49b28215c2682797b0d1da7613b128c48f8385063e007b878258525dee79ac75⟩ (by decide +kernel),
  checkedHints ⟨31804523184823, 9, 0x401afb353b99d92f6de356d21ec1f13c1d85a4990ce007b0a09f677906bfcb75⟩ (by decide +kernel),
  checkedHints ⟨31804527117239, 11, 0x20e952550d2fdf98e5501ce84077e627dadd6a7dcb50be01be519ff666273b29dc75895f93f311acdf9992b798bb26bfb0d1e47b2d1a19e8561b01c4fb27c8f61418f801ee1f42cc7d921b8d5bae0d⟩ (by decide +kernel),
  checkedHints ⟨31804527379127, 9, 0x32c6bc9cb1ec4cb4686761b0a0c7c00f70f98bb521dde79ab75⟩ (by decide +kernel),
  checkedHints ⟨31804530658918, 10, 0x410eb0ec8ebecd4ec97b1ec90eb4ed86c0a1d55b64323801f02b0dbeb1d5bacc4b971d⟩ (by decide +kernel),
  checkedHints ⟨31804531052055, 10, 0xf5197d369db0d8001ec36396e63acc79ab8eb75⟩ (by decide +kernel),
  checkedHints ⟨31804531052167, 10, 0x1999871fb363be1daf5966ab6ce58e9d6d38e99df747ecff80007ef33176b1d7f9e6adcb75⟩ (by decide +kernel),
  checkedHints ⟨31804531573430, 9, 0x5327bbeaaba3b6ebbc98e264c6323801f02cc5da90eef3c7eb75⟩ (by decide +kernel),
  checkedHints ⟨31804547425052, 8, 0x24d559dfbd763b2f3dee513fea377feae62aa8647003e05be5e775763945d⟩ (by decide +kernel),
  checkedHints ⟨31909956727149, 9, 0x1d3f990e6793886c935890e9ef5f9d9fb2ebf9cc50d63f3d5868ffc59f9dfa8db2bf67c980ef0fb51ddb6c669fdf7c98223f470a0c7c00f70f588aefcec8a7bd9ed⟩ (by decide +kernel),
  checkedHints ⟨31911834553453, 8, 0x828d39d22e44df3d41f6bae67c075476083801ec3f3b229ceac705⟩ (by decide +kernel),
  checkedHints ⟨31914409855450, 8, 0x13e8efab2fefe7b1a4e5b49f40dc8f23810c131f13fc3d87aadf501a87d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank103 : List ProvedWord := [
  checkedHints ⟨31915466955203, 8, 0x118cc629a922f37158de9c463e8f11d865b49f40dc8f23810c131f13fc3d8487aadf539d⟩ (by decide +kernel),
  checkedHints ⟨31915483740523, 9, 0x892989714ff16916392e00af14696342bee5d63a36c53111d848b96d27d03723c8e04304c7c4ff0f6158ff6f55bea7bd⟩ (by decide +kernel),
  checkedHints ⟨31933460454629, 7, 0x16c4d5bd1399ab89167ce46c65cbf8576121041c00f61214e57abd5⟩ (by decide +kernel),
  checkedHints ⟨31946662151911, 10, 0x12cabb77ebdd36b683ec1ac3fac2ef9cdeeaff0d8c618f5a1a0db49d8307a3f42c9fadb003c7ad0d0da5d61aa3705⟩ (by decide +kernel),
  checkedHints ⟨31949474904427, 11, 0xb6e7cfb58c42b96acf6cc6effe6d0c2121584f90e7676dbdb7b9f1691609337b9b47a2d06670490ab1d9fbd1b023524047c6304b0f0fb22c43565f04b080e9aca8a6c242b98f18d848501d3ed032d9660f4e68e0961c867c4f0761083801ec209215675627cf0d79d⟩ (by decide +kernel),
  checkedHints ⟨31965592420718, 7, 0x107d7d9d1b3eb3a3258da7aa3d3edcd66323ecd039003f66c0baba8d4b9⟩ (by decide +kernel),
  checkedHints ⟨31981779979719, 6, 0x262e4affef4a771bd8f76655d3f6930ea3f0e148c72fe27993f57639⟩ (by decide +kernel),
  checkedHints ⟨31982620183965, 8, 0xa898966a279da65706cea3389b0a8d820e007b09080ac35876b9⟩ (by decide +kernel),
  checkedHints ⟨31982896230766, 9, 0x48ee7434d746cfac90c3471b4e42d09758560219da3d090d8c1c1585063e007b87d0a752eab19ed⟩ (by decide +kernel),
  checkedHints ⟨31984186440043, 9, 0x1004976519b2fb97a6dd1bf1d8c535245e6e2b1bd388c7d1e23b0cb693e81b91e470218263e27f87b090f55fedbea7bd⟩ (by decide +kernel),
  checkedHints ⟨31989158728372, 8, 0x9879d95aebbe52bf08e11dcf6853b62518c1d86e7a81800fb9ec0b437cab529d⟩ (by decide +kernel),
  checkedHints ⟨31989681888156, 7, 0x10ecb55ead9f3d09f66499f68352f3ed15e85063e007b87a8d43ebf5⟩ (by decide +kernel),
  checkedHints ⟨31997748641941, 8, 0x1677d37cfa3feed0f737efa76ac60cfa3078aa32ced9003e2ad0df343b5cc0d⟩ (by decide +kernel),
  checkedHints ⟨31998135780922, 8, 0x81c4f5a83ec27dd0f267f28cd2411c2831f003dc3ce307d43ed0d29d⟩ (by decide +kernel),
  checkedHints ⟨32006558092743, 8, 0x3793619b24d62606b758bb3ed6088fd1c2831f003dc3d62c3526cb5⟩ (by decide +kernel),
  checkedHints ⟨32007918775581, 9, 0x21953de79dbebdc4fbc3f61f46fcb94edc76caba7ed261d47e1c2918e5fc4f3278f6d8ec8a7bd29d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank104 : List ProvedWord := [
  checkedHints ⟨32008419282381, 6, 0x28d36c4daab0ef03183801f437ca3555d⟩ (by decide +kernel),
  checkedHints ⟨32034508512493, 9, 0x10f2678eaefb0447e8f428c670b27f8eaefb0a0c7c00f70fa15632281f705⟩ (by decide +kernel),
  checkedHints ⟨32058380457639, 7, 0x9e4fe26164f09ec0093ec9fad75b4f26307a3f400784ed0c0df5d⟩ (by decide +kernel),
  checkedHints ⟨32059537635691, 12, 0x1c7fe652e95ffb4ef6b3eda666632927bbf6853e485a5d85d6def876b8e33e7c95ffb4ef6b3ed67b64984282395ef2e836c57b699884c4fefd2b3e3d413ebf7cbd8f4c963048f5a15a76e91ebe7c4f078bfd8012781e0078f504d0a429f34bb0ba955b9⟩ (by decide +kernel),
  checkedHints ⟨32066464913127, 7, 0x41f90e7276f5b0862f6eb6c0ecd260ed7eb0218263e27f8780d91a35705⟩ (by decide +kernel),
  checkedHints ⟨32067195770599, 9, 0x21d461a38f50b27eb6c00f1eb31c9d7ea35705⟩ (by decide +kernel),
  checkedHints ⟨32068123375979, 12, 0x47c742e6f6dd647ec9bb3379caf486fbdd2f60db15ec3ccdc7d69d82c6a49ac584f9a148585d6def8761098215620985da1746f97b7319f6842e554ef7c3ed67bf89811a9261a148b74947c924bc9b4704b4ef219f13c1d8420e007b082485a15630ba7ca5531d79d⟩ (by decide +kernel),
  checkedHints ⟨32068127560551, 12, 0x21b13d5d59d46a7ce6f64ddd0ec0857ea7cfefbaeef57b059d529967657a7cdf7b06d8b2957e17746ea768c99f6acfb0566e3e8cadc8585d6decfbc67ecb307a7347049f13c1c00f0490b0ba954f9a5df67275b9⟩ (by decide +kernel),
  checkedHints ⟨32068127568235, 11, 0x2b3cc12cf7c8c99f69f29ded67dc8e7e50c15f6fcf872d0fdc7d0656f429f242c2eb6f78c253ec127759eb38e5727d7f1635a3b2cc1e9cd1c123beba5f2f9f13c1c00f04d0a429f30ba956975b9⟩ (by decide +kernel),
  checkedHints ⟨32072417294699, 12, 0x5939a55cdedbac8fd9377938cdf1a933e6177274676dbdf0ecfeed91b4f447dd2fdfefb010ab104c2ee8df2f7f99b14f2af0fbb6dacf6529a9279ded186c783b4d18b1219f0447e8e42824924bc9b4704b4ec4a3123e0e1418f801ee1e09215630ba7ce4ea5531d79d⟩ (by decide +kernel),
  checkedHints ⟨32094573277550, 9, 0x4fefb97c0ff598cc93849753eac3a5d7cbd88db2bf6ebd8ba7fdd3ed86d3975856314c531f13ec9f4db0a0c7c00f70f2eab1d5d61d9ed⟩ (by decide +kernel),
  checkedHints ⟨32103021097252, 11, 0x21fdd06da1e9f6f57baa989d304d35d1be5ec90c3471b4e42d0d358560433b47a131f6436183d35056064fdad85063e007b87d35a14eab13e5b9c9d⟩ (by decide +kernel),
  checkedHints ⟨32103025299822, 10, 0x9d26093edeaf613a9af60dd80ccf02a75a1d1b2d1d090d8c1c158c8e007c0b429d4f96e7d9c9d⟩ (by decide +kernel),
  checkedHints ⟨32103159497582, 9, 0x2373a367d650f351ead7babd8b4742436307056323801f02d0a759e4fad0d9ed⟩ (by decide +kernel),
  checkedHints ⟨32126415736044, 8, 0xaca6e5a13cbb690873c3b2cabb763556ac777dd9195420f8bd001f8bd6158cf35cbd5⟩ (by decide +kernel),
  checkedHints ⟨32126417568998, 9, 0x219576ef9b6355c3fb1aabb29bfb06470838f50024f03c00f1eac2b1a1d9e6b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank105 : List ProvedWord := [
  checkedHints ⟨32126468884267, 7, 0x21754cad950b95d19ca9736c8f2304719d001e33a712e6eaf35⟩ (by decide +kernel),
  checkedHints ⟨32126530557095, 8, 0x8fd75a7654f9318b3c1c60fad40593da9e007eb5a1e9afd6b9⟩ (by decide +kernel),
  checkedHints ⟨32126549691493, 8, 0x9e266aa1469326c2d5485d921e6c59841dc7d903b746007caf76151ab19e6b9⟩ (by decide +kernel),
  checkedHints ⟨32128801395054, 9, 0x251e7646cc6893d9a3d6874faf66725a53f3598c8fb347a81cd5ff60049e07801e3d766c0baba5cd75⟩ (by decide +kernel),
  checkedHints ⟨32135007571399, 6, 0x4ea331a459a4c20e007b098d58cb5⟩ (by decide +kernel),
  checkedHints ⟨32135041011259, 8, 0x868d39346df9ea0fb398c39e1d8c345841c00f613888edd539d29d⟩ (by decide +kernel),
  checkedHints ⟨32135057835835, 7, 0x1061a2c107003d8484e3756b9⟩ (by decide +kernel),
  checkedHints ⟨32135057839675, 9, 0x11eaa8d80d88d8710b7dcad0ed71372d07223d8c345820e007b0909c5eadd5ae539⟩ (by decide +kernel),
  checkedHints ⟨32135137265383, 9, 0xb57a6f8cabb775d6234e87ad3dbdfeebbba1ef6261863071ea164fd6d801e3d68686cf3d3705⟩ (by decide +kernel),
  checkedHints ⟨32135137265518, 9, 0x91b663b4b18c372b6ce9ff715b2c9868e05a2c0f58143b5fac946307611ea3d62dfbccc00f1eb02d080d51b43679⟩ (by decide +kernel),
  checkedHints ⟨32135185527477, 8, 0x73b31a30a3358e49174686712bb47be404304c7c4ff0fbe55a8d529d⟩ (by decide +kernel),
  checkedHints ⟨32135186560813, 6, 0x2060e007d0df2a3705⟩ (by decide +kernel),
  checkedHints ⟨32135187538981, 8, 0x39d9db28df32a2d98adb91e06307003e86f9e9af3aa3705⟩ (by decide +kernel),
  checkedHints ⟨32135187624501, 6, 0x15758307003e86f9fed29d⟩ (by decide +kernel),
  checkedHints ⟨32135193843381, 6, 0x5359b98ef9996003ef956af5705⟩ (by decide +kernel),
  checkedHints ⟨32135243845998, 7, 0x947cd6f902e4ee8d9f5838e0798a9341d29c1a3656e007873c0baba5cd75⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank106 : List ProvedWord := [
  checkedHints ⟨32135501532727, 11, 0x4d1382f49f6aa4db5bdd76c72b9bd937743b177fb6ffd8bfd9e0fc6d08f571dff6c199edffba3753b6431a3c1e2ff60231893c0f0a0c7c00f70f1eb43e371ab733cf35⟩ (by decide +kernel),
  checkedHints ⟨32135502825191, 11, 0xc2e642e607fbfddaeec0d66d57e7e8c12df9e49b6876b9d1ba9d862f5aabd0d78bd63143ce521377f9b9b55766b7b423654d62d3daeec8a3083801ec3430bab1a1d6e679ae4f9⟩ (by decide +kernel),
  checkedHints ⟨32135510771515, 9, 0x1d2babe13cc6467adf9ea0fb09f61847ad16323841c7a8012781e0078f56138a1f68698d⟩ (by decide +kernel),
  checkedHints ⟨32135510773307, 8, 0x8ea767c61a2c20e007b09c6ba9ced0d29d⟩ (by decide +kernel),
  checkedHints ⟨32135569493563, 10, 0x10aab9bd93760cceabee8dd4ec3238d1b0876a8f790c60ec2107003d8687e77c6d0d39d29d⟩ (by decide +kernel),
  checkedHints ⟨32442514742509, 8, 0x4318d8606fcea0d797059fce6041c00f6121f9d5eb03539⟩ (by decide +kernel),
  checkedHints ⟨32447647915403, 10, 0x1110ce2a5abdcc7e5fcb4c931f972adce30959d59fb3ef7bd67a3616684c8a4d4e26db41dda4c7d1849f234d7dfaee46c3b6149011c62e519a4823c242a5c1467a71727d1e2385063e007b87c24e3235677851ed⟩ (by decide +kernel),
  checkedHints ⟨32450416221421, 12, 0x3dc656d1c5807ac8aeda7eedb93b4ad8cefbac0633991c6f562bdba3d976c111fa3f0fb00c5bc49f6db0a0c7c00f70f85d58c8d76da6d7aafbd⟩ (by decide +kernel),
  checkedHints ⟨32450869796077, 9, 0x4d89b18d87e7506c8d5aede5908f98eb7a6db8ee663f5fac107003d8487e7506c8b23539⟩ (by decide +kernel),
  checkedHints ⟨32451004013805, 9, 0x2073b3b19de4ed83ccc63615ebbbd79656f4db618fd83f777d820e007b090fceaf54e606bd5⟩ (by decide +kernel),
  checkedHints ⟨32451071122669, 10, 0x15e9ae26bd4bb616378bb2cbfbb5efdac8dec5be42f136da0ec87f31b1e25856549cd25e4ea3b090eef54c2cfc1fafd6083801ec243bbd78c8d5ebc3afbd⟩ (by decide +kernel),
  checkedHints ⟨32452954687685, 8, 0x289e9be69be7c98c02c9ed4f003f5adf3d351a9d5⟩ (by decide +kernel),
  checkedHints ⟨32455284231397, 8, 0x11b4ddb767ee67605ea03a1db041c00f615eb22ac5574b9⟩ (by decide +kernel),
  checkedHints ⟨32459712496533, 8, 0x4f2d9df0ddc1da8ed6261326127ab6b8fb0a0c7c00f70fd9deab22c35⟩ (by decide +kernel),
  checkedHints ⟨32460478385782, 8, 0x411823b641bb35ee2b68ee71bd81b69671bd8edd1ec307d3f44a3123e0e3d42c7a7e8c8e3d558c2c9fa7e801e3d6050482edf5⟩ (by decide +kernel),
  checkedHints ⟨32460532493774, 8, 0x417b9bf2ebbde16e7653b5966e5eaefb655d3f6930ea3f0e148c72fe27993e7af0a3dafbd⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank107 : List ProvedWord := [
  checkedHints ⟨32461842094317, 9, 0x220cf1b7d9d1b99d975af4d37bc6ec631b0a0d796041c00f61215ea9cf55b9d9ed⟩ (by decide +kernel),
  checkedHints ⟨32461857819757, 8, 0x83a3aefb1b4f42c2b18ce164ff1d5df61418f801ee1f42ac4e7705⟩ (by decide +kernel),
  checkedHints ⟨32464828389613, 8, 0x94da32b13ed57b00a6c4b13b391b1972fe15d848506c64c74789d841c00f612141a9cf55b9d⟩ (by decide +kernel),
  checkedHints ⟨32466974969287, 7, 0x21f27d93fcbcf58deca77659b97abbed9574fda4c3a8fc385231cbf89e64f9ea3dafbd⟩ (by decide +kernel),
  checkedHints ⟨32470194984165, 7, 0x23a335f53bdfd77236c0e7a916731a47e6367e8577d8c1c00fa19eb7ca8d⟩ (by decide +kernel),
  checkedHints ⟨32470729758310, 8, 0x13d6d2b61867dbf5dc2f62e8da97c0aa3dbf58086098f89fe1ec2035468d5⟩ (by decide +kernel),
  checkedHints ⟨32471862753643, 10, 0x1a137ff7cf8d1470be6f7e84d5b4e27cf722bda84fb7ce7adbdf0ed2b6198c1273d85df5fb2eb2b19f6a77b59ecfde82ba13001f42fef4e30ba7cf734ba87d⟩ (by decide +kernel),
  checkedHints ⟨32474458561709, 7, 0x1d89b18d87e756bb7961f6db6d4760860fd7eb041c00f6121f9d91539⟩ (by decide +kernel),
  checkedHints ⟨32479521416503, 9, 0x456b9bdc56c9bb298c529ad3b47e9a33eefbd90d80218263e27f87cf5a5d83eab579d⟩ (by decide +kernel),
  checkedHints ⟨32479537796839, 6, 0x1298e1746aa6fda4ef89eaff15eaf9f6c2f7359810c131f13fc3c6aa8da5d⟩ (by decide +kernel),
  checkedHints ⟨32480247957307, 8, 0x22274e58b2713a0b27c4ec9faa3d800b7af6e8f61418f801ee1f13bf3b4287d⟩ (by decide +kernel),
  checkedHints ⟨32480247959099, 9, 0x83477e768bd2cc2c9fa3b83da8f61863a70024f03d7b42831f003dc3f477e74e287d29d⟩ (by decide +kernel),
  checkedHints ⟨32483048790199, 7, 0x4846c2fc80dbcb131e5f7e586d830d4bcbbb083801ec2fc90cc539⟩ (by decide +kernel),
  checkedHints ⟨32483283377389, 7, 0x20d8f12c2b2a4e692f2751d8484107003d8485e3c3afbd⟩ (by decide +kernel),
  checkedHints ⟨32483702217965, 11, 0x1f6feef9c4c3b35bddaf7ed7d00b7d1bd2ed8223f4791bc3ec3e4f19d7b44c98fb75ed8de976c3edb6d85063e007b87c2ec8d58bf576d7aafbd⟩ (by decide +kernel),
  checkedHints ⟨32483811858151, 9, 0xa4cd37ff37c58c1464942a3647c4b348a5388f0ad659bd2821aa423e0cf51c8584223b0c2b96d27d03723c8e04304c7c4ff0f612178d2ea55d5d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank108 : List ProvedWord := [
  checkedHints ⟨32484122466487, 9, 0x73263a4c19ec8d9f217e467dbafb2f2759322e92f90b0cc5f9cea036131e5f217e467db0da9264477e5d7df2fb0a48547d1d85f9cea1f2764f7c9e752eef07b083bafb0024f03c00fceac2fc90cc539⟩ (by decide +kernel),
  checkedHints ⟨32484742405357, 13, 0x2d3edaf8596658f730ba5bfbd1b3eb94975f2b2654e3a34478dee8f6088fd1cbaf0fb0c675ed589c2ebc1af6c6f747b0fb6db61418f801ee1f0ba5d563dc97382fb2fbd⟩ (by decide +kernel),
  checkedHints ⟨32487192791366, 8, 0x1010e0f4b9b9eacec06c10dcf7facbac1eb51b6e7d820ee7f728d35400f73fac2cbd58ff6cb5⟩ (by decide +kernel),
  checkedHints ⟨32487381143701, 8, 0x4be3731df33d46a9d5996318ef90e46b73d3002df9db003e7adf2f54eaab5⟩ (by decide +kernel),
  checkedHints ⟨32488302347191, 6, 0x2020e007b0f0b22dd5⟩ (by decide +kernel),
  checkedHints ⟨32488355637427, 8, 0xef4f78c7e67e4655b9c4fbd8ea3713f5b40079c41777949a3cdf5⟩ (by decide +kernel),
  checkedHints ⟨32488501838775, 9, 0x140e6098f2fd0bdcdd5deabd586cadd0be1cd4fdb6f763b643aaa555b664ffb207517d95b487b3e8f2fec8f6107003d86855ebbd6eaf7331⟩ (by decide +kernel),
  checkedHints ⟨32491523015335, 8, 0x4ade62b7b228b1ef6cd5163003a7da107003d864558f0b754b9⟩ (by decide +kernel),
  checkedHints ⟨32491722146743, 9, 0x8fa3babb5b1cb0d90dab1856cfb9de6aadb3a3b21cc7130e6c7633b4afc9f3f33256e0d5d91b1ab6836c2831f003dc3c877d9ee779bab31⟩ (by decide +kernel),
  checkedHints ⟨32492596265911, 7, 0x86aa5bdd37647733ed59ec2831f003dc3e45e17aadd5⟩ (by decide +kernel),
  checkedHints ⟨32496176995747, 8, 0x1314c32c51a98c529ad3b4758b08cfb21bac9b14c44761a148b0486c57c8e164f6191ee5b49f40dc8f23810c131f13fc3d868558ab5⟩ (by decide +kernel),
  checkedHints ⟨32497275536279, 11, 0x4c681e46461baa36af9dbfc6d59d6def27763b337cdcac9ff775ba1d88f304c797c873ab0da92f97c4397f647b1490a8fa3b0841c00f6121ceb31e9b87d8ab228d5⟩ (by decide +kernel),
  checkedHints ⟨32497275538291, 10, 0x105c9a58d848586cc535245e6e2b1bd388c7d1e23b0843791823b0841c00f613890cc7a6e1f64595d⟩ (by decide +kernel),
  checkedHints ⟨32507911675275, 7, 0x14868c6893849c4295c295e13e46849c4db4db62920238c5ca334904784854b828cf4e2e4fa3c470a0c7c00f70f849c785⟩ (by decide +kernel),
  checkedHints ⟨32508012338571, 7, 0x11e8cdb4db683b149011c62e519a4823c242a5c1467a71727d1e2385063e007b87c24e3c2ef5⟩ (by decide +kernel),
  checkedHints ⟨32521667742917, 9, 0x10cadf4c18b3c1c60fad40593da9e007eb5a1be6faf0e9d5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank109 : List ProvedWord := [
  checkedHints ⟨32523786063261, 7, 0xe2fc377d8b9d90f2cba5f9587f0f7e656cb84f9b1820e007b090bc7876b9⟩ (by decide +kernel),
  checkedHints ⟨32523821649358, 7, 0x4103003e0541a7d77955d⟩ (by decide +kernel),
  checkedHints ⟨32523862903351, 8, 0x208535dd9fbfaefeb7236613a498f89e0e3d40078f50490bfc9aea8d⟩ (by decide +kernel),
  checkedHints ⟨32523888385205, 5, 0x5cc77cf2fdccb711be4f7b400f36b7cab5⟩ (by decide +kernel),
  checkedHints ⟨32524957003214, 7, 0x217b9bf2ffbde16e7653bfdf797ccaba7ed261d47e1c2918e5fc4f327fef7851ed⟩ (by decide +kernel),
  checkedHints ⟨32538820106421, 6, 0x15d1ff743cf7fbad3dabff6ba3217eb068e42cda0d4bc00f7e6f998f4d⟩ (by decide +kernel),
  checkedHints ⟨32538847612163, 8, 0x219589fb1f460d1e0e91cea3713e8460e007d080d86a3c9d5⟩ (by decide +kernel),
  checkedHints ⟨32538887197861, 6, 0xa9277ce2fb91bbe33ca59f98df21c834721001f7ccc46aa8d⟩ (by decide +kernel),
  checkedHints ⟨32539894134967, 5, 0x1daccf93cbecdac36f93003df998a4d⟩ (by decide +kernel),
  checkedHints ⟨32555908730055, 7, 0x4555b65bbdc36fe7cc4b37230d26093127eb68c1c00fa191ac34eadf5⟩ (by decide +kernel),
  checkedHints ⟨32555948082103, 5, 0x8107003d8785a9d⟩ (by decide +kernel),
  checkedHints ⟨32555998285255, 7, 0x5d3e62a390a8dacec3a3a924c60b2711fa3b0a5315fd498c8e839c4c007d95d84840521d⟩ (by decide +kernel),
  checkedHints ⟨32555998317981, 9, 0x5037310f7de2d578fe76f9518378e76809b54f3b7ca9951aaadbeecf0f60d7a4256d71f6083801ec2420d586bc6b9⟩ (by decide +kernel),
  checkedHints ⟨32556001372343, 5, 0x47e67e4655b801fbca4d79d⟩ (by decide +kernel),
  checkedHints ⟨32556010569895, 8, 0x315309361b407767ef17d80d66773ddc5499f0974f9af41b6f59860e007d0b0ec3549bfca8d⟩ (by decide +kernel),
  checkedHints ⟨32556012965319, 7, 0xb14f6b3751841c00f6158cc526cb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank110 : List ProvedWord := [
  checkedHints ⟨32556014800327, 8, 0x118c7f11bfdfa8e421bf7abb59da8d94664f90b8fb06d90f616351a459d18e8cfb407717d9f134a7083c7687082c6c4e1a4c12624f03d8546ac526cb5⟩ (by decide +kernel),
  checkedHints ⟨32556016897735, 7, 0x273ff3dad3aac36436a3c67c6bd06d90f63a3f2a1f680ee2fb07082c6c4e1a4c12624f03ceaa8d49b31⟩ (by decide +kernel),
  checkedHints ⟨32556027612622, 7, 0x9c195b8afb4f528c60ec281801f02d0e1fa7554fd⟩ (by decide +kernel),
  checkedHints ⟨32556033904075, 5, 0x8f23047003ce275479⟩ (by decide +kernel),
  checkedHints ⟨32556033904078, 6, 0x2204da7a81801f02e1fa7554fd⟩ (by decide +kernel),
  checkedHints ⟨32556044126593, 8, 0x218762aacec7ae0ba22b0dd8824861ed9ab7f723be30c1c00fa1be7875876facb5⟩ (by decide +kernel),
  checkedHints ⟨32556045471175, 7, 0x1e63324d62606b758bb2d54111fa385063e007b87ac586cb5⟩ (by decide +kernel),
  checkedHints ⟨32556081778119, 5, 0xba8c20e007b0ac645⟩ (by decide +kernel),
  checkedHints ⟨32556146656183, 8, 0x7b8c772e566272398db375b7d1c72c36437959c71fb2298d6fbb31db17fd90e6c777934afc9f7e664addd90a0c7c00f70ff671af7331a9d⟩ (by decide +kernel),
  checkedHints ⟨32556180210589, 7, 0x2ac6b13b66eb68e3f656760377934afc9f7e664addd90a0c7c00f70ff671acb5a9d⟩ (by decide +kernel),
  checkedHints ⟨32556313775559, 7, 0x3793649ac4c0d6eb1767dac111fa385063e007b87ac586cb5⟩ (by decide +kernel),
  checkedHints ⟨32556313906567, 10, 0x93938e5676a36036472c3643732cc9358981add62ecfb58223f470a0c7c00f70f58b0d8e55acb5a9d⟩ (by decide +kernel),
  checkedHints ⟨32556939798711, 7, 0x238a097df2797e47b8bbbd6eab0d8449e51ef6800f9abef5e1af3b31⟩ (by decide +kernel),
  checkedHints ⟨32557005046711, 8, 0x737f85f37b667da2fb49ee17cc5242a3e8ec2fdec20e23ec52679e801f9beb090e1f785a9d⟩ (by decide +kernel),
  checkedHints ⟨32557071960499, 9, 0x144f32187be3a338acec06c61a2c107003d8484e2f1ae77add5⟩ (by decide +kernel),
  checkedHints ⟨32557074875845, 8, 0x9259a8de9b4dd96f6c3b2ce6534a531b1afbe5194fa67f56d06d8e86a5a3a394d363003dc6df3d356777aa35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank111 : List ProvedWord := [
  checkedHints ⟨32557074886094, 8, 0xa8d86f9c6638d79eace8719bcf586a8d69e88fb6199f33191c00f815c6a3559dfdeef5⟩ (by decide +kernel),
  checkedHints ⟨32557075205515, 6, 0x4693000f38a4dde479⟩ (by decide +kernel),
  checkedHints ⟨32573811136231, 9, 0x141cd07316d31fbfccdc899f81bc2a8f6fd64f5a2c4f591a2da63f7c367e72cfcf5a3f40127eb59eb4303b2633c98c1e8fd001e13b433d646cce80d⟩ (by decide +kernel),
  checkedHints ⟨32574029174503, 9, 0x49ffcd42a8f7bbedfaca168b0049f2368516d31fb99ed2c7259e518f5a12ed860f47e8593f5b60078f5a191b3d57a80d⟩ (by decide +kernel),
  checkedHints ⟨32575677537517, 8, 0xd318ea3a15069163c7577d841c00f61a1506ac64576d⟩ (by decide +kernel),
  checkedHints ⟨32579059714243, 9, 0x65b35be4d98e79936a758f583e2783801e09fdee8deab2d4eaa55⟩ (by decide +kernel),
  checkedHints ⟨32579825044381, 6, 0x103a3f2f4007e75be63a90d⟩ (by decide +kernel),
  checkedHints ⟨32579837627293, 7, 0x14899d90defdac525d9570761418f801ee1f22f5515d⟩ (by decide +kernel),
  checkedHints ⟨32581972263478, 8, 0x2c1c33e5af737ee7268153bdacfb1c1e47191f3a800fceb02e0dd5d98d0d⟩ (by decide +kernel),
  checkedHints ⟨32582011329955, 9, 0x2ca3589239c8ae29d55b6562e561b614624742f0fb22c6162cc2c9ec39553bdfd76323984647fa361a191ef218c1d8420e007b0d0d0b22ac5b9⟩ (by decide +kernel),
  checkedHints ⟨32582502056235, 7, 0x10d2722a55d1b3c4e8447b0b27fd76b3ec60e007d0c8a957f9⟩ (by decide +kernel),
  checkedHints ⟨32582514641195, 10, 0x2564a9fcabc3efebb91b3c9861a066e5e8562956e7dd1b294c7138ad789b0d090a56c48c6162cc2c9ec3957ebbc8630761083801ec34322ac4477f939d⟩ (by decide +kernel),
  checkedHints ⟨32582591846119, 9, 0x47a676fd98dafef27695b3a8c3471eafc8efa63edc1bc7507b5df60593c3d57b42c9fadb003c7a9757e685988d5⟩ (by decide +kernel),
  checkedHints ⟨32582591973175, 7, 0x2a1c1bed8be6fe0d1aa436a1f27c007d0a35546cc5b9⟩ (by decide +kernel),
  checkedHints ⟨32584133254381, 9, 0x22ab36e4ccceb1a143ae8d8e4dd4742917f1e67c647fa361f1d083801ec342ac6452e705⟩ (by decide +kernel),
  checkedHints ⟨32584248663277, 9, 0x13698d59af581a236f2c21dadd36cbb78598c30ad03083aef4a8de3a007aef584857ac0d4e705⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank112 : List ProvedWord := [
  checkedHints ⟨32584265374951, 8, 0x4431868eb1a15a76ea3a148b3c7577d841c00f61a15633191705⟩ (by decide +kernel),
  checkedHints ⟨32584388073011, 9, 0x13d26a63ceb4d43a88d8f580d4f0b27d3541ed926007d35cea710ea9cdd5⟩ (by decide +kernel),
  checkedHints ⟨32584388200247, 8, 0x9073227b0b27a0f6007e7581b22c1f5b9⟩ (by decide +kernel),
  checkedHints ⟨32584388203367, 8, 0x22177aae8d97582f6d36e27b154b3fe0ce9c0593da9e007e6f781b0bbd57f9⟩ (by decide +kernel),
  checkedHints ⟨32584396456497, 8, 0x99d6949e6f757de76d59ca7db2a8a6123e0fa2833385fe8007af6fa2d0d0b22c35⟩ (by decide +kernel),
  checkedHints ⟨32584396587815, 9, 0x84b50bf22c0dd1b284e857b627b0c1f57d99bd003e85a191606ff3d55b9⟩ (by decide +kernel),
  checkedHints ⟨32584400786279, 10, 0xd0cafbe5a4d97a6ab229735bd98ec08b32c68565e85fedcfba37fd625261167d1e8581acbd35f6277cc613cf2aa77b85ef3ad2c6bdb4db89ec1326b27e6f42831f003dc3e8565ec0d915625cf55⟩ (by decide +kernel),
  checkedHints ⟨32584402747953, 8, 0x43a8e490d1ce23bec8b754c7d8d8d659e0611f57dea5f2f8007af6f429c645a1b31⟩ (by decide +kernel),
  checkedHints ⟨32584402883431, 8, 0x116972fa3585d31f64362177aae8d9758337a007d0b036177aaff331⟩ (by decide +kernel),
  checkedHints ⟨32584656492263, 5, 0x5293ba378e801e83b034b9⟩ (by decide +kernel),
  checkedHints ⟨32584656618298, 8, 0xe74f3a6a3dcdfb83f6c199c497ef67623da7268153bdacfb0c8e007c0b9d7069c52a9f5⟩ (by decide +kernel),
  checkedHints ⟨32584656622635, 9, 0x109543ae8d97598bfab89c23fcd83a7e3c92fdecec47b2b733e1d7cffb11b4eb1746f1d003d074e2bd43a8f2957f9⟩ (by decide +kernel),
  checkedHints ⟨32584656623398, 8, 0x2074c06191e474007c8ec0a1d6625cc35⟩ (by decide +kernel),
  checkedHints ⟨32584656623405, 6, 0x141cc1d1e474007c8edf21d4b9⟩ (by decide +kernel),
  checkedHints ⟨32584656635694, 7, 0x20fa875d1bfeb41cc191e474007c8ec0a1d7574b9⟩ (by decide +kernel),
  checkedHints ⟨32584656638766, 8, 0x9ece8dff58015c352f8153bdacfb0c8f23a746cde801f23b02e728d4b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank113 : List ProvedWord := [
  checkedHints ⟨32584656639534, 6, 0x121294fc64c58d07191d076e8de3a007a0ec0a1d4b9⟩ (by decide +kernel),
  checkedHints ⟨32584656639546, 7, 0x47399f0ea2363d60b18c8f9d4007e75814e21d539⟩ (by decide +kernel),
  checkedHints ⟨32584669074661, 10, 0x4dee63727d1f8b5b93333ac6850ea5bfbd1b2918b15eda6d976c3a3f8ea0f6088fd1e857498593fc7507b0a0c7c00f70fa1563036452e705⟩ (by decide +kernel),
  checkedHints ⟨32584669201335, 8, 0x291314976554ef783bd4947c2831f003dc3e85917aadd5⟩ (by decide +kernel),
  checkedHints ⟨32584669221678, 10, 0x4116658b2f6e7df6746ffac2475639c6ecfb598ec98c22cfa3c8ef0fb89d8893e672326024fd4bf2aa77b1033a7002df9bd0a0c7c00f70f91dce563d55d74b9⟩ (by decide +kernel),
  checkedHints ⟨32584669221686, 10, 0x17b1867565efb383486d3b7ec63b21bdfb598ec024fcaa9def3ad28df33cdec8f61418f801ee1f9d706f5575d98c35⟩ (by decide +kernel),
  checkedHints ⟨32584669221690, 9, 0x160cd2f8049f9553bdfd779d64a37ccf37b23d85063e007b87e7538e0deaa87d⟩ (by decide +kernel),
  checkedHints ⟨32585398499691, 11, 0x82b217c08585d3e5849b5b7bd9da56c109c2e936d0ba37cbdff584966429afb0dad3308535f72aa77b59ec32acbe3be81faebec08d4930d0a45866f477d03f5d7d924979368e0969de433e2783b0841c00f610490b42ac6175b93e7b9⟩ (by decide +kernel),
  checkedHints ⟨32586208510503, 7, 0xe918ac63dd3b3fca36c6938e746ca1c6d8c1c00fa18e7f9f65b9⟩ (by decide +kernel),
  checkedHints ⟨32586293412583, 8, 0x1436ce1b0713c3b777d8c1c00fa101abd606d0d⟩ (by decide +kernel),
  checkedHints ⟨32586295483629, 9, 0x447f987233bc9db0798a1b3ebd777b03446de5810935ddf6f89c1f9ae4d84849ad6f483f777d820e007b090fceaf581a9cbd5⟩ (by decide +kernel),
  checkedHints ⟨32586297544935, 10, 0x4c18a63216101b23707ab5d88d80cd48d83215ed2edc8ec65980f4b7eb7b22df76bdbdde54f80f0b7f2af0fbb6d8e8d11c389e425ddeefb1490a8fa3b0841c00f612101b22f0b03539⟩ (by decide +kernel),
  checkedHints ⟨32586297610477, 9, 0x1389908f77b03446de5821ddf7cc65c9b090d6f6fbb020e007b090fceaf581a9cf55⟩ (by decide +kernel),
  checkedHints ⟨32586300883373, 7, 0x43e76f959fb1eec5c9d6f6f9beec003fe76f95eb1ca35⟩ (by decide +kernel),
  checkedHints ⟨32586540128823, 11, 0x3f4a5b2fcf4efaa83c27a2f0dfeb6bd6ffc061a066e5e87aac35b6aedba360ec806b7915d96ab5bd9957ebbb6db218d1e0e1418f801ee1f4322f556e5db7f939d⟩ (by decide +kernel),
  checkedHints ⟨32586540145211, 10, 0x2a3f9f061a066e5e87aadb5d1b1d900d6f22bb2d56b7b32afd776dbceb6431a3c1c2831f003dc3e8645eabfcf3545d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank114 : List ProvedWord := [
  checkedHints ⟨32586541177403, 8, 0x22a30c340cdcbd0a5591746eda695b643183b0841c00f61a1914477f939d⟩ (by decide +kernel),
  checkedHints ⟨32586808316722, 11, 0xa7663b1b43186819b97a14ebecc35b6a8bba3741928c275c1aec98efdac6554ebf5ddb6f077818219da3d090db218d1e0e1418f801ee1f429d739eab0d5177f9⟩ (by decide +kernel),
  checkedHints ⟨32586808318514, 11, 0xd0cc231ff23ddb6da14c307faecc1b429d7f9767ab619553aff3f5ddb6f076d0c61a066e5e853ae8d990c68f070a0c7c00f70fa14ebfce73ecc3539d⟩ (by decide +kernel),
  checkedHints ⟨32586808560443, 10, 0x10239bb322d6f7d5b31db9315f0c340cdcbd0a55c1ba3624fd3f4233b4ad8a4bb2afd7783b6431a3c1c2831f003dc3e864511dfe7d939d⟩ (by decide +kernel),
  checkedHints ⟨32586808564283, 11, 0x92becf85668c63ddb6da0bc1be035be0d11dfe5d9adefab60c340cdcbd0a55c1ba36ca925fa119da56f8be4fb218d1e0e1418f801ee1f432288eff3ecf3545d⟩ (by decide +kernel),
  checkedHints ⟨32586808564523, 10, 0x2121e5f766daa2ed6f663bead8a8c6598c340cdcbd0ac52adb5d1bcacc249ac6dad08ced2b6655e1f7f5ddb6eb260238c50447e8f42c863478385063e007b87d0ac64511dfe4e77d9⟩ (by decide +kernel),
  checkedHints ⟨32586808564538, 11, 0x201e6e3e2cf84747bb6dbea71f7c47311cf0690aec98efab6049369b83687f919d88f668630d03372f429d706e8de0cd3264a4f18ec9f957ebbb6db218d1e0e1418f801ee1f438353aff2957d939d⟩ (by decide +kernel),
  checkedHints ⟨32586808578862, 11, 0x803cd636db2834eab1765d74c77d5b0d181c4f4ebfce55e1f7f5ddb6ccb368630d03372f429d563a371471219f08b3e8e42d0c4ef030433b47a121b6431a3c1c2831f003dc3e853aac7f9ce5d77d9⟩ (by decide +kernel),
  checkedHints ⟨32586808580654, 11, 0x208c7fcac47bb6dbb9f3060ff5d99559cd0a7558ff2ecf56c68c0e27a75fe72af0fbfaeedb6659b43186819b97a14eab1d1b8a3890cf8459f47216862766431a3c1c2831f003dc3e853aac7f9ce7d945d⟩ (by decide +kernel),
  checkedHints ⟨32587266171829, 10, 0x9f7317caaad0b95a1dc36e4fccdee6098e557d2dfde8df2f65fff3a13ef673b8eb6d191bcf07be43b4159e4c2c699388f27ec43088fd1f77a5c9c6f58b30b2797b793f4e8ca859f46f400f5edf77b7cd0ef27ce8d⟩ (by decide +kernel),
  checkedHints ⟨32587282907829, 9, 0x4d13a172b0dbd1dda4c0ccf42abe96fef46c46f3c1c3b41597271bd62cc2c9e5ede4fd3a32a167d1bd003d7b7dded09f3bcd0d⟩ (by decide +kernel),
  checkedHints ⟨32587819402030, 8, 0x20d269d639d1b168e8486d28c60f028c8e007c0b429d779fe7d9⟩ (by decide +kernel),
  checkedHints ⟨32588157049499, 10, 0x4d5376d5aec46c06e5b6d537cf9e4db2a75dbb761d9ce403ccb2671765aa86f632ae4dfaeedb79d60e21cecef28cd2411c2831f003dc3ce393645eabcd539⟩ (by decide +kernel),
  checkedHints ⟨32588158751640, 9, 0x11d8c39ce767793b5a739f76437b31dec4c1c4fa6b957ebbb6dd34c5edf5f61418f801ee1f4d4e39cf5511d⟩ (by decide +kernel),
  checkedHints ⟨32588159126429, 6, 0x46aa1bd98ec946399e92e1c4c3a9f64fcaa1418f801ee1f22f55⟩ (by decide +kernel),
  checkedHints ⟨32588159142620, 8, 0x2631f5576d5aec06d3ac1127cce464c049fa97e550a0c7c00f70fce7aaaaecb5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank115 : List ProvedWord := [
  checkedHints ⟨32588159146525, 8, 0x7abcd7d58c726a7f2adb6f3af2185063e007b87f559179acb545d⟩ (by decide +kernel),
  checkedHints ⟨32588409412845, 9, 0x3b331cb3531e8b09615ea236f2c8ffdeef964cdc9999e139357ae8d856f49ae4d36d81cecec676083801ec2439357a9729cc0d⟩ (by decide +kernel),
  checkedHints ⟨32588418909109, 10, 0xe0cd22654630d03372f4383746c525d957ebbc1db218d1e0e1418f801ee1f4322ff3ecb7207d⟩ (by decide +kernel),
  checkedHints ⟨32588418911133, 10, 0x44a917f726ec8ae86f663beade54ccab73f7f5dc8dfd1810ae91db2a519a772f866742bd0e0d1497655faef076c863478385063e007b87d0c8bfcecefb207d⟩ (by decide +kernel),
  checkedHints ⟨32588672746423, 10, 0x43cf697ef37ecfb67f37dec86c98c26bfcc8f786c186adb03481b2bdbef7b3d8a2d0cce42c0dd1b0219da3810c131f13fc3c8581bfcd2eccec1f5b9⟩ (by decide +kernel),
  checkedHints ⟨32588687364961, 11, 0x105773f5eb55b6b2be836d6f76bd98ecceb4afd84fb196630d03372f42b10bfdd1b4518459f47a189d89d8680afaf6d36fd7db218d1e0e1418f801ee1f4313ab1fe51761761af55⟩ (by decide +kernel),
  checkedHints ⟨32588687628829, 12, 0xa71875579f5db56bb01b11b4eba0c916ca9d76eddfaf66721b3b9cbb2d56b7b0dee5ff9b31c24ff9c9e92fb8edbe8c085748ed9528cd3b97c333a15e86da9957ebbb6de75b218d1e0e1418f801ee1f4322ff3b3bd579acb539d⟩ (by decide +kernel),
  checkedHints ⟨32588689458103, 8, 0x40c356d81a40d95edf7bd9ec516866721606e8d810ced1c086098f89fe1e42c0dfe6975b9⟩ (by decide +kernel),
  checkedHints ⟨32588691538740, 8, 0x28c98d269d746cb4742436946307814647003e05a14ebfcc4ec35⟩ (by decide +kernel),
  checkedHints ⟨32588691555182, 8, 0xa31d518d269d746cb4742436946307814647003e05a14ebfcc4ef55⟩ (by decide +kernel),
  checkedHints ⟨32588884476855, 5, 0x8746cde801f23b1cd0d⟩ (by decide +kernel),
  checkedHints ⟨32588897059767, 7, 0x2164ce5638e77324e17ed7e424c74e206059d93f2a85063e007b87e0df671add5⟩ (by decide +kernel),
  checkedHints ⟨32588899156919, 6, 0x27d1c72436001f1ca5598d0d⟩ (by decide +kernel),
  checkedHints ⟨32588943197111, 7, 0x45931a4f3ae8d860e07ede66007e75a1fe6675b9⟩ (by decide +kernel),
  checkedHints ⟨32588953711514, 10, 0x93613df06ca086768f45a3c4d29df2c57ed2641e526333ee5c85e5ecf460cac93054e129a94f59e19da3a126cc474954c90fd8c60cb7ccb80c9d093691893c0b7f8790bfcb7207dd9d⟩ (by decide +kernel),
  checkedHints ⟨32588953959190, 10, 0x9f4793d3f995edf7b8ed98f63c4fe2615adee6199d0aed9739fa2531e2694ef962bf69320f293199f72e42a55e5ed627f4795a08adda3b8fad3b2433a692608cfcce191c696ff460ade2b7cadc852526433b4769da126cc474954c90fd8c60cb7ccb80c9d093691893c0b7f8790a957f9d9d39d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank116 : List ProvedWord := [
  checkedHints ⟨32588953973526, 9, 0x14af37f1caf727aebb7decc7b0d9410ced1e8b4789a53be58afda4c83ca4c667dcb90bcbd9e8c1959260a9c253529eb3c33b47424d988e92a9921fb18c196f9970193a126d23127816ff0f217f945dd9d⟩ (by decide +kernel),
  checkedHints ⟨32588955800330, 12, 0x1090f7b9ef7467d3a8f7563b3b6db1627093091cd27439ca75d9d58bb263beaddb4c65b5f56dbef6dbfb25f62bda74c0e27a75fe72af0fbfaeedb6659c51c4867c22cfa390b43fcc4ecaacc326ccf45a437f46042ba476ca94669dcbe199d0af429d7030433b47a121b6431a3c1c2831f003dc3e853aff2b1ce7677d945d⟩ (by decide +kernel),
  checkedHints ⟨32588955933468, 11, 0x573eacfb6207eda86f663bead85cfa9d72afd776dbc1d8372714e11e490526194198c4af0ced1e85a7714650c247d24465c191e0e91c23bd1a516499891274853f318f32eea31cac5f0b1a64ce8c49fa97f87d0a75ce7d9d9d39d⟩ (by decide +kernel),
  checkedHints ⟨32588956044061, 10, 0x46c4e4515d0deeb7b31df56f2a6655b9fbfaee46fe8c085748ed9528cd3b97c333a15e87068a4bb2afd7783b6431a3c1c2831f003dc3e8645fe7677d939d⟩ (by decide +kernel),
  checkedHints ⟨32588956047901, 12, 0x14ec97be0f3efb38dab5d80d88da75c74c24515d766b7b0defab7953629f17c9ffe7ebbb6dc8dfd1810ae91db2a519a772f866742bd0b218d1e0e1418f801ee1f43fce0dd9df679acb545d⟩ (by decide +kernel),
  checkedHints ⟨32588956048141, 11, 0x81c9d567b9306b758bb36d4575176b7b31df56d953663449ce4d991b2bb26e8f43c5bf46042ba476ca94669dcbe199d0af42b1b6a655e1f7f5ddb6eb260238c50447e8f42c863478385063e007b87d0ac645fe4574e77d9⟩ (by decide +kernel),
  checkedHints ⟨32588956048156, 11, 0x995331b7dec57b25f71db113b97d3abb21bd98efab632aa75b9fbfaeedb6d0fe8c085748ed9528cd3b97c333a15e853ae0dc19a64c949e31d93f2afd776db6431a3c1c2831f003dc3e8706a75fe7d9d9d39d⟩ (by decide +kernel),
  checkedHints ⟨32588956062486, 11, 0x89da83ec27dbaf72bf6ba3d9db6d8693c1bb3aec86f663bead98a7f47fce0d424d0b8a7ff92b6e0dc9edf7b25f619553aff3f5ddb6f0765566193667a2d21bfa30215d23b654a334ee5f0cce857a14eb818219da3d090db218d1e0e1418f801ee1f429d7f9ce7677d945d⟩ (by decide +kernel),
  checkedHints ⟨32588956062492, 11, 0x2e5edfd6da097a0f95f09e8bb8f9fc7fbff50783356d31b7dec97d8af7746349e0d76437b31df56c32aa75fe7ebbb6de0ecaacc326ccf45a437f46042ba476ca94669dcbe199d0af429d7030433b47a121b6431a3c1c2831f003dc3e853aff39cfb3b3a87d⟩ (by decide +kernel),
  checkedHints ⟨32588956064284, 12, 0x14e30f3efb2b5d80d88da75e718d89a75ce5d90defab619553aff3f5ddb6f076d0fe8c085748ed9528cd3b97c333a15e853a990c68f070a0c7c00f70fa14ebfce73ecececb539d⟩ (by decide +kernel),
  checkedHints ⟨32607566824103, 6, 0x9ca6183dcf4007dcf6861af4d⟩ (by decide +kernel),
  checkedHints ⟨32607573117165, 7, 0x19e9861df2ecf0f63a3aefb4f522c0d46127ea5ebbec352f003df99eb7ca35⟩ (by decide +kernel),
  checkedHints ⟨32607689933461, 8, 0x2ba9b5196cec4c06b1cb721c8003c1aef2dcb7598f35⟩ (by decide +kernel),
  checkedHints ⟨32607690427281, 9, 0x47d1cc6d9bad8a183569d90df918b18ada003ce20d7b9de662dccb5⟩ (by decide +kernel),
  checkedHints ⟨32607990728251, 8, 0x1697d9a1a17331fa3f1d18093d868538a8f618685a2c107003d86853880d29d⟩ (by decide +kernel),
  checkedHints ⟨32607990732343, 8, 0x1258ce8c049ec2a3d841c00f6101b42c3529d⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank117 : List ProvedWord := [
  checkedHints ⟨32608035541671, 9, 0x11747c2b95cdec9bb0024fb9ef0badb03bd2367ee79cd5e1b0c1ee7a003ee7b4333b2361abf5⟩ (by decide +kernel),
  checkedHints ⟨32608049452603, 8, 0x432d07f2a29f131a15d840feb2fdd4ee58d9dbc8630761083801ec3434280dfed29d⟩ (by decide +kernel),
  checkedHints ⟨32608053103979, 7, 0x82ab739ed0fafd9f59cf30e7a83d800f39ed0a09fed⟩ (by decide +kernel),
  checkedHints ⟨32608119494375, 5, 0x4e461a4c12624fd6d183801f4323679⟩ (by decide +kernel),
  checkedHints ⟨32608159389925, 7, 0x21126abedf33dd9547cc6cff3fe801efcdf3312e679⟩ (by decide +kernel),
  checkedHints ⟨32608166680295, 9, 0x116732f8f5d619ea1bf446de5f94f3b385f3c3fcccad953218c1d8420e007b0d090cf5f5d91539⟩ (by decide +kernel),
  checkedHints ⟨32608170804515, 9, 0x241ce87b57fef37eebbbe2983167838c1d0740593da9e007a0ed080d9161af4d⟩ (by decide +kernel),
  checkedHints ⟨32608170874595, 5, 0x4183801f4235539⟩ (by decide +kernel),
  checkedHints ⟨32608171071290, 6, 0x4a1a3fda76c9463076140c00f8168406ab5⟩ (by decide +kernel),
  checkedHints ⟨32608227965291, 8, 0x87de53e5cc0ea57a2bdc8e6fa3a14e3c3b4ad9c3564ce29ded67d8007d0a7185d2e7b9a5d⟩ (by decide +kernel),
  checkedHints ⟨32608361655611, 8, 0x40f23047a14007d0a71c1b4ba87d79d⟩ (by decide +kernel),
  checkedHints ⟨32608386815719, 5, 0x5b130218263e27f878d5a5d⟩ (by decide +kernel),
  checkedHints ⟨32609025009963, 10, 0x4ca3edfa13edfa5d215b7be1da56c21a17d5b4f906d8c30fb53bdacfb4b18252c609a15a7602404e6f4f89e0e00782685215677f9a5dee5b9⟩ (by decide +kernel),
  checkedHints ⟨32609293318507, 10, 0x291cdcb9c2ed2eb6f7c3b4ad94163ee876b047db181efc40ef2ecaf457b049f3ea6334d04fafdf2f7a928f8f89e0ed34347003da6826853e6176977b979d⟩ (by decide +kernel),
  checkedHints ⟨32611981231031, 10, 0x2ad98dad8e6eab0d90ddd396db1bdcdda344ab7ed3deff2390e260d639a63f643919df7593192bf27c1a9f9992b706aecacb3c9e95b42831f003dc3c1afb3bcb75bab31⟩ (by decide +kernel),
  checkedHints ⟨32611985392567, 7, 0x812fd3fb5b1cdd521b118c007835ee779bab31⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank118 : List ProvedWord := [
  checkedHints ⟨32612036674279, 6, 0xa319e4e1a59f001fabb312e7b9⟩ (by decide +kernel),
  checkedHints ⟨32612064809422, 6, 0x4427d7d976c74789d85063e007b87c2606f55⟩ (by decide +kernel),
  checkedHints ⟨32612065287405, 7, 0x10a1b3ebd446de5a11d6f4adecd5041c00f61215ea9cbd5⟩ (by decide +kernel),
  checkedHints ⟨32612539228892, 7, 0x10ba9ced4feffb65f29bf7059be8e05f5f681801f02975be457639⟩ (by decide +kernel),
  checkedHints ⟨32641994067307, 5, 0x922bf5fcf6183801f432280d⟩ (by decide +kernel),
  checkedHints ⟨32642248717606, 6, 0x41b4f0ac2831f003dc3d633161d⟩ (by decide +kernel),
  checkedHints ⟨32642651542318, 10, 0xd5fe26f822cd926b155f47ab0efb3fd60b26b1767ab7ed72930459f47f9d1eb13b0c5314c7c4fb278f551ec1418f801ee1e3d7e75635d5874b9⟩ (by decide +kernel),
  checkedHints ⟨32642651542326, 10, 0x23d3131eadfb5896386728e8f521b4ed8593ca3b57fb09ec4599b18463e27993c2831f003dc3d4747acc6bac3561d⟩ (by decide +kernel),
  checkedHints ⟨32642651542330, 9, 0x4563767ab7ed60f5a2c314c531f13ec9e3d547b05063e007b878f5f9d38d7561d⟩ (by decide +kernel),
  checkedHints ⟨32644195250542, 8, 0x8cc6b139e96fef97b2eb028cbac2b89d8c5314c7c4fb27d36c2831f003dc3cbaac7574f9⟩ (by decide +kernel),
  checkedHints ⟨32644796674970, 6, 0x26519a482385063e007b879c7675b9⟩ (by decide +kernel),
  checkedHints ⟨32676156606011, 8, 0x178600cd6fb969c41c88f636338a8d80d8c345820e007b0909c5e2f56b9⟩ (by decide +kernel),
  checkedHints ⟨32676168731879, 5, 0xd54ce561b742e5f001f428d5b9⟩ (by decide +kernel),
  checkedHints ⟨32676168732103, 5, 0xd54ce561b742e5f001f428d5b9⟩ (by decide +kernel),
  checkedHints ⟨32676173450695, 5, 0xf31f51841c00f6158cb5⟩ (by decide +kernel),
  checkedHints ⟨32676205366843, 7, 0x11219cadb2073c3b8a92df083801ec271ee6eaf35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank119 : List ProvedWord := [
  checkedHints ⟨32676206890555, 7, 0x2398c3965ef0ec30d16107003d84e2cbd11d29d⟩ (by decide +kernel),
  checkedHints ⟨32676222142267, 7, 0x48a6e5332bcdb398dcadb281808ec20ac107003d8484e3756b9⟩ (by decide +kernel),
  checkedHints ⟨32676224697223, 7, 0x873180dbabd555b6388d3ed551b6ba2cbf6c9d46e27801e036eaf5598f35⟩ (by decide +kernel),
  checkedHints ⟨32676224697667, 7, 0x4b2cf8571def59547c29c7fbb3a34d563fdbc8c11c00f38f0a5c8f6f35⟩ (by decide +kernel),
  checkedHints ⟨32676225570999, 8, 0x96806fc8f5a76adb554eb2767fa1cd4fdbd6c5b2e54351849e01b354ea3713c00f01bc2dd5e1b31⟩ (by decide +kernel),
  checkedHints ⟨32676226030279, 7, 0x20f26ac61278093c06c0ecea3713c00f01b237b929d⟩ (by decide +kernel),
  checkedHints ⟨32676226273674, 8, 0x13867399f2d22cfd55b64309c7e7b8a92df40c00f814e2036ea8f6f35⟩ (by decide +kernel),
  checkedHints ⟨32676226276237, 8, 0x3b132c8dca8aaae56d9111df3a459293593c00ff9dbe6eaf35e1d⟩ (by decide +kernel),
  checkedHints ⟨32676235707319, 5, 0x40b6a2fb001f43c2c35⟩ (by decide +kernel),
  checkedHints ⟨32676235708219, 5, 0xbe8c007d080dfed⟩ (by decide +kernel),
  checkedHints ⟨32676235709803, 5, 0x4a8fe8c007d080dfed⟩ (by decide +kernel),
  checkedHints ⟨32676235709899, 3, 0x800fa1⟩ (by decide +kernel),
  checkedHints ⟨32676235713422, 6, 0x418382b191c00f816855abf5⟩ (by decide +kernel),
  checkedHints ⟨32676252788903, 7, 0x3948df2f44561b53b9355777f08da9dad3ce58d1b5eb6879860e007d0cf6f4d71d79d⟩ (by decide +kernel),
  checkedHints ⟨32676255217847, 9, 0x2c3fcaf898e8fb11b7963f2d3b61b002b86a5ec2107003d85f9219880a936b9⟩ (by decide +kernel),
  checkedHints ⟨32676257052855, 7, 0x68731952a8c8446c107003d8485e3d36b9⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank120 : List ProvedWord := [
  checkedHints ⟨32676257269939, 8, 0x9c37863a33880d8c345820e007b0909c5e35cdd5⟩ (by decide +kernel),
  checkedHints ⟨32676257403939, 9, 0x1b299c346d65f6195e6d9cb3788f10e46b61868b041c00f612138bc4476b961d⟩ (by decide +kernel),
  checkedHints ⟨32676258363575, 8, 0x1d6dadf0d8c17597b27225be024f34bcea3713df90d4bc00f7e41777949b31⟩ (by decide +kernel),
  checkedHints ⟨32676259039415, 8, 0x87d1b36ed6dd5aed69d87261cadb315b0d4bc00f7e6eaa4de9b31⟩ (by decide +kernel),
  checkedHints ⟨32676260198583, 5, 0x8c34633cf5a7b43dab19d46e27b2ed24d7b9a0ae007b2e82ef4d⟩ (by decide +kernel),
  checkedHints ⟨32676260348087, 6, 0x8156eebfb7e67e4655b82e9d46e27801e0bbbcc35⟩ (by decide +kernel),
  checkedHints ⟨32676273811001, 7, 0x1030d16107003d84e2cbde1d29d⟩ (by decide +kernel),
  checkedHints ⟨32676303144814, 7, 0x964c0d1a4750c0afd69463076140c00f8168406a8d⟩ (by decide +kernel),
  checkedHints ⟨32676340862407, 6, 0x128edd46107003d8563d3645⟩ (by decide +kernel),
  checkedHints ⟨32676349478187, 7, 0x432b13f6149011c2a3e8f42c390c60ec2107003d86848406f35⟩ (by decide +kernel),
  checkedHints ⟨32676353677774, 7, 0xef1894630761b9ea06003ee7b02d08f6f35⟩ (by decide +kernel),
  checkedHints ⟨32676353678761, 4, 0xe06307003e86f9⟩ (by decide +kernel),
  checkedHints ⟨32676358659329, 8, 0x11c3face58e21b3e3a39c5e4608e0079c6f9914eaab51ed⟩ (by decide +kernel),
  checkedHints ⟨32676359702587, 7, 0x6ea614847ea8ce375747d8f580ccf23047003ce2036eaa72cbd⟩ (by decide +kernel),
  checkedHints ⟨32676359768987, 6, 0x9f4638fcf6f23047003ce2036ea9d5⟩ (by decide +kernel),
  checkedHints ⟨32676359772827, 8, 0x2714cd49849ff3bdbf723bfa31c7e7b791823801e7101a0ba9c9d5⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank121 : List ProvedWord := [
  checkedHints ⟨32676359969230, 6, 0x1061f9ed03003e0501bbcf35⟩ (by decide +kernel),
  checkedHints ⟨32676405740471, 9, 0x198dd7dba76cdd6dbad8d322cfd92148e44beecbc8f1afb242873dd64633b21297fb31d7bd695f93efccc95bbb21418f801ee1fece3598b75a9d⟩ (by decide +kernel),
  checkedHints ⟨32676409902007, 6, 0x44c625fa7e396e486c1c4f790e4007ef3dcb7331⟩ (by decide +kernel),
  checkedHints ⟨32676439294877, 8, 0x23d959d80da319d9094bfd98ebdeb4afc9f7e664addd90a0c7c00f70ff671acb5a9d⟩ (by decide +kernel),
  checkedHints ⟨32676489534347, 10, 0x256c80bbbd54e27569f6bf9e31555fab95b65bbdac413ed89f369cb056190e23f478562c4c1a9fa97f36eb68519a482382b0a970519e9c5c9f4788e1418f801ee1f0938c8deab756b9⟩ (by decide +kernel),
  checkedHints ⟨32676492876547, 9, 0x4324d97becf8eea765d6072b6c9e4608e0079c5d76eacc5faff69d5⟩ (by decide +kernel),
  checkedHints ⟨32676497922958, 8, 0x1bc9777c765633d7d5b7eda18e490b4e79b0ac72996707da3c92394c32e51d54fe907e19da382562d3b1d1f4768fa8f49074e315ddce3b9ed3853c2b34b38a503629923e0ec9267fb2755698e98d556d90a0c7c00f70f72b82562ad7d9⟩ (by decide +kernel),
  checkedHints ⟨32676556151173, 10, 0x4e6cfd9788fd4caa6f78ddf36cb337667afdade18321c47e8f0ac5898353f52fe6d0a970519e9c5c9f4788e1418f801ee1f0991af156afd6b9⟩ (by decide +kernel),
  checkedHints ⟨32676560050309, 8, 0x21825d68531a754fd0dfa1efe0349824c49e007c8dbe679e9aad6b9⟩ (by decide +kernel),
  checkedHints ⟨32676572830980, 8, 0x87b387eb4ee6592b3389bb3ed6088fd1c2831f003dc3d62fd75755acb5⟩ (by decide +kernel),
  checkedHints ⟨32676572859847, 6, 0x9d1c4527d2bf27d625775f9992b758bb2088fd1c2831f003dc3d63eccb5⟩ (by decide +kernel),
  checkedHints ⟨32676572892397, 6, 0x80798da78561418f801ee1eb19e6b9⟩ (by decide +kernel),
  checkedHints ⟨32676593899687, 7, 0x400127d93c00f81b312e679⟩ (by decide +kernel),
  checkedHints ⟨32676606483874, 6, 0xb68c6d39c615e519a482385063e007b879c56331⟩ (by decide +kernel),
  checkedHints ⟨32676667412023, 11, 0x16f1b8d57df00f33b38d5aa936d6f75db1ca93779bdc36c10af8d547b1726667c6aabed4efc77f47946a3ae3bfede36c465fe8d31360e91d90c68f0751d11666c6118f89e64f0a0c7c00f70f51da1de7f96e67929d⟩ (by decide +kernel),
  checkedHints ⟨32676676372019, 8, 0x281e73bfb2df1e26edacbd613888f65c98c345841c00f6138bb6b2f52ac35⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank122 : List ProvedWord := [
  checkedHints ⟨32676693431863, 7, 0x21b18e8f13b083801ec24202dd529d⟩ (by decide +kernel),
  checkedHints ⟨32676700227939, 7, 0x46c4c12c24dbe3b3eb09b48b2aae6f790cf89e0ec2107003d84124dab1fed⟩ (by decide +kernel),
  checkedHints ⟨32676707921521, 6, 0x4086f2304761083801ec27129de1d⟩ (by decide +kernel),
  checkedHints ⟨32676709156663, 6, 0x3bc64630a0c7c00f70fde6badd5⟩ (by decide +kernel),
  checkedHints ⟨32676710188582, 9, 0x13cafaf6edd971894cc6b53bfeedd46107003d8562a7e972ad61af35⟩ (by decide +kernel),
  checkedHints ⟨32676710190443, 6, 0x10918c345841c00f6138ac4b9⟩ (by decide +kernel),
  checkedHints ⟨32676710192954, 5, 0x861a2c20e007b09c779⟩ (by decide +kernel),
  checkedHints ⟨32676710204275, 7, 0xb033a30127b09c547b1868b083801ec27101acbd⟩ (by decide +kernel),
  checkedHints ⟨32676735372859, 9, 0x6a662769eb56ffd84fb1bdccccec2abed4ec618c8e346c342a3de43183b0841c00f61a1f9df1a87d29d⟩ (by decide +kernel),
  checkedHints ⟨32676742693947, 8, 0xa5597be38b17c27bbd6e3bc6d9b1332b73888f60a0c7c00f70f38a5543e8f6f35⟩ (by decide +kernel),
  checkedHints ⟨32676743220587, 7, 0x456667cb1a1ee7c767d77930223f47a105063e007b879c562954b9⟩ (by decide +kernel),
  checkedHints ⟨32676759553843, 7, 0x49b311368b1d1e2761418f801ee1f0938dd529d⟩ (by decide +kernel),
  checkedHints ⟨32676768386411, 7, 0x55599b13dcbac687c767d60447e8f423070561418f801ee1f42b1fed⟩ (by decide +kernel),
  checkedHints ⟨32676768665203, 9, 0x219f3555cdec9bb715b2fb0b2fdd4efc7790c247613a30127b0d0a8f790c60ec2107003d868406ff6c3529d⟩ (by decide +kernel),
  checkedHints ⟨32676768728631, 10, 0xb8ac3e723afff667d99683f9514f898d0aec3c2936b2fdd4ef28d8372b9bd93760198b682db35667de43091d84e8c049ec342a3de43183b0841c00f61a101bc2c35fed29d⟩ (by decide +kernel),
  checkedHints ⟨32676768909082, 7, 0x592665a0fe5453e26342bb0ab565fba9d94347fb4ed942a3dfcf790c60ec2107003d868406ab5fed⟩ (by decide +kernel)
]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def bank123 : List ProvedWord := [
  checkedHints ⟨32676768910699, 8, 0x3c536a3dcae29842bd0ac58597efc7630fcf62460348b34950943cffbf3de43183b0841c00f61a101ab1fed⟩ (by decide +kernel),
  checkedHints ⟨32676769169675, 8, 0x8aacc556ec32290d09f5b68e28c20e007b0d0ac645fed⟩ (by decide +kernel),
  checkedHints ⟨32676769172921, 4, 0xc51841c00f61a1⟩ (by decide +kernel),
  checkedHints ⟨32676769176026, 4, 0xc51841c00f61a1⟩ (by decide +kernel),
  checkedHints ⟨32676808609489, 8, 0x17860c33151b796086f2304761083801ec27198cb529de1d⟩ (by decide +kernel),
  checkedHints ⟨32676819048167, 9, 0xd94c657d7b0f9ca7d8446d46d90c60ec2107003d868485e343aa36b9⟩ (by decide +kernel),
  checkedHints ⟨32676835821287, 8, 0x8da3c8630761083801ec342b186b5ca8d⟩ (by decide +kernel),
  checkedHints ⟨32676886090885, 8, 0x1010faeb0a8d51b11b05240470a8fa3d0b0e43183b0841c00f61a121f5d91539⟩ (by decide +kernel),
  checkedHints ⟨32676886152119, 8, 0x100cc8630761083801ec342430d6b9a1d⟩ (by decide +kernel),
  checkedHints ⟨32676886153015, 9, 0x100cc93643183b0841c00f61a12101b0d6b9a1d⟩ (by decide +kernel),
  checkedHints ⟨32676886155959, 7, 0x2186b911b796643183b0841c00f61a121ae539⟩ (by decide +kernel),
  checkedHints ⟨32676886156855, 8, 0x11f911b51b796649b218c1d8420e007b0d09080dae539⟩ (by decide +kernel),
  checkedHints ⟨32677322664371, 10, 0x4ca6c19f3d71ec61f1df2f66acecb3a12159d80db218c1d8420e007b0d090bc67b6575e76b9⟩ (by decide +kernel),
  checkedHints ⟨32677324699831, 8, 0xb8e72b9c0eef6c3f3e3be5ec25aa9fe27b36e0f645533eb4ed3b0218263e27f87b0afccf6b8ea4d⟩ (by decide +kernel),
  checkedHints ⟨32677592086711, 8, 0x1b89cae7b5a927b7db59baec0ecaf77b61453b2cf07614751b89e1beeb69154cfad3b4ec086098f89fe1ec282ecf6b8ea4d⟩ (by decide +kernel)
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
namespace Erdos142Interval90.WholeRight23
open FourTermInterval Erdos142Interval90.LeftTwentyThree

def rightOK := _root_.OMA.Erdos142.Omission.completeCatalogue.has

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem rank10 : checkRank rightOK 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem rank11 : checkRank rightOK 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem rank12 : checkRank rightOK 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem rank13 : checkRank rightOK 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem rank14 : checkRank rightOK 14 = true := by decide +kernel

theorem all_ranks (k : Nat) (lo : 10 ≤ k) (hi : k ≤ 14) : checkRank rightOK k = true := by
  have cases : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact rank10
  · exact rank11
  · exact rank12
  · exact rank13
  · exact rank14

end Erdos142Interval90.WholeRight23

namespace FourTermInterval
theorem opposite23 {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23) : count s 45 45 ≤ 17 := by
  apply Erdos142Interval90.LeftTwentyThree.covers free left Erdos142Interval90.WholeRight23.rightOK
  · intro word held accepted
    have bound := _root_.OMA.Erdos142.Omission.completeCatalogue.sound word accepted s free
      (fun j hj => (held j (List.mem_filter.mp hj).2).2)
    exact bound
  · exact Erdos142Interval90.WholeRight23.all_ranks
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

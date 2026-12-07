import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

/-! A 22-point progression-free half of the 90-site interval leaves room for at most 18 points in the other half. The rank dictionary enumerates the 23-site suffix. Each continuation branches on physical sites and closes by shorter masked interval bounds. -/

namespace OMA.Erdos142P22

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

namespace FourTermInterval.MaskCapacity

/-- The count comparison only needs inclusion on the interval being counted. -/
theorem count_le_on {selected possible : Nat → Bool} (start length : Nat)
    (subset : ∀ point, start ≤ point → point < start+length →
      selected point = true → possible point = true) :
    count selected start length ≤ count possible start length := by
  induction length generalizing start with
  | zero => exact Nat.le_refl 0
  | succ length ih =>
    have tail := ih (start+1) (fun point lower upper =>
      subset point (by omega) (by omega))
    cases chosen : selected start with
    | true =>
      have allowed := subset start (by omega) (by omega) chosen
      simpa only [count, chosen, allowed, if_true, Nat.add_le_add_iff_left] using tail
    | false =>
      cases h : possible start <;> simp [count, chosen, h] <;> omega

/-- A deletion certificate strictly decreases the available mask and preserves an upper bound on its capacity. -/
def deletion (cap : Nat → Nat) (word point : Nat) : Bool :=
  let smaller := word ^^^ 2^point
  decide (smaller < word ∧ cap smaller ≤ cap word)

/-- Code zero uses the size of the available set. A positive code identifies a progression. -/
def valid (width : Nat) (cap reason : Nat → Nat) (word : Nat) : Bool :=
  let code := reason word
  if code = 0 then
    decide (count (fun point => word.testBit point) 0 width ≤ cap word)
  else
    let start := (code-1) % width
    let step := (code-1) / width + 1
    decide (0 < step ∧ start+3*step < width) &&
      deletion cap word start && deletion cap word (start+step) &&
      deletion cap word (start+2*step) && deletion cap word (start+3*step)

theorem sound {width : Nat} {cap reason : Nat → Nat}
    (checked : ∀ word, word < 2^width → valid width cap reason word = true)
    (word : Nat) (range : word < 2^width)
    (selection : Nat → Bool) (free : Free selection width)
    (supported : ∀ point < width, selection point = true → word.testBit point = true) :
    count selection 0 width ≤ cap word := by
  induction word using Nat.strongRecOn with
  | ind word ih =>
    have certificate := checked word range
    by_cases zero : reason word = 0
    · simp only [valid, if_pos zero, decide_eq_true_eq] at certificate
      have countBound := certificate
      have included := count_le_on (selected := selection) (possible := fun point => word.testBit point)
        0 width (fun point _ within => supported point (by omega))
      exact Nat.le_trans included countBound
    · let start := (reason word - 1) % width
      let step := (reason word - 1) / width + 1
      simp only [valid, if_neg zero] at certificate
      change (decide (0 < step ∧ start+3*step < width) &&
        deletion cap word start && deletion cap word (start+step) &&
        deletion cap word (start+2*step) && deletion cap word (start+3*step)) = true at certificate
      simp only [Bool.and_eq_true, decide_eq_true_eq] at certificate
      obtain ⟨⟨⟨⟨⟨positive, inside⟩, atZero⟩, atOne⟩, atTwo⟩, atThree⟩ := certificate
      have close (site : Nat) (absent : selection site = false)
          (validDrop : deletion cap word site = true) : count selection 0 width ≤ cap word := by
        have drop : word ^^^ 2^site < word ∧ cap (word ^^^ 2^site) ≤ cap word :=
          of_decide_eq_true validDrop
        have stillSupported : ∀ point < width, selection point = true →
            (word ^^^ 2^site).testBit point = true := by
          intro point within chosen
          have distinct : site ≠ point := by
            intro same
            subst point
            rw [absent] at chosen
            contradiction
          rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne distinct, supported point within chosen]
          decide
        exact Nat.le_trans (ih _ drop.1 (Nat.lt_trans drop.1 range) stillSupported) drop.2
      by_cases first : selection start = true
      · by_cases second : selection (start+step) = true
        · by_cases third : selection (start+2*step) = true
          · exact close _ (Bool.eq_false_iff.mpr (free start step positive inside first second third)) atThree
          · exact close _ (Bool.eq_false_iff.mpr third) atTwo
        · exact close _ (Bool.eq_false_iff.mpr second) atOne
      · exact close _ (Bool.eq_false_iff.mpr first) atZero

/-- A checked masked block also bounds every translated subinterval of a larger free set. -/
theorem translated {width board start word : Nat} {cap reason : Nat → Nat}
    (checked : ∀ candidate, candidate < 2^width → valid width cap reason candidate = true)
    (range : word < 2^width) {selection : Nat → Bool} (free : Free selection board)
    (inside : start+width ≤ board)
    (supported : ∀ point < width, selection (start+point) = true → word.testBit point = true) :
    count selection start width ≤ cap word := by
  have direct := sound checked word range (fun point => selection (start+point))
    (free_translate free inside) supported
  simpa only [count_translate, Nat.add_zero] using direct


theorem checked_block {predicate : Nat → Bool} {start length : Nat}
    (checked : (List.range' start length).all predicate = true) :
    ∀ word, start ≤ word → word < start+length → predicate word = true := by
  intro word lower upper
  exact List.all_eq_true.mp checked word (List.mem_range'_1.mpr ⟨lower, upper⟩)

theorem combine {predicate : Nat → Bool} {lower middle upper : Nat}
    (left : ∀ word, lower ≤ word → word < middle → predicate word = true)
    (right : ∀ word, middle ≤ word → word < upper → predicate word = true) :
    ∀ word, lower ≤ word → word < upper → predicate word = true := by
  intro word below above
  by_cases earlier : word < middle
  · exact left word below earlier
  · exact right word (by omega) above

end FourTermInterval.MaskCapacity

namespace FourTermInterval.GroupedMask
open FourTermInterval.MaskCapacity

/-- The natural-number mask of a block in the physical interval. -/
def block (word start length : Nat) := (word >>> start) % 2^length

/-- An upper bound for the free selections supported on one given physical mask. -/
def Local (width word b : Nat) : Prop := ∀ selection : Nat → Bool, Free selection width →
  (∀ i < width, selection i = true → word.testBit i = true) → count selection 0 width ≤ b

/-- A table may be applied to shorter blocks by setting the additional sites to false. -/
def Oracle (width : Nat) (cap : Nat → Nat) : Prop :=
  ∀ word, word < 2^width → ∀ selection : Nat → Bool, Free selection width →
    (∀ i < width, selection i = true → word.testBit i = true) →
    count selection 0 width ≤ cap word

theorem from_checked {width : Nat} {cap reason : Nat → Nat}
    (checks : ∀ word, word < 2^width → valid width cap reason word = true) : Oracle width cap :=
  fun word inRange selection free supported => sound checks word inRange selection free supported

theorem count_agree {s t : Nat → Bool} (start length : Nat)
    (agree : ∀ i, start ≤ i → i < start+length → s i = t i) :
    count s start length = count t start length := by
  induction length generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [count]
    rw [agree start (by omega) (by omega), ih (start+1) (fun i lo hi => agree i (by omega) (by omega))]

theorem block_of_local {width board start length word b : Nat} {s : Nat → Bool}
    (localBound : Local width (block word start length) b) (free : Free s board) (inside : start+length ≤ board)
    (small : length ≤ width)
    (supported : ∀ i, start ≤ i → i < start+length → s i = true → word.testBit i = true) :
    count s start length ≤ b := by
  let t : Nat → Bool := fun i => decide (i < length) && s (start+i)
  have legal : Free t width := by
    intro a d positive _ p0 p1 p2 p3
    simp only [t,Bool.and_eq_true,decide_eq_true_eq] at p0 p1 p2 p3
    exact free (start+a) d positive (by omega) p0.2
      (by simpa only [Nat.add_assoc] using p1.2)
      (by simpa only [Nat.add_assoc] using p2.2)
      (by simpa only [Nat.add_assoc] using p3.2)
  have available (i : Nat) (_ : i < width) (selected : t i = true) :
      (block word start length).testBit i = true := by
    simp only [t,Bool.and_eq_true,decide_eq_true_eq] at selected
    simpa only [block,Nat.testBit_mod_two_pow,decide_eq_true selected.1,
      Bool.true_and,Nat.testBit_shiftRight] using
      (supported (start+i) (by omega) (by omega) selected.2)
  have bound := localBound t legal available
  have same : count t 0 length = count s start length := by
    calc
      count t 0 length = count (fun i => s (start+i)) 0 length := by
        apply count_agree
        intro i _ h
        have within : i < length := by omega
        simp [t,within]
      _ = count s start length := by simp only [count_translate,Nat.add_zero]
  have split := count_append t 0 length (width-length)
  rw [show length+(width-length)=width by omega, Nat.zero_add] at split
  omega

theorem block_upper {width board start length word : Nat} {cap : Nat → Nat} {s : Nat → Bool}
    (oracle : Oracle width cap) (free : Free s board) (inside : start+length ≤ board)
    (small : length ≤ width)
    (supported : ∀ i, start ≤ i → i < start+length → s i = true → word.testBit i = true) :
    count s start length ≤ cap (block word start length) := by
  have inRange : block word start length < 2^width :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)))
      (Nat.pow_le_pow_right Nat.zero_lt_two small)
  exact block_of_local (oracle _ inRange) free inside small supported

theorem by_population {n m b : Nat} (size : count m.testBit 0 n ≤ b) : Local n m b := by
  intro s _ supported
  exact Nat.le_trans (count_le_on 0 n (fun i _ within => supported i (by omega))) size

theorem by_progression {n m b a d : Nat} (positive : 0 < d) (inside : a+3*d < n)
    (zero : Local n (m ^^^ 2^a) b) (one : Local n (m ^^^ 2^(a+d)) b)
    (two : Local n (m ^^^ 2^(a+2*d)) b) (three : Local n (m ^^^ 2^(a+3*d)) b) :
    Local n m b := by
  intro s free supported
  have missing (j : Nat) (absent : s j = false) (child : Local n (m ^^^ 2^j) b) :
      count s 0 n ≤ b := by
    apply child s free
    intro i hi on
    have different : j ≠ i := by
      intro same
      subst i
      rw [absent] at on
      contradiction
    rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne different, supported i hi on]
    decide
  by_cases p0 : s a = true
  · by_cases p1 : s (a+d) = true
    · by_cases p2 : s (a+2*d) = true
      · exact missing _ (Bool.eq_false_iff.mpr (free a d positive inside p0 p1 p2)) three
      · exact missing _ (Bool.eq_false_iff.mpr p2) two
    · exact missing _ (Bool.eq_false_iff.mpr p1) one
  · exact missing _ (Bool.eq_false_iff.mpr p0) zero

def cost (cap : Nat → Nat) (word : Nat) (start : Nat) : List Nat → Nat
  | [] => 0
  | w::ws => cap (block word start w) + cost cap word (start+w) ws

theorem partition_upper {width board word : Nat} {cap : Nat → Nat} {s : Nat → Bool}
    (oracle : Oracle width cap) (free : Free s board) (parts : List Nat) (start : Nat)
    (small : ∀ w ∈ parts, w ≤ width) (room : start+parts.sum ≤ board)
    (supported : ∀ i, start ≤ i → i < start+parts.sum → s i = true → word.testBit i = true) :
    count s start parts.sum ≤ cost cap word start parts := by
  induction parts generalizing start with
  | nil => exact Nat.le_refl 0
  | cons w ws ih =>
    have limit : start+w+ws.sum ≤ board := by simpa only [List.sum_cons,Nat.add_assoc] using room
    have head := block_upper (start:=start) (length:=w) (word:=word) oracle free
      (by omega) (small w List.mem_cons_self)
      (fun i lo hi on => supported i lo (by simp only [List.sum_cons]; omega) on)
    have tail := ih (start+w) (fun n hn => small n (List.mem_cons_of_mem _ hn)) limit
      (fun i lo hi on => supported i (by omega) (by simpa only [List.sum_cons,Nat.add_assoc] using hi) on)
    simpa only [List.sum_cons,count_append,cost] using Nat.add_le_add head tail

end FourTermInterval.GroupedMask

namespace FourTermInterval.AvailabilityCatalogue
def available (width banned : Nat) : Nat := (2^width-1) ^^^ (banned % 2^width)
end FourTermInterval.AvailabilityCatalogue

namespace Erdos142Interval90.DirectTwelve
open FourTermInterval FourTermInterval.MaskCapacity FourTermInterval.GroupedMask

private def page (i : Nat) : Nat := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x150250350340450440440430d50050d40040050040040030150050050040050040040030050040040030040030030020150240d40040050040040030d40040d3003004003003002014004004003004003003002004003003002003002002001015024034033005004004003005004004003004003003002014004004003004003003002004003003002003002002001014023004003004003003002004003003002003002002001013003003002003002002001003002002001002001001000 else 0x160250360350460450450440560550550540550540540530160e50060050e50e40050040060050050040050040040030160250d50050060050050040d50050d40040050040040030150050050040050040040030050040040030040030030020160250350340e50e40050040060050050040050040040030150e40050040e40e3004003005004004003004003003002015024005004005004004003005004004003004003003002014004004003004003003002004003003002003002002001) else (if i < 3 then 0x160260360350460450450440d60f50d50f40060050050040160060060050060050050040060050050040050040040030160250d50f40060050050040d50f40d40f3005004004003015005005004005004004003005004004003004003003002016025035034006005005004006005005004005004004003015005005004005004004003005004004003004003003002015024005004005004004003005004004003004003003002014004004003004003003002004003003002003002002001 else 0x170260360350470460460450570560560550560550550540160660660650660650650640660650650640650640640630170260d60f50070060060050d60f50d50f40060050050040160060060050060050050040060050050040050040040030170260360350e60e50060050070060060050060050050040160e50060050e50e4005004006005005004005004004003016025006005006005005004006005005004005004004003015005005004005004004003005004004003004003003002)) else (if i < 6 then (if i < 5 then 0x160260350350460450450440d60060d50050060050050040160061950051950051940040060050050040050040040030150250d50051950051940040d50050d4004005004004003015005194004194004193003005004004003004003003002016025035034006005005004006005005004005004004003015005005004005004004003005004004003004003003002015024005004005004004003005004004003004003003002014004004003004003003002004003003002003002002001 else 0x170260360360460460450450570560560550560550550540170e61061050e60e51051040070060060050060050050040160260d60061960061950050d60060d50050060050050040160061950051950051940040060050050040050040040030170260360350e60e51051040070060060050060050050040160e51051040e50e4104103006005005004005004004003016025006005006005005004006005005004005004004003015005005004005004004003005004004003004003003002) else (if i < 7 then 0x170270360360470460460450d70f60d60f50070060060050170071960061960061950050070060060050060050050040160260d60f51960061950050d60f50d50f4006005005004016006195005195005194004006005005004005004004003017026036035007006006005007006006005006005005004016006006005006005005004006005005004005004004003016025006005006005005004006005005004005004004003015005005004005004004003005004004003004003003002 else 0x180270370360470460460450580570570560570560560550170670660660660660650650670660660650660650650640170260770760770760760750770760760750760750750740160760760750760750750740760750750740750740740730180270370360e70e61061050080070070060070060060050170e61061050e60e5105104007006006005006005005004017026007006007006006005007006006005006005005004016006006005006005005004006005005004005004004003))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x160260360350460450450440d60060d50050060050050040160060060050060050050040060050050040050040040030160250d50050060050050040d50050d4004005004004003015005005004005004004003005004004003004003003002016025035034006005005004006005005004005004004003015005005004005004004003005004004003004003003002015024005004005004004003005004004003004003003002014004004003004003003002004003003002003002002001 else 0x170260370360460450460450570560560550560550550540170e60070060e60e50060050070060060050060050050040160260d60061a61a50060050d61a50d50051a51a40050040160060060050060050050040060050050040050040040030160250360350e60e50060051a61a50060051a51a40050040160e50060050e50e40050040060050050040050040040030160250060051a51a40050041a51a40050041a41a3004003015005005004005004004003005004004003004003003002) else (if i < 11 then 0x170270370360470460460450d70f60d60f51161151151140170070070060070060060050070060060050060050050040160260d60f51161151151140d60f50d50f4115114114113016006006005006005005004006005005004005004004003017026036035007006006005007006006005006005005004016006006005006005005004006005005004005004004003016025006005006005005004006005005004005004004003015005005004005004004003005004004003004003003002 else 0x170270370360470460470460570560570560560550560550170670670660670660660650670660660650660650650640170270d70f61171161161150d70f60d60f51161151151140170070070060070060060050070060060050060050050040170260370360e70e60070061a71a60070061a61a50060050170e60070060e60e50060050070060060050060050050040170260070061a61a50060051a61a50060051a51a4005004016006006005006005005004006005005004005004004003)) else (if i < 14 then (if i < 13 then 0x170270360360470460460450d70070d60060070060060050170071960061960061950050070060060050060050050040160260d60061960061950050d60060d5005006005005004016006195005195005194004006005005004005004004003017026036035007006006005007006006005006005005004016006006005006005005004006005005004005004004003016025006005006005005004006005005004005004004003015005005004005004004003005004004003004003003002 else 0x180270370370470460460460580570570560570560560550180e71071060e70e61061050080070070060070060060050170270d70071961a61960060d71a60d60061a61a50060050170071960061960061950050070060060050060050050040170260370360e70e61061051a71a60070061a61a50060050170e61061050e60e51051040070060060050060050050040170260070061a61a50060051a61a50060051a51a4005004016006006005006005005004006005005004005004004003) else (if i < 15 then 0x180280370370480470470460d80f70d70f61171161161150180081970071970071960060080070070060070060060050170270d70f61171161161150d70f60d60f5116115115114017007196006196006195005007006006005006005005004018027037036008007007006008007007006007006006005017007007006007006006005007006006005006005005004017026007006007006006005007006006005006005005004016006006005006005005004006005005004005004004003 else 0x18028037037048047047046058057057056057056056055018068067067067067066066068067067066067066066065017027077077077076076076077076076076076075076075017077077076077076076075077076076075076075075074018027037036088087087086088087087086087086086085017087087086087086086085087086086085086085085084017026087086087086086085087086086085086085085084016086086085086085085084086085085084085084084083)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x160260360350460450450440d60060d50050060050050040160060060050060050050040060050050040050040040030160250d50050060050050040d50050d4004005004004003015005005004005004004003005004004003004003003002016025035034006005005004006005005004005004004003015005005004005004004003005004004003004003003002015024005004005004004003005004004003004003003002014004004003004003003002004003003002003002002001 else 0x170260370360470460460450570560560550560550550540170e60070060e60e50060050070060060050060050050040170260d60060070060060050d60060d50050060050050040160060060050060050050040060050050040050040040030170260360350e60e50060050070060060050060050050040160e50060050e50e4005004006005005004005004004003016025006005006005005004006005005004005004004003015005005004005004004003005004004003004003003002) else (if i < 19 then 0x170260360350470460460450d70f60d60f50070060060050171b61b61b50070060060051b61b51b51b40060050050040170260d60f50070060060050d60f50d50f40060050050040160060060050060050050040060050050040050040040030170260360350070060060051b61b51b51b40060050050040161b51b51b40060050050041b51b41b41b3005004004003016025006005006005005004006005005004005004004003015005005004005004004003005004004003004003003002 else 0x180270370360480470470460570560560550570560560550170670670660670660660650670660660650660650650640180270d70f60080070070060d70f60d60f50070060060050170070070060070060060050070060060050060050050040170260370360e70e60070061b71b61b61b50070060060050160e61b61b50e60e50060051b61b51b51b4006005005004017026007006007006006005007006006005006005005004016006006005006005005004006005005004005004004003)) else (if i < 22 then (if i < 21 then 0x170270360360470460460450d70070d60060070060060050170071960061960061950050070060060050060050050040160260d60061960061950050d60060d5005006005005004016006195005195005194004006005005004005004004003017026036035007006006005007006006005006005005004016006006005006005005004006005005004005004004003016025006005006005005004006005005004005004004003015005005004005004004003005004004003004003003002 else 0x170270370370470470460460570570560560570560560550170e71071060e60e61061051271261261251261251251240170270d70071970071960060d70070d60060070060060050170071960061960061950050070060060050060050050040170260370360e70e61061051271261261251261251251240160e61061050e60e5105104126125125124125124124123017026007006007006006005007006006005006005005004016006006005006005005004006005005004005004004003) else (if i < 23 then 0x180270370360480470470460d80f70d70f60080070070060171b71961b61970071960061b71b61b61b50070060060050170270d70f61970071960060d70f60d60f50070060060050170071960061960061950050070060060050060050050040180270370360080070070061b71b61b61b50070060060050171b61b61b50070060060051b61b51b51b4006005005004017026007006007006006005007006006005006005005004016006006005006005005004006005005004005004004003 else 0x180270380370480470470460580570570560580570570560170670670660670670660660670660660650670660660650180270780770780770770760780770770760770760760750170770770760770760760750770760760750760750750740180270380370e80e71071061281271271261271261261250170e71071060e70e6106105127126126125126125125124018027008007008007007006008007007006007006006005017007007006007006006005007006006005006005005004))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x170270370360470460460450d70070d60060070060060050170070070060070060060050070060060050060050050040170260d60060070060060050d60060d5005006005005004016006006005006005005004006005005004005004004003017026036035007006006005007006006005006005005004016006006005006005005004006005005004005004004003016025006005006005005004006005005004005004004003015005005004005004004003005004004003004003003002 else 0x180270380370470460470460580570570560570560560550180e70080070e70e60070060080070070060070060060050170270d70071a71a60070060d71a60d60061a61a50060050170070070060070060060050070060060050060050050040170260370360e70e60070061a71a60070061a61a50060050170e60070060e60e50060050070060060050060050050040170260070061a61a50060051a61a50060051a51a4005004016006006005006005005004006005005004005004004003) else (if i < 27 then 0x180270370360480470470460d70f70d60f61171161161150181b71b71b60080070070061b71b61b61b50070060060050170270d70f61171161161150d70f60d60f51161151151140170070070060070060060050070060060050060050050040180270370360080070070061b71b61b61b50070060060050171b61b61b50070060060051b61b51b51b4006005005004017026007006007006006005007006006005006005005004016006006005006005005004006005005004005004004003 else 0x180280380370480470480470580570570560570560570560180680680670680670670660680670670660670660660650180280d80f71181171171160d80f70d70f61171161161150180080080070080070070060080070070060070060060050180270380370e80e70080071a71a61b71b61a71a60070060170e71b71b60e70e60070061b71b61b61b50070060060050180270080071a71a60070061a71a60070061a61a5006005017007007006007006006005007006006005006005005004)) else (if i < 30 then (if i < 29 then 0x180280370370480470470460d80080d70070080070070060180081970071970071960060080070070060070060060050170270d70071970071960060d70070d6006007006006005017007196006196006195005007006006005006005005004018027037036008007007006008007007006007006006005017007007006007006006005007006006005006005005004017026007006007006006005007006006005006005005004016006006005006005005004006005005004005004004003 else 0x180280380380480470470470580580570570580570570560180e81081070e70e71071061281271271261271261261250180280d80081971a71970070d81a70d70071a71a60070060180081970071970071960060080070070060070060060050180270380370e80e71071061281271271261271261261250170e71071060e70e61061051271261261251261251251240180270080071a71a60070061a71a60070061a61a5006005017007007006007006006005007006006005006005005004) else (if i < 31 then 0x18028037037048047047046098098097097098097097096018098097097098097097096098097097096097096096095017027097097097097096096097097096096097096096095017097097096097096096095097096096095096095095094018027037036098097097096098097097096097096096095017097097096097096096095097096096095096095095094017026097096097096096095097096096095096095095094016096096095096095095094096095095094095094094093 else 0x18028038038048047048047058058057057058057057056018068068067068067067066068067067066067066066065018028078078078077077077078077077077077076077076018078078077078077077076078077077076077076076075018027038037088087088087088087087086087086087086017087087086087086087086087086086085087086086085018027088087088087087086088087087086087086086085017087087086087086086085087086086085086085085084)))))
private def entry (word : Nat) : Nat := ((page (word / 128)) >>> (12*(word % 128))) % 4096
def cap (word : Nat) : Nat := entry word % 16
private def reason (word : Nat) : Nat := entry word / 16
private def approved (word : Nat) : Bool := valid 12 cap reason word

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part0 : ∀ w, 0 ≤ w → w < 128 → approved w = true :=
  checked_block (predicate := approved) (start := 0) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part1 : ∀ w, 128 ≤ w → w < 256 → approved w = true :=
  checked_block (predicate := approved) (start := 128) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part2 : ∀ w, 256 ≤ w → w < 384 → approved w = true :=
  checked_block (predicate := approved) (start := 256) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part3 : ∀ w, 384 ≤ w → w < 512 → approved w = true :=
  checked_block (predicate := approved) (start := 384) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part4 : ∀ w, 512 ≤ w → w < 640 → approved w = true :=
  checked_block (predicate := approved) (start := 512) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part5 : ∀ w, 640 ≤ w → w < 768 → approved w = true :=
  checked_block (predicate := approved) (start := 640) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part6 : ∀ w, 768 ≤ w → w < 896 → approved w = true :=
  checked_block (predicate := approved) (start := 768) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part7 : ∀ w, 896 ≤ w → w < 1024 → approved w = true :=
  checked_block (predicate := approved) (start := 896) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part8 : ∀ w, 1024 ≤ w → w < 1152 → approved w = true :=
  checked_block (predicate := approved) (start := 1024) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part9 : ∀ w, 1152 ≤ w → w < 1280 → approved w = true :=
  checked_block (predicate := approved) (start := 1152) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part10 : ∀ w, 1280 ≤ w → w < 1408 → approved w = true :=
  checked_block (predicate := approved) (start := 1280) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part11 : ∀ w, 1408 ≤ w → w < 1536 → approved w = true :=
  checked_block (predicate := approved) (start := 1408) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part12 : ∀ w, 1536 ≤ w → w < 1664 → approved w = true :=
  checked_block (predicate := approved) (start := 1536) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part13 : ∀ w, 1664 ≤ w → w < 1792 → approved w = true :=
  checked_block (predicate := approved) (start := 1664) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part14 : ∀ w, 1792 ≤ w → w < 1920 → approved w = true :=
  checked_block (predicate := approved) (start := 1792) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part15 : ∀ w, 1920 ≤ w → w < 2048 → approved w = true :=
  checked_block (predicate := approved) (start := 1920) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part16 : ∀ w, 2048 ≤ w → w < 2176 → approved w = true :=
  checked_block (predicate := approved) (start := 2048) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part17 : ∀ w, 2176 ≤ w → w < 2304 → approved w = true :=
  checked_block (predicate := approved) (start := 2176) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part18 : ∀ w, 2304 ≤ w → w < 2432 → approved w = true :=
  checked_block (predicate := approved) (start := 2304) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part19 : ∀ w, 2432 ≤ w → w < 2560 → approved w = true :=
  checked_block (predicate := approved) (start := 2432) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part20 : ∀ w, 2560 ≤ w → w < 2688 → approved w = true :=
  checked_block (predicate := approved) (start := 2560) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part21 : ∀ w, 2688 ≤ w → w < 2816 → approved w = true :=
  checked_block (predicate := approved) (start := 2688) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part22 : ∀ w, 2816 ≤ w → w < 2944 → approved w = true :=
  checked_block (predicate := approved) (start := 2816) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part23 : ∀ w, 2944 ≤ w → w < 3072 → approved w = true :=
  checked_block (predicate := approved) (start := 2944) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part24 : ∀ w, 3072 ≤ w → w < 3200 → approved w = true :=
  checked_block (predicate := approved) (start := 3072) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part25 : ∀ w, 3200 ≤ w → w < 3328 → approved w = true :=
  checked_block (predicate := approved) (start := 3200) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part26 : ∀ w, 3328 ≤ w → w < 3456 → approved w = true :=
  checked_block (predicate := approved) (start := 3328) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part27 : ∀ w, 3456 ≤ w → w < 3584 → approved w = true :=
  checked_block (predicate := approved) (start := 3456) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part28 : ∀ w, 3584 ≤ w → w < 3712 → approved w = true :=
  checked_block (predicate := approved) (start := 3584) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part29 : ∀ w, 3712 ≤ w → w < 3840 → approved w = true :=
  checked_block (predicate := approved) (start := 3712) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part30 : ∀ w, 3840 ≤ w → w < 3968 → approved w = true :=
  checked_block (predicate := approved) (start := 3840) (length := 128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem part31 : ∀ w, 3968 ≤ w → w < 4096 → approved w = true :=
  checked_block (predicate := approved) (start := 3968) (length := 128) (by decide +kernel)

theorem upper : Oracle 12 cap := by
  apply from_checked (reason := reason)
  intro word small
  exact (MaskCapacity.combine (MaskCapacity.combine (MaskCapacity.combine (MaskCapacity.combine (MaskCapacity.combine part0 part1) (MaskCapacity.combine part2 part3)) (MaskCapacity.combine (MaskCapacity.combine part4 part5) (MaskCapacity.combine part6 part7))) (MaskCapacity.combine (MaskCapacity.combine (MaskCapacity.combine part8 part9) (MaskCapacity.combine part10 part11)) (MaskCapacity.combine (MaskCapacity.combine part12 part13) (MaskCapacity.combine part14 part15)))) (MaskCapacity.combine (MaskCapacity.combine (MaskCapacity.combine (MaskCapacity.combine part16 part17) (MaskCapacity.combine part18 part19)) (MaskCapacity.combine (MaskCapacity.combine part20 part21) (MaskCapacity.combine part22 part23))) (MaskCapacity.combine (MaskCapacity.combine (MaskCapacity.combine part24 part25) (MaskCapacity.combine part26 part27)) (MaskCapacity.combine (MaskCapacity.combine part28 part29) (MaskCapacity.combine part30 part31))))) word (Nat.zero_le word) small

end Erdos142Interval90.DirectTwelve

namespace Erdos142Interval90.ImplicitTwelve
open FourTermInterval FourTermInterval.Capped FourTermInterval.GroupedMask
open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.PhysicalDecision

def Supports (s : Nat → Bool) (word : Nat) : Prop :=
  ∀ i, i < 90 → s i = true → word.testBit i = true

def permitted (on : Nat) : Nat := available 90 (forbidden on 29)

theorem supported {s : Nat → Bool} (free : Free s 90) {on : Nat} (held : Known s on) :
    Supports s (permitted on) := by
  intro i inside selected
  have clear := forbidden_clear free held inside selected 29
  simp [permitted,available,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow,inside,clear]

def layout (width : Nat) (ns : List Nat) : Bool :=
  decide (ns.sum = width) && ns.all (fun n => decide (n ≤ 12))

def score (board start uniform : Nat) : List (List Nat) → Nat
  | [] => uniform
  | ns :: more => min (cost DirectTwelve.cap board start ns) (score board start uniform more)

private theorem score_upper {s : Nat → Bool} {board : Nat}
    (free : Free s 90) (support : Supports s board) (start width uniform : Nat)
    (fits : start+width ≤ 90) (baseline : count s start width ≤ uniform)
    (layouts : List (List Nat)) (valid : layouts.all (layout width) = true) :
    count s start width ≤ score board start uniform layouts := by
  induction layouts with
  | nil => exact baseline
  | cons ns more ih =>
    simp only [List.all_cons, Bool.and_eq_true] at valid
    have shape := valid.1
    simp only [layout, Bool.and_eq_true, decide_eq_true_eq] at shape
    have small (n : Nat) (h : n ∈ ns) : n ≤ 12 :=
      of_decide_eq_true (List.all_eq_true.mp shape.2 n h)
    have top := partition_upper (word := board) DirectTwelve.upper free ns start small
      (by rw [shape.1]; exact fits) (fun i _ hi selected => support i (by omega) selected)
    rw [shape.1] at top
    exact Nat.le_min.mpr ⟨top,ih valid.2⟩

def near : List (List Nat) := [[11,11],[12,10],[10,12],[5,12,5]]
def far : List (List Nat) := [[11,12],[12,11],[5,12,6],[6,12,5],[8,8,7]]

def packs (board : Nat) : Bool := decide (score board 45 13 near + score board 67 14 far ≤ 18)

private theorem packed {s : Nat → Bool} {board : Nat} (free : Free s 90)
    (support : Supports s board) (ok : packs board = true) : count s 45 45 ≤ 18 := by
  have left := score_upper free support 45 22 13 (by decide)
    (bound_sound ForwardCap44.all free 45 22 (by decide)) near (by decide)
  have right := score_upper free support 67 23 14 (by decide)
    (bound_sound ForwardCap44.all free 67 23 (by decide)) far (by decide)
  have joined := count_append s 45 22 23
  change count s 45 45 = count s 45 22 + count s 67 23 at joined
  have limit : score board 45 13 near + score board 67 14 far ≤ 18 := of_decide_eq_true ok
  omega

def pivot (on board : Nat) : Nat :=
  let unknown := ((board ^^^ (board &&& on)) >>> 45) % 2^45
  if unknown = 0 then 90 else 45 + Nat.log2 (unknown ^^^ (unknown &&& (unknown-1)))

def check : Nat → Nat → Nat → Bool
  | 0, _, board => packs board
  | k+1, on, board =>
    let j := pivot on board
    let insert := on ||| 2^j
    packs board || (decide (j < 90) &&
      check k on (board ^^^ 2^j) &&
      check k insert (board &&& permitted insert))

theorem checked {s : Nat → Bool} (free : Free s 90) (fuel on board : Nat)
    (held : Known s on) (support : Supports s board) (ok : check fuel on board = true) :
    count s 45 45 ≤ 18 := by
  induction fuel generalizing on board with
  | zero => exact packed free support ok
  | succ k ih =>
    let j := pivot on board
    change (packs board || (decide (j < 90) && check k on (board ^^^ 2^j) &&
      check k (on ||| 2^j) (board &&& permitted (on ||| 2^j)))) = true at ok
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with done | ⟨⟨inside,no⟩,yes⟩
    · exact packed free support done
    · cases h : s j with
      | false =>
        apply ih on (board ^^^ 2^j) held _ no
        intro i bound present
        have different : j ≠ i := by
          intro same
          subst i
          exact Bool.noConfusion (present.symm.trans h)
        rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne different, support i bound present]
        decide
      | true =>
        have more : Known s (on ||| 2^j) := by
          intro i member
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at member
          rcases member with old | same
          · exact held i old
          · subst i
            exact ⟨inside,h⟩
        apply ih (on ||| 2^j) (board &&& permitted (on ||| 2^j)) more _ yes
        intro i bound present
        rw [Nat.testBit_and, support i bound present, supported free more i bound present]
        decide

def good (word : Nat) : Bool := check 45 word (permitted word)

theorem from_list {words : List Nat} (ok : words.all good = true)
    {word : Nat} (mem : word ∈ words) {s : Nat → Bool} (free : Free s 90) (held : Known s word) :
    count s 45 45 ≤ 18 :=
  checked free 45 word (permitted word) held (supported free held) (List.all_eq_true.mp ok word mem)

end Erdos142Interval90.ImplicitTwelve

namespace Erdos142Interval90.SelectedTwelve

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def bottom : Array Nat := #[
  0x40610184060c104060c1030408083060c10304080830408082020400,0x5081018508101850810184060c1040810184060c104060c103040808,0x508102050810184080c184060c1040810184060c104060c103040808,0x50a1420508101850a1020508101850a1420508101850810184060c10,
  0x5081420508101850810184060c1040810184060c104060c103040808,0x60a1420508142060a142050810185081420406101850810184060c10,0x60a142860a142050a1020508101850a1420508101850810184060c10,0x60a182860a142060a1420508101860a1828508142060a14205081018,
  0x60a142060a142060a1420508101850a1420508101850810184060c10,0x60a142060a14205081018508101850a1420508101850810184060c10,0x60c182860a142060a142060a142060c182860a142060a14205081018,0x60a182860a142060a1420508101850a1420508101850810184060c10,
  0x70c182860a182870c182860a142060a1828508142060a14205081018,0x70c182870c182860a142060a142060c182860a142060a14205081018,0x70c182870c182870c182860a142060c182860a142060a14205081018,0x50a142850a102050a1020508101850a10204080c1850810184060c10,
  0x60c142860a142060c142860a142060c142850a102060a14205081018,0x70c182860a142070c182860a142060a1420508101860a14205081018,0x60c183060c142860c142860a142060c142850a102060a14205081018,0x70c183060c142870c182860a142070c182860a142070c182860a1420,
  0x60c182860c142860a142060a142060c142850a102060a14205081018,0x70e183070c182870c182870c182870e183060c142870c182860a1420,0x70c1c3070c182870c182860a142060c182860a142060a14205081018,0x80e1c3070c182880e1c3070c182870c182860a142070c182860a1420,
  0x80e1c3070c182880e1c3070c182870e183060c142870c182860a1420,0x60c182860a142060c142860a142060c182860a142060a14205081018,0x60a182850814205081420406101850a1420508101850810184060c10,0x60a182860a182860a1828508142060a1828508142060a14205081018,
  0x60c183060a182860a1428508142060c182860a142060a14205081018,0x70c1c3060a182870c182860a142070c1c3060a182870c182860a1420,0x60c182860a142060a1420508101860c182860a142060a14205081018,0x70e1c3070c182870c182860a142070e1c3070c182870c182860a1420,
  0x70c1c3060a182860a1828508142060c182860a142060a14205081018,0x70c1c3070c1c3070c1c3060a182870c1c3060a182870c182860a1420,0x70e1c3070c1c3070c1c3060a182870e1c3070c182870c182860a1420,0x70e183070c182870e183070c182870e183060c142870c182860a1420,
  0x70c1c3070c182870c1c3060a182870c182860a142070c182860a1420,0x70e1c3860c183070c183060a182870e183060c142870c182860a1420,0x80e1c3870c183080e1c3070c182880e1c3070c182880e1c3070c1828,0x80e1c3080e1c3080e1c3070c182870e1c3070c182870c182860a1420,
  0x70e1c3070c182870c182860a142070e183060c142870c182860a1420,0x8101c3880e1c3080e1c3070c18288101c3870e183080e1c3070c1828,0x70e1c3870c183070c183060a182870e1c3070c182870c182860a1420,0x70c183070c182860c142860a142060c182860a142060a14205081018,
  0x70c1c3070c182870c182860a142070c1c3060a182870c182860a1420,0x70c182870c182862a54a160a142060a54a160a142052850995081018,0x70c58a970c182870c182870c182870c58a970c182862a54a160a1420,0x72c5c3070c1c3072c58a970c182862c18a960a182862a54a160a1420,
  0x80e1c3080e1c3070c182870c182870e1c3070c182870c182860a1420,0x80e1c3080e1c3072c58a970c182870e1c3070c182870c182860a1420,0x72c5c3070c182872c58a962a54a162c182860a142062a54a15285099,0x70e1c3870e183070e183070c182870e183060c142870c182860a1420,
  0x72e1c3870e183072e18b070c182872e1c3062c182872c58a962a54a1,0x80e1c3080e1c3072c58a970c182870c58a970c182862a54a160a1420,0x70e1c3070e183070c182870c182870e183060c142870c182860a1420,0x80e5c3180e1c3080e1c3080e1c3072e58b170e183072c58a970c1828,
  0x80e203880e1c3080e1c3070c182870e1c3070c182870c182860a1420,0x82e603880e1c3082e5cb172c58a972e1c3070c182872c58a962a54a1,0x82e603880e1c3082e5cb180e1c3072e5c3170e183072c58a970c1828,0x70e1c3070c182870e183070c182870e1c3070c182870c182860a1420,
  0x70e1c3870c1c3070c183060a182870e1c3070c182870c182860a1420,0x80e203870c1c3080e1c3070c182880e203870c1c3080e1c3070c1828,0x80e5cb180e1c3072e18b070c182880e5cb180e1c3072c58a970c1828,0x80e203870c1c3070c1c3060a182870e1c3070c182870c182860a1420,
  0x80e203880e203872c5cb170c1c3072e1cb170c1c3072c58a970c1828,0x810203880e1c3080e1c3070c1828810203880e1c3080e1c3070c1828,0x810203880e203880e1cb170c1c30810203880e1c3080e1c3070c1828,0x8101c3880e1c308101c3880e1c308101c3870e183080e1c3070c1828,
  0x80e203880e1c3080e1cb170c18a972e1c3070c182872c58a962a54a1,0x810204070e1c3880e1c3870c1c308101c3870e183080e1c3070c1828,0x830204080e1c388301cb880e1c30830203872e1c3082e5cb172c58a9,0x72c5cb172c58a972c58a962a54a162c58a962a54a162a54a15285099,
  0x82e5cb182e5cb182e5cb172c58a972e5cb172c58a972c58a962a54a1,0x72e5cb872e18b072e18b070c182872e5c3170c582972c58a962a54a1,0x8305cb982e5cb18301cb880e1c308305cb980e5c3182e5cb172c58a9,0x82e603882e603882e5cb172c5c3072e5cb172c5c3072c58a970c1828,
  0x810204080e1c3880e1c3870c1c30810203880e1c3080e1c3070c1828,0x830604082e60388301cb880e1c30830603980e5c3182e5cb172c58a9,0x70e1c3070c182870c182870c182870e1c3070c182870c182860a1420,0x80e1c3070c1c3080e1c3070c182870c1c3060a182870c182860a1420,
  0x80e1c3870e183080e1c3070c182880e1c3070c182880e1c3070c1828,0x8101c3880e1c3080e1c3080e1c308101c3870e183080e1c3070c1828,0x910203880e1c30910203880e1c3080e1c3070c182880e1c3070c1828,0x910203880e1c30910203880e1c308101c3870e183080e1c3070c1828,
  0x70cdc3070c182870c182860a142066cd9ab66ad5a366ad5a3568d19b,0x80ee03880e1c3080e1c3070c182876eddb376cd9ab76cd9ab66ad5a3,0x80e203880e203880e203870c1c3080e203870c1c3080e1c3070c1828,0x810203880e203880e203870c1c30810203880e1c3080e1c3070c1828,
  0x80e203880e1c3080e203870c1c3080e1c3070c182880e1c3070c1828,0x910204080e1c38910203880e1c30910203880e1c30910203880e1c30,0x91020389102038910203880e1c30810203880e1c3080e1c3070c1828,0x80ee03880e1c3080e1c3070c182876edc3370cd82b76cd9ab66ad5a3,
  0x910e0409102038910203880e1c30870e03b80edc3386eddb376cd9ab,0x91220409102038910203880e1c3091220408101c38910203880e1c30,0x80e1c3880e1c3070e183070c182870e1c3070c182870c182860a1420,0x80e203880e1c3080e1c3070c182880e203870c1c3080e1c3070c1828,
  0x80e5cb180e1c3080e1c3080e1c3080e5cb180e1c3072c58a970c1828,0x82e603880e203882e5cb180e1c3072e1cb170c1c3072c58a970c1828,0x9102038910203880e1c3080e1c30810203880e1c3080e1c3070c1828,0x9102038910203882e5cb180e1c30810203880e1c3080e1c3070c1828,
  0x81020408101c388101c3880e1c308101c3870e183080e1c3070c1828,0x83020408101c388301cb880e1c30830203872e1c3082e5cb172c58a9,0x9102038910203882e5cb180e1c3080e5cb180e1c3072c58a970c1828,0x81020388101c3880e1c3080e1c308101c3870e183080e1c3070c1828,
  0x91060399102038910203891020388305cb98101c3882e5cb180e1c30,0x91024409102038910203880e1c30810203880e1c3080e1c3070c1828,0x9306440910203893060b982e5cb1830203880e1c3082e5cb172c58a9,0x9306440910203893060b9910203883060398101c3882e5cb180e1c30,
  0x810203880e1c308101c3880e1c30810203880e1c3080e1c3070c1828,0x810204080e203880e1c3870c1c30810203880e1c3080e1c3070c1828,0x910244080e2038910203880e1c30910244080e2038910203880e1c30,0x91060b991020388301cb880e1c3087060b986eddb382e5cb176cd9ab,
  0x910244080e203880e203870c1c30810203880e1c3080e1c3070c1828,0x9102440910244082e60b980e203883020b980e203882e5cb180e1c30,0x910e4409102038910203880e1c30870e1bb86eddb386eddb376cd9ab,0x9122440910244091020b980e203891224409102038910203880e1c30,
  0x76cddb376cd9ab76cd9ab66ad5a366cd9ab66ad5a366ad5a3568d19b,0x86ee03886eddb386eddb376cd9ab76eddb376cd9ab76cd9ab66ad5a3,0x80ee03b80edc3380edc3376cd9ab76edc3370cd82b76cd9ab66ad5a3,0x910e0409102038910e03b86eddb3870e03b80edc3386eddb376cd9ab,
  0x86ee1bb80e1db380e1db370c19ab76eddb376cd9ab76cd9ab66ad5a3,0x9102440910203891020b980e1cb1830203880e1c3082e5cb172c58a9,0x910e443810203b910203b80e1db3870e03b80edc3386eddb376cd9ab,0x9322448910204093220c091020389322440830203893060b982e5cb1,
  0x82e60b982e5cb182e5cb172c58a972e5cb172c58a972c58a962a54a1,0x93060b993060b993060b982e5cb183060b982e5cb182e5cb172c58a9,0x83060c08301cb88301cb880e1c30830603980e5c3182e5cb172c58a9,0x93260c193060b993220c0910203893260c1910603993060b982e5cb1,
  0x9306440930644093060b982e603883060b982e603882e5cb180e1c30,0x910e443910203b910203b80e1db3870e1bb86eddb386eddb376cd9ab,0x9326448930644093220c091020389326441910603993060b982e5cb1,0x810203880e1c3080e1c3070c18288101c3870e183080e1c3070c1828,
  0x86ee1bb86eddb386eddb376cd9ab76eddb376cd9ab76cd9ab66ad5a3,0x91060b991020388301cb880e1c3091060b9910203882e5cb180e1c30,0x91224409102038910203880e1c3091224409102038910203880e1c30,0x912204091020389122040910203891220408101c38910203880e1c30,
  0x91224489102040910204080e203891224409102038910203880e1c30,0x810203880e1c3080e1c3080e1c30810203880e1c3080e1c3070c1828,0x910203880e2038910203880e1c3080e203870c1c3080e1c3070c1828,0x91020408101c38910203880e1c30910203880e1c30910203880e1c30,
  0x912204091020389102038910203891220408101c38910203880e1c30,0xa1224409102038a1224409102038910203880e1c30910203880e1c30,0xa1224409102038a122440910203891220408101c38910203880e1c30,0x91024409102440910244080e2038910244080e2038910203880e1c30,
  0x91224409102440910244080e203891224409102038910203880e1c30,0x91024409102038910244080e2038910203880e1c30910203880e1c30,0x91224488102040910204080e203891220408101c38910203880e1c30,0xa1224489102040a1224409102038a1224409102038a1224409102038,
  0xa122440a122440a122440910203891224409102038910203880e1c30,0x910e4409102038910203880e1c30870e03b80edc3386eddb376cd9ab,0xa12e448a122440a1224409102038972e443910e03b970e1bb86eddb3,0xa142448a122440a1224409102038a1424489122040a1224409102038,
  0x910204091020388101c3880e1c30810203880e1c3080e1c3070c1828,0x91024409102038910203880e1c30910244080e2038910203880e1c30,0x91060b991020389102038910203891060b9910203882e5cb180e1c30,0x9306440910244093060b9910203883020b980e203882e5cb180e1c30,
  0xa122440a1224409102038910203891224409102038910203880e1c30,0xa122440a12244093060b9910203891224409102038910203880e1c30,0x910e443910e03b910e03b86eddb3870e03b80edc3386eddb376cd9ab,0x9322448912204093220c091020389322440830203893060b982e5cb1,
  0xa122440a12244093060b9910203891060b9910203882e5cb180e1c30,0x912244091220409102038910203891220408101c38910203880e1c30,0xa126441a122440a122440a12244093260c1912204093060b99102038,0x970e5c3970e1bb970e1bb86eddb3870e1bb86eddb386eddb376cd9ab,
  0xa326848a122440a3264c193060b99322440910203893060b982e5cb1,0xa122848a122440a122440910203891224409102038910203880e1c30,0xa326848a122440a3264c1a1224409326441912204093060b99102038,0x74c9d3274c992a74c992a64a952264c992a64a952264a9522548911a,
  0x84e9d3284e9d3284e9d3274c992a74e9d3274c992a74c992a64a9522,0x84e9d3a84e9d3274e993274c992a74e9d3274c992a74c992a64a9522,0x850a13a84e9d328509d3a84e9d32850a13a84e9d3284e9d3274c992a,0x84ea13a80e1d3280e1d3270c192a74e9d3274c992a74c992a64a9522,
  0x910213a84ea13a910213a80e1d3284ea13a74c9d3284e9d3274c992a,0x910a142910213a8501d3a80e1d32850a13a84e9d3284e9d3274c992a,0x950a542910213a950a13a84e9d32950a54284ea13a950a13a84e9d32,0x84ea13a84e9d3284e9d3274c992a74e9d3274c992a74c992a64a9522,
  0x950a13a950a13a93060b984e9d3285060b984e9d3282e5cb174c992a,0x910a13a910203884e9d3280e1c30850a13a84e9d3284e9d3274c992a,0x95264c1950a13a930a0ba910203895264c1950a13a93060b984e9d32,0x950a542910213a910213a80e1d32850a13a84e9d3284e9d3274c992a,
  0xa122542950a54293064c1910213a930a4c184ea13a93060b984e9d32,0xa12a542a122440950a13a9102038952a542950a13a950a13a84e9d32,0xa12a542a122542a1224c1910213a952a542950a13a950a13a84e9d32,0x950a13a950a13a950a13a84e9d32850a13a84e9d3284e9d3274c992a,
  0x850a1428509d3a8509d3a84e9d328509d3a74e993284e9d3274c992a,0x952a142950a13a952a142950a13a952a1428509d3a950a13a84e9d32,0xa122542950a13aa1224c191020b9930a13a84e9d3293060b982e5cb1,0x952a54a91221429522142910213a952a1428509d3a950a13a84e9d32,
  0xa32a54a9522142a32a4c2950a13aa32a542930a13aa3264c193060b9,0x93064c193060b993060b982e5cb183060b982e5cb182e5cb172c58a9,0xa3264c1a3264c1a3264c193060b993264c193060b993060b982e5cb1,0x93264c293220c0930a0ba910203893261418505d3993060b982e5cb1,
  0xa3464c9a3264c1a32a4c2a122440a3464c99526141a3264c193060b9,0xa326848a326542a3264c193061bb93264c1930613a93060b986eddb3,0xa12a84aa122442a122442910213a952a542950a13a950a13a84e9d32,0xa34684aa326542a3424c8a122440a3465499526141a3264c193060b9,
  0x76cdc3076cd9ab72c58a966ad5a366c58a966ad5a362a54a1568d19b,0x80e5cb180e1c3080e1c3076cd9ab76e5cb176cd9ab72c58a966ad5a3,0x82e603880e1db382e5cb176cd9ab72e1cb170c19ab72c58a966ad5a3,0x86ee03886eddb382e5cb176cd9ab76e5cb176cd9ab72c58a966ad5a3,
  0x91060399102038910203886eddb38305cb980edc3382e5cb176cd9ab,0x9306440910203893060b986eddb3830603980edc3382e5cb176cd9ab,0x910244091021bb82e60b980e1db383020b980e1db382e5cb176cd9ab,0x930644093061bb93060b982e5db383060b982e5db382e5cb176cd9ab,
  0x910244091021bb91021bb80e1db387021bb80e1db386eddb376cd9ab,0x970e440970e1bb970e1bb86eddb3870e1bb86eddb386eddb376cd9ab,0x91060b99102038910203886eddb387060b986eddb382e5cb176cd9ab,0x930644091021bb93060b986eddb383020b980e1db382e5cb176cd9ab,
  0x912244891220409122040910203891220408101c38910203880e1c30,0x970e440970e1bb93060b986eddb387060b986eddb382e5cb176cd9ab,0xa126441a122440a122440970e1bb93260c1910e03b93060b986eddb3,0xa326848a122440a3264c1970e1bb9326441910e03b93060b986eddb3,
  0x912244091020389122040910203891224409102038910203880e1c30,0x91224489102440910204080e203891224409102038910203880e1c30,0xa1228489102440a1224409102038a1228489102440a1224409102038,0xa1264c1a12244093220c0910203897264c1970e1bb93060b986eddb3,
  0x970e5c391021bb91021bb80e1db3870e1bb86eddb386eddb376cd9ab,0xa122848a1225c393064c191021bb93224c191021bb93060b986eddb3,0xa12e848a122440a1224409102038972e5c3970e1bb970e1bb86eddb3,0xa142848a122848a1224c19102440a142848a122440a1224409102038,
  0xa12e448a122440a12e443970e1bb972e443910e03b970e1bb86eddb3,0xa122848a122440a1224c191020b99322440910203893060b982e5cb1,0xa12e84b9122443a12244391021bb972e443910e03b970e1bb86eddb3,0xa342850a122448a3424c8a122440a3428489322440a3264c193060b9,
  0x970e4c1970e1bb970e1bb86eddb3870e1bb86eddb386eddb376cd9ab,0x93264c893220c093220c091020389326441910603993060b982e5cb1,0xa32e4c9a3264c1a32e4c3970e1bb972e4c3970e1bb970e1bb86eddb3,0xa326848a3265c3a3264c193061bb93264c193061bb93060b986eddb3,
  0xa12e84ba122443a12244391021bb972e5c3970e1bb970e1bb86eddb3,0xa346850a326848a3424c8a122440a346849a126441a3264c193060b9,0x91224409102038910203880e1c3091220408101c38910203880e1c30,0xa1228489102440910244080e203891224409102038910203880e1c30,
  0xa142848a122440a1224409102038a142848a122440a1224409102038,0xa142448a122440a142448a122440a1424489122040a1224409102038,0xa3464c9a3264c1a3424c8a122440a3464c9a126441a3264c193060b9,0xa142850a122448a1224489102440a142848a122440a1224409102038,
  0x912244091020389102038910203891224409102038910203880e1c30,0xa1224409102440a1224409102038910244080e2038910203880e1c30,0xa1224489122040a1224409102038a1224409102038a1224409102038,0xa142448a122440a122440a122440a1424489122040a1224409102038,
  0xb142848a122440b142848a122440a1224409102038a1224409102038,0xb142848a122440b142848a122440a1424489122040a1224409102038,0xa122848a1225c3a1225c391021bb97225c391021bb970e1bb86eddb3,0xa142848a122848a1228489102440a142848a122440a1224409102038,
  0xa122848a122440a1228489102440a1224409102038a1224409102038,0xa1428509122448a1224489102440a1424489122040a1224409102038,0xb142850a122448b142848a122440b142848a122440b142848a122440,0xa72e848a72e5c3a72e5c3970e1bb972e5c3970e1bb970e1bb86eddb3,
  0xa12e848a122440a1224409102038972e443910e03b970e1bb86eddb3,0xb14e850b142848b142848a122440a74e84ba12e443a72e5c3970e1bb,0xb142848b142848b142848a122440a142848a122440a1224409102038,0xb162850b142848b142848a122440b162850a142448b142848a122440,
  0x70cdc3370cd82b70cd82b66ad5a366cd82b60ad42366ad5a3568d19b,0x80edc3880e1c3080edc3376cd9ab76edc3370cd82b76cd9ab66ad5a3,0x91020408101c38910203880e1c30870203880e1c3086eddb376cd9ab,0x80ee03880edc3380e1c3076cd9ab76edc3370cd82b76cd9ab66ad5a3,
  0x910e0409102038910203886eddb3870e03b80edc3386eddb376cd9ab,0xa1224489102040a122440910203897224409102038970e1bb86eddb3,0x910e440910e03b910203886eddb3870e03b80edc3386eddb376cd9ab,0xa122848a12284893064c1910244093224c1910244093060b99102038,
  0x930e4c3930e0bb930e0bb86eddb3870e1bb86eddb386eddb376cd9ab,0xa326848a326848a3264c1930644093264c1930644093060b99102038,0xa1264c1a12244093220c09102038a1264c1a12244093060b99102038,0xa1224489122040a122440910203897224409102038970e1bb86eddb3,
  0xa12e448a122440a122440970e1bb972e443910e03b970e1bb86eddb3,0xa122848a122848a1228489102440a1228489102440a1224409102038,0xb142850a122448b142848a122440a742848a122440a72e5c3970e1bb,0xa122448a1224409122040910203891224409102038910203880e1c30,
  0xa122848a122440a1224409102038a1228489102440a1224409102038,0xa1264c1a122440a122440a122440a1264c1a12244093060b99102038,0xa326848a122848a3264c1a12244093224c1910244093060b99102038,0xb142848b142848a122440a122440a142848a122440a1224409102038,
  0xb142848b142848a3264c1a122440a142848a122440a1224409102038,0xa12e84ba12e443a12e443970e1bb972e443910e03b970e1bb86eddb3,0xa342850a142448a3424c8a122440a3428489322440a3264c193060b9,0xa72e848a72e5c3a3264c1970e1bb97264c1970e1bb93060b986eddb3,
  0xa12e848a12e443a122440970e1bb972e443910e03b970e1bb86eddb3,0xb146849b142848b142848a72e5c3a3464c9a12e443a3264c1970e1bb,0xa72e9cba72e5c3a72e5c3970e1bb972e5c3970e1bb970e1bb86eddb3,0xb346c50b142848b3468c9a3264c1a342848a122440a3264c193060b9,
  0xb142c50b142848b142848a122440a142848a122440a1224409102038,0xb346c50b142848b3468c9a72e5c3a346849a12e443a3264c1970e1bb,0x950a142950a13a8509d3a84e9d32850a13a84e9d3284e9d3274c992a,0x952a542950a13a952a142950a13a952a542950a13a950a13a84e9d32,
  0xa122542950a542a122542910213a950a54284ea13a950a13a84e9d32,0xa12a54aa1225429522142910213a952a542950a13a950a13a84e9d32,0xa52a94aa122542a52a542950a13aa52a94a950a542a52a542950a13a,0x950a542950a13a950a13a84e9d32850a13a84e9d3284e9d3274c992a,
  0xa52a542a52a542a3264c1950a13a95264c1950a13a93060b984e9d32,0xa5468c9a52a542a32a4c2a122440a5468c9a52a542a3264c1950a13a,0xa52a94aa122542a122542910213a952a542950a13a950a13a84e9d32,0xb14294aa52a94aa3268c9a122542a32a8c9950a542a3264c1950a13a,
  0xb14a94ab142848a52a542a122440a54a94aa52a542a52a542950a13a,0xb14a94ab14294ab1428c9a122542a54a94aa52a542a52a542950a13a,0xa52a542a52a542a52a542950a13a952a542950a13a950a13a84e9d32,0x950e543950e13b950e13b86eddb3870e13b84edd3386eddb376cd9ab,
  0xa52e54aa52a542a52e543970e1bb972e543950e13b970e1bb86eddb3,0xb14294aa52a542b1428c9a1224c1a32a542950a13aa3264c193060b9,0xa52e94ba12e543a52e543970e1bb972e543950e13b970e1bb86eddb3,0xb34a952a54254ab34a8caa52a542a74a94aa32a542a72e5c3970e1bb,
  0xa3268c9a3264c1a3264c193060b993264c193060b993060b982e5cb1,0xb3468c9b3468c9b3468c9a3264c1a3468c9a3264c1a3264c193060b9,0xa32e8caa32e4c3a32a4c2970e1bb972e543950e13b970e1bb86eddb3,0xb34e8d1b3468c9b34a8caa72e5c3a74e8cba52e543a72e5c3970e1bb,
  0xb346c50b34694ab3468c9a3265c3a3468c9a326542a3264c1970e1bb,0xb14ac52b14284ab14284aa122542a54a94aa52a542a52a542950a13a,0xb34ec52b34694ab34e8cba72e5c3a74e94ba52e543a72e5c3970e1bb,0xa1264c1a122440a122440970e1bb97264c1970e1bb93060b986eddb3,
  0xa326848a1225c3a3264c1970e1bb93224c191021bb93060b986eddb3,0xa72e849a72e5c3a72e5c3970e1bb972e4c3970e1bb970e1bb86eddb3,0xa142848a122440a142448a122440a142848a122440a1224409102038,0xa142850a122848a1224489102440a142848a122440a1224409102038,
  0xb142c50a122848b142848a122440b142c50a122848b142848a122440,0xb1468c9b142848a3424c8a122440a7468c9a72e5c3a3264c1970e1bb,0xa72e9cba1225c3a1225c391021bb972e5c3970e1bb970e1bb86eddb3,0xb142c50b1429cba3268c9a1225c3a3428c9a1225c3a3264c1970e1bb,
  0xb14ec50b142848b142848a122440a74e9cba72e5c3a72e5c3970e1bb,0xb162c50b142c50b1428c9a122848b162c50b142848b142848a122440,0xb14e850b142848b14e84ba72e5c3a74e84ba12e443a72e5c3970e1bb,0xb142c50b142848b1428c9a1224c1a342848a122440a3264c193060b9,
  0xb14ec53a14284bb14284ba1225c3a74e84ba12e443a72e5c3970e1bb,0xb362c58b142850b3628d0b142848b362c50a342848b3468c9a3264c1,0xa72e8c9a72e5c3a72e5c3970e1bb972e5c3970e1bb970e1bb86eddb3,0xa32e8cba32e4c3a32e4c3970e1bb972e5c3970e1bb970e1bb86eddb3,
  0xb34e8d1b3468c9b34e8cba72e5c3a74e8cba72e5c3a72e5c3970e1bb,0xb346c50b3469cbb3468c9a3265c3a3468c9a3265c3a3264c1970e1bb,0xb14ec53b14284bb14284ba1225c3a74e9cba72e5c3a72e5c3970e1bb,0xb366c58b346c50b3628d0b142848b366c51b146849b3468c9a3264c1,
  0xa142848a122440a1224409102038a1424489122040a1224409102038,0xb142c50a122848a1228489102440a142848a122440a1224409102038,0xb162c50b142848b142848a122440b162c50b142848b142848a122440,0xa3468d0a3424c8a3424c8a122440a346849a126441a3264c193060b9,
  0xb3668d1b3468c9b3628d0b142848b3668d1b146849b3468c9a3264c1,0xb162c58b142850b142850a122848b162c50b142848b142848a122440,0x76cddb370c19ab70c19ab60a15a366cd9ab66ad5a366ad5a3568d19b,0x80e203880e1db380e1db370c19ab76e1db370c19ab76cd9ab66ad5a3,
  0x80ee03b80e1db380e1c3370c19ab76eddb376cd9ab76cd9ab66ad5a3,0x910244080e2038910203880e1c3087021bb80e1db386eddb376cd9ab,0x9102440910203891021bb80e1db3870203880e1c3086eddb376cd9ab,0x910e44391021bb910203b80e1db3870e1bb86eddb386eddb376cd9ab,
  0xa1228489102440a122440910203897225c391021bb970e1bb86eddb3,0xa12e848a1225c3a1225c391021bb972e5c3970e1bb970e1bb86eddb3,0xa122848a122440a1225c391021bb97224409102038970e1bb86eddb3,0xb142848b142848a3264c1a122440a1264c1a12244093060b99102038,
  0xa142848a142448a122440a122440a1424489122040a1224409102038,0xb146849b142848b142848b142848a3464c9a142448a3264c1a122440,0xb346c50b142848b3468c9b142848a346849a142448a3264c1a122440,0x952a54a952a142952a142950a13a952a1428509d3a950a13a84e9d32,
  0xa54a54aa52a542a54a54aa52a542a54a54a952a142a52a542950a13a,0xa72e94aa52a542a72e5c3970e1bb972a542950a13a970e1bb86eddb3,0xa3468caa3424c8a32a4c2a122440a3465499526141a3264c193060b9,0xb3668d1b3468c9b34a8cab142848b3668d1a546549b3468c9a3264c1,
  0xb366c52b34694ab3628d0b142848b366951a546549b3468c9a3264c1,0x952a542950a13a950a13a9102038952a542950a13a950a13a84e9d32,0xa12a542a122542a122542910213a952a542950a13a950a13a84e9d32,0xa122542950a13aa122542910213a950a13a84e9d32950a13a84e9d32,
  0xa52a54a9522142a52a542950a13aa52a542950a13aa52a542950a13a,0x952a5429522140950a13a9102038952a1428509d3a950a13a84e9d32,0xa54a54aa52a542a52a542a122440a54a54a952a142a52a542950a13a,0xb142848a52a542b142848a122440a12a542950a13aa1224409102038,
  0xb14a84aa52a542b142848a122440a54a54a952a142a52a542950a13a,0xa142850a142448a142448a122440a1424489122040a1224409102038,0xa52e8c9a52a542a32a4c2970e1bb972e5c3970e1bb970e1bb86eddb3,0xa54a952a14254aa54254aa122542a54a54a952a142a52a542950a13a,
  0xa12e84ba1225c3a12244391021bb972e5c3970e1bb970e1bb86eddb3,0xb142c50a122848b142848a122440a7429cba1225c3a72e5c3970e1bb,0xa72e9cba72e5c3a3265c3970e1bb972e5c3970e1bb970e1bb86eddb3,0xb14ec50b1429cbb1428c9a1225c3a74e9cba72e5c3a72e5c3970e1bb,
  0xb162850b142848b162850b142848b162850a142448b142848a122440,0xa142848a122440a122440a122440a142848a122440a1224409102038,0xb142848a122848b142848a122440a1228489102440a1224409102038,0xb142850a142448b142848a122440b142848a122440b142848a122440,
  0xb162850b142848b142848b142848b162850a142448b142848a122440,0xc162c50b142848c162c50b142848b142848a122440b142848a122440,0xc162c50b142848c162c50b142848b162850a142448b142848a122440,0xa54a94aa52a542a52a542a122440a54a94aa52a542a52a542950a13a,
  0xb14294aa52a94ab14294aa122542a52a94a950a542a52a542950a13a,0xb14a94ab14294ab14294aa122542a54a94aa52a542a52a542950a13a,0xb14294aa52a542b14294aa122542a52a542950a13aa52a542950a13a,0xb54a952a54254ab54a94aa52a542b54a94aa52a542b54a94aa52a542,
  0xa52a94aa52a542a52a542950a13a952a542950a13a950a13a84e9d32,0xb54a94ab54a94ab54a94aa52a542a54a94aa52a542a52a542950a13a,0xa54a94aa542548a52a542a122440a54a54a952a142a52a542950a13a,0xb56a952b54a94ab54a94ab142848b56a952a54a54ab54a94aa52a542,
  0xc162c50b54a94ac162c50b142848b14a94aa52a542b142848a122440,0xc16ac52b54a94ac162c50b142848b56a952a54a54ab54a94aa52a542,0xb142c50b1429cbb1429cba1225c3a7429cba1225c3a72e5c3970e1bb,0xb14ec50b1429cbb1429cba1225c3a74e9cba72e5c3a72e5c3970e1bb,
  0xb142c50b142848b1429cba1225c3a742848a122440a72e5c3970e1bb,0xc162c58b142850c162c50b142848b762c50b142848b74e9cba72e5c3,0xb74ec50b74e9cbb74e9cba72e5c3a74e9cba72e5c3a72e5c3970e1bb,0xb14ec50b142848b142848a122440a74e84ba12e443a72e5c3970e1bb,
  0xc16ec58c162c50c162c50b142848b76ec53b14e84bb74e9cba72e5c3,0xc162c50c162c50c162c50b142848b162c50b142848b142848a122440,0xb142c50b142c50a3268c9a122848a3428c9a122848a3264c1a122440,0xb346c50b346c50b3468c9a326848a3468c9a326848a3264c1a122440,
  0xb1468c9b142848a3424c8a122440b1468c9b142848a3264c1a122440,0xb34ec53b14284bb34e8cba72e5c3a74e9cba32e5c3a72e5c3970e1bb,0xb142850a142448b142848a122440a742848a122440a72e5c3970e1bb,0xb14e850b142848b142848a72e5c3a74e84ba12e443a72e5c3970e1bb,
  0xa72e9cba12e5c3a72e5c3970e1bb972e5c3970e1bb970e1bb86eddb3,0xb74ec53b14284bb74e9cba72e5c3a74e9cba72e5c3a72e5c3970e1bb,0xb142850b142848a142448a122440a142848a122440a1224409102038,0xb142c50b142848b142848a122440b142c50a122848b142848a122440,
  0xb1468c9b142848b142848b142848b1468c9b142848a3264c1a122440,0xb346c50b142c50b3468c9b142848a3428c9a122848a3264c1a122440,0xc162c50c162c50b142848b142848b162c50b142848b142848a122440,0xc162c50c162c50b3468c9b142848b162c50b142848b142848a122440,
  0xb14ec53b14e84bb14e84ba72e5c3a74e84ba12e443a72e5c3970e1bb,0xb362c58b162850b3628d0b142848b362c50a342848b3468c9a3264c1,0xb74ec50b74e9cbb3468c9a72e5c3a7468c9a72e5c3a3264c1970e1bb,0xb14ec50b14e84bb142848a72e5c3a74e84ba12e443a72e5c3970e1bb,
  0xc166c51c162c50c162c50b74e9cbb3668d1b14e84bb3468c9a72e5c3,0xb74edd3b74e9cbb74e9cba72e5c3a74e9cba72e5c3a72e5c3970e1bb,0xc367058c162c50c366cd1b3468c9b362c50b142848b3468c9a3264c1,0xc163058c162c50c162c50b142848b162c50b142848b142848a122440,
  0xc367058c162c50c366cd1b74e9cbb366c51b14e84bb3468c9a72e5c3,0xa52a54aa52a542952a142950a13a952a542950a13a950a13a84e9d32,0xa54a94aa52a542a54a54aa52a542a54a94aa52a542a52a542950a13a,0xb14a952b14294aa54254aa122542a54a94aa52a542a52a542950a13a,
  0xb54ad52b14294ab54a94aa52a542b54ad52a52a94ab54a94aa52a542,0xb54a94ab54a94ab3468c9a52a542a5468c9a52a542a3264c1950a13a,0xb566cd1b54a94ab34a8cab142848b566cd1b54a94ab3468c9a52a542,0xb54ad52b14294ab14294aa122542a54a94aa52a542a52a542950a13a,
  0xc162d52b54ad52b346cd1b14294ab34acd1a52a94ab3468c9a52a542,0xc16ad52c162c50b54a94ab142848b56ad52b54a94ab54a94aa52a542,0xc16ad52c162d52c162cd1b14294ab56ad52b54a94ab54a94aa52a542,0xa52e94ba52e543a52e543970e1bb972e543950e13b970e1bb86eddb3,
  0xb54e952b54a94ab54e94ba72e5c3a74e94ba52e543a72e5c3970e1bb,0xb74ed52b54a94ab74e9cba72e5c3a74a94aa52a542a72e5c3970e1bb,0xb54ed53b14e94bb54e94ba72e5c3a74e94ba52e543a72e5c3970e1bb,0xc36ad5ab562952c36acd2b54a94ab76ad52b34a94ab74e9cba72e5c3,
  0xb346cd1b3468c9b3468c9a3264c1a3468c9a3264c1a3264c193060b9,0xc366cd1c366cd1c366cd1b3468c9b366cd1b3468c9b3468c9a3264c1,0xb34ecd2b34e8cbb34a8caa72e5c3a74e94ba52e543a72e5c3970e1bb,0xc36ecd9c366cd1c36acd2b74e9cbb76ecd3b54e94bb74e9cba72e5c3,
  0xc367058c366d52c366cd1b3469cbb366cd1b34694ab3468c9a72e5c3,0xc16b05ac162c52c162c52b14294ab56ad52b54a94ab54a94aa52a542,0xc36f05ac366d52c36ecd3b74e9cbb76ed53b54e94bb74e9cba72e5c3,0xb162c58a142850b142850a122848b162850a142448b142848a122440,
  0xb1468c9b142848b142848a72e5c3a7468c9a72e5c3a3264c1970e1bb,0xb346c50b1429cbb3468c9a72e5c3a3428c9a1225c3a3264c1970e1bb,0xb74ec51b74e9cbb74e9cba72e5c3a74e8cba72e5c3a72e5c3970e1bb,0xb54ecd1b54a94ab34a8caa72e5c3a74e9cba72e5c3a72e5c3970e1bb,
  0xa54a952a54a54aa54a54aa52a542a54a54a952a142a52a542950a13a,0xb56a952b54a94ab56a952b54a94ab56a952a54a54ab54a94aa52a542,0xb56ad5ab162952b562952b14294ab56a952a54a54ab54a94aa52a542,0xb74ecd1b74e9cbb74e9cba72e5c3a74e9cba72e5c3a72e5c3970e1bb,
  0xb34a952a54254ab34a8caa52a542b34a94aa32a542b3468c9a3264c1,0xb162c50b142c50b142c50a122848b162c50b142848b142848a122440,0xb142c50b142848b142c50a122848b142848a122440b142848a122440,0xc162c58b142850c162c50b142848c162c50b142848c162c50b142848,
  0xc182c58c162c50c162c50b142848c182c58b162850c162c50b142848,0xb142c50b142c50b142c50a122848b142c50a122848b142848a122440,0xb162c50b142848b162850b142848b162c50b142848b142848a122440,0xb162c58b142c50b142850a122848b162c50b142848b142848a122440,
  0xc163058b142c50c162c50b142848c163058b142c50c162c50b142848,0xc166cd1c162c50b3628d0b142848b766cd1b74e9cbb3468c9a72e5c3,0xb74edd3b1429cbb1429cba1225c3a74e9cba72e5c3a72e5c3970e1bb,0xc163058c162dd3b346cd1b1429cbb362cd1b1429cbb3468c9a72e5c3,
  0xc16f058c162c50c162c50b142848b76edd3b74e9cbb74e9cba72e5c3,0xc183058c163058c162cd1b142c50c183058c162c50c162c50b142848,0xc16ec58c162c50c16ec53b74e9cbb76ec53b14e84bb74e9cba72e5c3,0xc163058c162c50c162cd1b1428c9b362c50b142848b3468c9a3264c1,
  0xc16f05bb162c53c162c53b1429cbb76ec53b14e84bb74e9cba72e5c3,0xc383060c162c58c382cd8c162c50c383058b362c50c366cd1b3468c9,0xb34ecd3b34e8cbb34e8cba72e5c3a74e9cba72e5c3a72e5c3970e1bb,0xc36ecd9c366cd1c36ecd3b74e9cbb76ecd3b74e9cbb74e9cba72e5c3,
  0xc367058c366dd3c366cd1b3469cbb366cd1b3469cbb3468c9a72e5c3,0xc16f05bc162c53c162c53b1429cbb76edd3b74e9cbb74e9cba72e5c3,0xc387060c367058c382cd8c162c50c387059c166c51c366cd1b3468c9,0xb162c50b142848b142848a122440b162850a142448b142848a122440,
  0xc163058b142c50b142c50a122848b162c50b142848b142848a122440,0xc183058c162c50c162c50b142848c183058c162c50c162c50b142848,0xb366cd8b3628d0b3628d0b142848b366c51b146849b3468c9a3264c1,0xc386cd9c366cd1c382cd8c162c50c386cd9c166c51c366cd1b3468c9,
  0xc183060c162c58c162c58b142c50c183058c162c50c162c50b142848,0xc162c50c162c50b3468c9b142848b1468c9b142848a3264c1a122440,0xb162c50b162850b142848b142848b162850a142448b142848a122440,0xc166c51c162c50c162c50c162c50b3668d1b162850b3468c9b142848,
  0xc367058c162c50c366cd1c162c50b366c51b162850b3468c9b142848,0xb366cd2b3628d0b34a8cab142848b366951a546549b3468c9a3264c1,0xc386cd9c366cd1c36acd2c162c50c386cd9b566951c366cd1b3468c9,0xc38705ac366d52c382cd8c162c50c386d59b566951c366cd1b3468c9,
  0xb162c58b162850b162850b142848b162850a142448b142848a122440,0xb14ec53b1429cbb14284ba1225c3a74e9cba72e5c3a72e5c3970e1bb,0xc163058b142c50c162c50b142848b762dd3b1429cbb74e9cba72e5c3,0xb74edd3b74e9cbb3469cba72e5c3a74e9cba72e5c3a72e5c3970e1bb,
  0xc16f058c162dd3c162cd1b1429cbb76edd3b74e9cbb74e9cba72e5c3,0xc182c58c162c50c182c58c162c50c182c58b162850c162c50b142848,0xb162c50b142848b142848b142848b162c50b142848b142848a122440,0xc162c50b142c50c162c50b142848b142c50a122848b142848a122440,
  0xc162c58b162850c162c50b142848c162c50b142848c162c50b142848,0xc182c58c162c50c162c50c162c50c182c58b162850c162c50b142848,0xd183058c162c50d183058c162c50c162c50b142848c162c50b142848,0xd183058c162c50d183058c162c50c182c58b162850c162c50b142848,
  0xb56ad52b54a94ab54a94ab142848b56ad52b54a94ab54a94aa52a542,0xc162d52b54ad52c162d52b14294ab54ad52a52a94ab54a94aa52a542,0xc16ad52c162d52c162d52b14294ab56ad52b54a94ab54a94aa52a542,0xc162d52b54a94ac162d52b14294ab54a94aa52a542b54a94aa52a542,
  0xc56ad5ab562952c56ad52b54a94ac56ad52b54a94ac56ad52b54a94a,0xb54ad52b54a94ab54a94aa52a542a54a94aa52a542a52a542950a13a,0xc56ad52c56ad52c56ad52b54a94ab56ad52b54a94ab54a94aa52a542,0xb56ad52b562950b54a94ab142848b56a952a54a54ab54a94aa52a542,
  0xc58ad5ac56ad52c56ad52c162c50c58ad5ab56a952c56ad52b54a94a,0xd183058c56ad52d183058c162c50c16ad52b54a94ac162c50b142848,0xd18b05ac56ad52d183058c162c50c58ad5ab56a952c56ad52b54a94a,0xc163058c162dd3c162dd3b1429cbb762dd3b1429cbb74e9cba72e5c3,
  0xc16f058c162dd3c162dd3b1429cbb76edd3b74e9cbb74e9cba72e5c3,0xc163058c162c50c162dd3b1429cbb762c50b142848b74e9cba72e5c3,0xd183060c162c58d183058c162c50c783058c162c50c76edd3b74e9cb,0xc76f058c76edd3c76edd3b74e9cbb76edd3b74e9cbb74e9cba72e5c3,
  0xc16f058c162c50c162c50b142848b76ec53b14e84bb74e9cba72e5c3,0xd18f060d183058d183058c162c50c78f05bc16ec53c76edd3b74e9cb,0xd183058d183058d183058c162c50c183058c162c50c162c50b142848,0xc163058c163058b346cd1b142c50b362cd1b142c50b3468c9b142848,
  0xc367058c367058c366cd1b346c50b366cd1b346c50b3468c9b142848,0xc162c58b162850c162c50b142848b762c50b142848b74e9cba72e5c3,0xc16ec58c162c50c162c50b74e9cbb76ec53b14e84bb74e9cba72e5c3,0xb74edd3b14e9cbb74e9cba72e5c3a74e9cba72e5c3a72e5c3970e1bb,
  0xc76f05bc162c53c76edd3b74e9cbb76edd3b74e9cbb74e9cba72e5c3,0xc163058c163058c163058b142c50c163058b142c50c162c50b142848,0xc183058c163058c163058b142c50c183058c162c50c162c50b142848,0xc183060b162c58c162c58b142c50c182c58b162850c162c50b142848,
  0xc166cd1c162c50b3628d0b142848c166cd1c162c50b3468c9b142848,0xc162d52b54a94ac162cd1b1428c9b34a94aa52a542b3468c9a3264c1,0xc36f05bc162c53c36ecd3b74e9cbb76edd3b34e9cbb74e9cba72e5c3,0xc162c58c162c50b162850b142848b162c50b142848b142848a122440,
  0xc163058c162c50c162c50b142848c163058b142c50c162c50b142848,0xc166cd1c162c50c162c50c162c50c166cd1c162c50b3468c9b142848,0xc367058c163058c366cd1c162c50b362cd1b142c50b3468c9b142848,0xd183058d183058c162c50c162c50c183058c162c50c162c50b142848,
  0xd183058d183058c366cd1c162c50c183058c162c50c162c50b142848,0xc16f05bc16ec53c16ec53b74e9cbb76ec53b14e84bb74e9cba72e5c3,0xc383060c182c58c382cd8c162c50c383058b362c50c366cd1b3468c9,0xc76f058c76edd3c366cd1b74e9cbb766cd1b74e9cbb3468c9a72e5c3,
  0xc16f058c16ec53c162c50b74e9cbb76ec53b14e84bb74e9cba72e5c3,0xd187059d183058d183058c76edd3c386cd9c16ec53c366cd1b74e9cb,0xc76f1dbc76edd3c76edd3b74e9cbb76edd3b74e9cbb74e9cba72e5c3,0xd187460d183058d1870d9c366cd1c383058c162c50c366cd1b3468c9,
  0xd183460d183058d183058c162c50c183058c162c50c162c50b142848,0xd187460d183058d1870d9c76edd3c387059c16ec53c366cd1b74e9cb,0xb54a952b54a94aa54a54aa52a542a54a94aa52a542a52a542950a13a,0xb56ad52b54a94ab56a952b54a94ab56ad52b54a94ab54a94aa52a542,
  0xc16ad5ac162d52b562952b14294ab56ad52b54a94ab54a94aa52a542,0xc56b15ac162d52c56ad52b54a94ac56b15ab54ad52c56ad52b54a94a,0xc56ad52c56ad52c366cd1b54a94ab566cd1b54a94ab3468c9a52a542,0xc5870d9c56ad52c36acd2c162c50c5870d9c56ad52c366cd1b54a94a,
  0xc56b15ac162d52c162d52b14294ab56ad52b54a94ab54a94aa52a542,0xd18315ac56b15ac3670d9c162d52c36b0d9b54ad52c366cd1b54a94a,0xd18b15ad183058c56ad52c162c50c58b15ac56ad52c56ad52b54a94a,0xd18b15ad18315ad1830d9c162d52c58b15ac56ad52c56ad52b54a94a,
  0xb54ed53b54e94bb54e94ba72e5c3a74e94ba52e543a72e5c3970e1bb,0xc56ed5ac56ad52c56ed53b74e9cbb76ed53b54e94bb74e9cba72e5c3,0xc76f15ac56ad52c76edd3b74e9cbb76ad52b54a94ab74e9cba72e5c3,0xc56f15bc16ed53c56ed53b74e9cbb76ed53b54e94bb74e9cba72e5c3,
  0xd18b162c582d5ad18b0dac56ad52c78b15ac36ad52c76edd3b74e9cb,0xc3670d9c366cd1c366cd1b3468c9b366cd1b3468c9b3468c9a3264c1,0xd1870d9d1870d9d1870d9c366cd1c3870d9c366cd1c366cd1b3468c9,0xc36f0dac36ecd3c36acd2b74e9cbb76ed53b54e94bb74e9cba72e5c3,
  0xd18f0e1d1870d9d18b0dac76edd3c78f0dbc56ed53c76edd3b74e9cb,0xd187460d18715ad1870d9c366dd3c3870d9c366d52c366cd1b74e9cb,0xd18b462d18305ad18305ac162d52c58b15ac56ad52c56ad52b54a94a,0xd18f462d18715ad18f0dbc76edd3c78f15bc56ed53c76edd3b74e9cb,
  0xb56ad5ab56a952b56a952b54a94ab56a952a54a54ab54a94aa52a542,0xc58ad5ac56ad52c58ad5ac56ad52c58ad5ab56a952c56ad52b54a94a,0xc58b162c182d5ac582d5ac162d52c58ad5ab56a952c56ad52b54a94a,0xc36ad5ab562952c36acd2b54a94ac36ad52b34a94ac366cd1b3468c9,
  0xc163058c162c50c163058b142c50c162c50b142848c162c50b142848,0xd183060c162c58d183058c162c50d183058c162c50d183058c162c50,0xd1a3060d183058d183058c162c50d1a3060c182c58d183058c162c50,0xc166cd1c162c50c162c50b74e9cbb766cd1b74e9cbb3468c9a72e5c3,
  0xc367058c162dd3c366cd1b74e9cbb362cd1b1429cbb3468c9a72e5c3,0xc76f059c76edd3c76edd3b74e9cbb76ecd3b74e9cbb74e9cba72e5c3,0xc183058c162c50c182c58c162c50c183058c162c50c162c50b142848,0xc183060c163058c162c58b142c50c183058c162c50c162c50b142848,
  0xd183460c163058d183058c162c50d183460c163058d183058c162c50,0xd1870d9d183058c382cd8c162c50c7870d9c76edd3c366cd1b74e9cb,0xc76f1dbc162dd3c162dd3b1429cbb76edd3b74e9cbb74e9cba72e5c3,0xd183460d1831dbc3670d9c162dd3c3830d9c162dd3c366cd1b74e9cb,
  0xd18f460d183058d183058c162c50c78f1dbc76edd3c76edd3b74e9cb,0xd1a3460d183460d1830d9c163058d1a3460d183058d183058c162c50,0xd18f060d183058d18f05bc76edd3c78f05bc16ec53c76edd3b74e9cb,0xd183460d183058d1830d9c162cd1c383058c162c50c366cd1b3468c9,
  0xd18f463c18305bd18305bc162dd3c78f05bc16ec53c76edd3b74e9cb,0xd1a3468d183060d1a30e0d183058d1a3460c383058d1870d9c366cd1,0xc76f0d9c76edd3c76edd3b74e9cbb76edd3b74e9cbb74e9cba72e5c3,0xc36f0dbc36ecd3c36ecd3b74e9cbb76edd3b74e9cbb74e9cba72e5c3,
  0xd18f0e1d1870d9d18f0dbc76edd3c78f0dbc76edd3c76edd3b74e9cb,0xd187460d1871dbd1870d9c366dd3c3870d9c366dd3c366cd1b74e9cb,0xd18f463d18305bd18305bc162dd3c78f1dbc76edd3c76edd3b74e9cb,0xd1a3468d187460d1a30e0d183058d1a3461d187059d1870d9c366cd1,
  0xc183058c162c50c162c50b142848c182c58b162850c162c50b142848,0xd183460c163058c163058b142c50c183058c162c50c162c50b142848,0xd1a3460d183058d183058c162c50d1a3460d183058d183058c162c50,0xc3870e0c382cd8c382cd8c162c50c387059c166c51c366cd1b3468c9,
  0xd1a30e1d1870d9d1a30e0d183058d1a30e1d187059d1870d9c366cd1,0xd1a3468d183060d183060c163058d1a3460d183058d183058c162c50,0xd183058d183058c366cd1c162c50c166cd1c162c50b3468c9b142848,0xc183058c182c58c162c50c162c50c182c58b162850c162c50b142848,
  0xd187059d183058d183058d183058c386cd9c182c58c366cd1c162c50,0xd187460d183058d1870d9d183058c387059c182c58c366cd1c162c50,0xc3870dac382cd8c36acd2c162c50c386d59b566951c366cd1b3468c9,0xd1a30e1d1870d9d18b0dad183058d1a30e1c586d59d1870d9c366cd1,
  0xd1a3462d18715ad1a30e0d183058d1a3161c586d59d1870d9c366cd1,0xc16f05bc162dd3c162c53b1429cbb76edd3b74e9cbb74e9cba72e5c3,0xd183460c163058d183058c162c50c7831dbc162dd3c76edd3b74e9cb,0xc76f1dbc76edd3c366dd3b74e9cbb76edd3b74e9cbb74e9cba72e5c3,
  0xd18f460d1831dbd1830d9c162dd3c78f1dbc76edd3c76edd3b74e9cb,0xc183060c182c58c182c58c162c50c182c58b162850c162c50b142848,0xd1a3060d183058d1a3060d183058d1a3060c182c58d183058c162c50,0xd187460d187460d1870d9c367058c3870d9c367058c366cd1c162c50,
  0xd18315ac56ad52d1830d9c162cd1c36ad52b54a94ac366cd1b3468c9,0xd18b162c582d5ad18b0dac56ad52d18b15ac36ad52d1870d9c366cd1,0xd187460d18715ad1870d9c367058c3870d9c366d52c366cd1c162c50,0xd183460d183460c3670d9c163058c3830d9c163058c366cd1c162c50,
  0xd1a3468c183060d183060c163058d1a3060c182c58d183058c162c50,0xd1870d9d183058c382cd8c162c50d1870d9d183058c366cd1c162c50,0xb74ed52b54a9cbb3469cba72e5c3a74a9cba52a5c3a72e5c3970e1bb,0xc56ad5ab562952c56ad52b54a94ab76ad52b54a94ab74e9cba72e5c3,
  0xc56f0d9c56ad52c36acd2b74e9cbb76edd3b74e9cbb74e9cba72e5c3,0xc76f15ac56add3c366dd3b74e9cbb76add3b54a9cbb74e9cba72e5c3,0xc183058c162c50c162c50c162c50c183058c162c50c162c50b142848,0xd183058c163058d183058c162c50c163058b142c50c162c50b142848,
  0xd183060c182c58d183058c162c50d183058c162c50d183058c162c50,0xd1a3060d183058d183058d183058d1a3060c182c58d183058c162c50,0xd1a3460d183058d1a3460d183058d183058c162c50d183058c162c50,0xd1a3460d183058d1a3460d183058d1a3060c182c58d183058c162c50,
  0xc58b15ac56ad52c56ad52c162c50c58b15ac56ad52c56ad52b54a94a,0xd18315ac56b15ad18315ac162d52c56b15ab54ad52c56ad52b54a94a,0xd18b15ad18315ad18315ac162d52c58b15ac56ad52c56ad52b54a94a,0xd18315ac56ad52d18315ac162d52c56ad52b54a94ac56ad52b54a94a,
  0xd18b162c582d5ad18b15ac56ad52d18b15ac56ad52d18b15ac56ad52,0xc56b15ac56ad52c56ad52b54a94ab56ad52b54a94ab54a94aa52a542,0xd18b15ad18b15ad18b15ac56ad52c58b15ac56ad52c56ad52b54a94a,0xc58b15ac582d58c56ad52c162c50c58ad5ab56a952c56ad52b54a94a,
  0xd1a3162d18b15ad18b15ad183058d1a3162c58ad5ad18b15ac56ad52,0xd1a3460d18b15ad1a3460d183058d18b15ac56ad52d183058c162c50,0xd1a3462d18b15ad1a3460d183058d1a3162c58ad5ad18b15ac56ad52,0xd183460d183460d183460c163058d183460c163058d183058c162c50,
  0xd1a3460d183460d183460c163058d1a3460d183058d183058c162c50,0xd183460d183058d1831dbc162dd3c783058c162c50c76edd3b74e9cb,0xd1a3468d183060d1a3460d183058d1a3460d183058d18f1dbc76edd3,0xd1a3460d1a3460d1a3460d183058d1a3460d183058d183058c162c50,
  0xd18f460d183058d183058c162c50c78f05bc16ec53c76edd3b74e9cb,0xd1a3468d1a3460d1a3460d183058d1a3463d18f05bd18f1dbc76edd3,0xd183060c182c58d183058c162c50c783058c162c50c76edd3b74e9cb,0xd18f060d183058d183058c76edd3c78f05bc16ec53c76edd3b74e9cb,
  0xd18b162c582d5ad18b15ac56ad52c78b15ac56ad52c76edd3b74e9cb,0xd183060d183058c182c58c162c50c183058c162c50c162c50b142848,0xd183460d183058d183058c162c50d183460c163058d183058c162c50,0xd1870d9d183058d183058d183058d1870d9d183058c366cd1c162c50,
  0xd187460d183460d1870d9d183058c3830d9c163058c366cd1c162c50,0xd1a3460d1a3460d183058d183058d1a3460d183058d183058c162c50,0xd1a3460d1a3460d1870d9d183058d1a3460d183058d183058c162c50,0xd18f463d18f05bd18f05bc76edd3c78f05bc16ec53c76edd3b74e9cb,
  0xd1a3468d1a3060d1a30e0d183058d1a3460c383058d1870d9c366cd1,0xd18f460d18f1dbd1870d9c76edd3c7870d9c76edd3c366cd1b74e9cb,0xd18f460d18f05bd183058c76edd3c78f05bc16ec53c76edd3b74e9cb,0xd1a3461d1a3460d1a3460d18f1dbd1a30e1d18f05bd1870d9c76edd3,
  0xd18f463d18f1dbd18f1dbc76edd3c78f1dbc76edd3c76edd3b74e9cb,0xd1a3468d1a3460d1a3461d1870d9d1a3460d183058d1870d9c366cd1,0xd1a3468d1a3460d1a3460d183058d1a3460d183058d183058c162c50,0xd1a3468d1a3460d1a3461d18f1dbd1a3461d18f05bd1870d9c76edd3,
  0xc56ad5ac56ad52b56a952b54a94ab56ad52b54a94ab54a94aa52a542,0xc58b15ac56ad52c58ad5ac56ad52c58b15ac56ad52c56ad52b54a94a,0xd18b162d18315ac582d5ac162d52c58b15ac56ad52c56ad52b54a94a,0xd18b462d18315ad18b15ac56ad52d18b462c56b15ad18b15ac56ad52,
  0xd18b15ad18b15ad1870d9c56ad52c5870d9c56ad52c366cd1b54a94a,0xd1a3461d18b15ad18b0dad183058d1a3461d18b15ad1870d9c56ad52,0xd18b462d18315ad18315ac162d52c58b15ac56ad52c56ad52b54a94a,0xd1a3462d18b462d187461d18315ad18b461c56b15ad1870d9c56ad52,
  0xd1a3462d1a3460d18b15ad183058d1a3462d18b15ad18b15ac56ad52,0xd1a3462d1a3462d1a3461d18315ad1a3462d18b15ad18b15ac56ad52,0xc56f15bc56ed53c56ed53b74e9cbb76ed53b54e94bb74e9cba72e5c3,0xd18f162d18b15ad18f15bc76edd3c78f15bc56ed53c76edd3b74e9cb,
  0xd18f462d18b15ad18f1dbc76edd3c78b15ac56ad52c76edd3b74e9cb,0xd18f463d18f15bd18f15bc76edd3c78f15bc56ed53c76edd3b74e9cb,0xd1a3468d1a3162d1a3462d18b15ad1a3462d18b15ad18f1dbc76edd3,0xd187461d1870d9d1870d9c366cd1c3870d9c366cd1c366cd1b3468c9,
  0xd1a3461d1a3461d1a3461d1870d9d1a3461d1870d9d1870d9c366cd1,0xd18f462d18f0dbd18b0dac76edd3c78f15bc56ed53c76edd3b74e9cb,0xd1a3468d1a3461d1a3462d18f1dbd1a3463d18f15bd18f1dbc76edd3,0xd1a3468d1a3462d1a3461d1871dbd1a3461d18715ad1870d9c76edd3,
  0xd1a3468d1a3462d1a3462d18315ad1a3462d18b15ad18b15ac56ad52,0xd1a3468d1a3462d1a3463d18f1dbd1a3463d18f15bd18f1dbc76edd3,0xc58b162c58ad5ac58ad5ac56ad52c58ad5ab56a952c56ad52b54a94a,0xd1a3162d18b15ad1a3162d18b15ad1a3162c58ad5ad18b15ac56ad52,
  0xd1a3468d1a3162d1a3162d18315ad1a3162c58ad5ad18b15ac56ad52,0xd183460d1831dbd1831dbc162dd3c7831dbc162dd3c76edd3b74e9cb,0xd183460d183058d183460c163058d183058c162c50d183058c162c50,0xd1a3468d183060d1a3460d183058d1a3460d183058d1a3460d183058,
  0xd18f460d18f1dbd18f1dbc76edd3c78f1dbc76edd3c76edd3b74e9cb,0xd1a3468d1a3460d1a3460d183058d1a3468d1a3060d1a3460d183058,0xd1870d9d183058d183058c76edd3c7870d9c76edd3c366cd1b74e9cb,0xd187460d1831dbd1870d9c76edd3c3830d9c162dd3c366cd1b74e9cb,
  0xd18f461d18f1dbd18f1dbc76edd3c78f0dbc76edd3c76edd3b74e9cb,0xd1a3460d183058d1a3060d183058d1a3460d183058d183058c162c50,0xd1a3468d183460d183060c163058d1a3460d183058d183058c162c50,0xd1a3468d183460d1a3460d183058d1a3468d183460d1a3460d183058,
  0xd1a3461d1a3460d1a30e0d183058d1a3461d18f1dbd1870d9c76edd3,0xd18f463d1831dbd1831dbc162dd3c78f1dbc76edd3c76edd3b74e9cb,0xd1a3468d1a3463d187461d1831dbd1a3461d1831dbd1870d9c76edd3,0xd1a3468d1a3460d1a3460d183058d1a3463d18f1dbd18f1dbc76edd3,
  0xd1a3468d1a3468d1a3461d183460d1a3468d1a3460d1a3460d183058,0xd1a3468d1a3460d1a3463d18f1dbd1a3463d18f05bd18f1dbc76edd3,0xd1a3468d1a3460d1a3461d1830d9d1a3460d183058d1870d9c366cd1,0xd1a3468d1a3463d1a3463d1831dbd1a3463d18f05bd18f1dbc76edd3,
  0xd1a3468d1a3468d1a3468d1a3460d1a3468d1a3460d1a3461d1870d9,0xd18f461d18f1dbd18f1dbc76edd3c78f1dbc76edd3c76edd3b74e9cb,0xd18f463d18f0dbd18f0dbc76edd3c78f1dbc76edd3c76edd3b74e9cb,0xd1a3468d1a3461d1a3463d18f1dbd1a3463d18f1dbd18f1dbc76edd3,
  0xd1a3468d1a3463d1a3461d1871dbd1a3461d1871dbd1870d9c76edd3,0xd1a3468d1a3463d1a3463d1831dbd1a3463d18f1dbd18f1dbc76edd3,0xd1a3468d1a3468d1a3468d1a3460d1a3468d1a3461d1a3461d1870d9,0xd1a3460d183058d183058c162c50d1a3060c182c58d183058c162c50,
  0xd1a3468d183460d183460c163058d1a3460d183058d183058c162c50,0xd1a3468d1a3460d1a3460d183058d1a3468d1a3460d1a3460d183058,0xd1a3468d1a30e0d1a30e0d183058d1a3461d187059d1870d9c366cd1,0xd1a3468d1a3461d1a3468d1a3460d1a3468d1a3461d1a3461d1870d9,
  0xd1a3468d1a3468d1a3468d183460d1a3468d1a3460d1a3460d183058,0xd1a3468d1a3060d1a3060d183058d1a3060c182c58d183058c162c50,0xd1a3460d1a3460d1870d9d183058d1870d9d183058c366cd1c162c50,0xd1a3460d1a3060d183058d183058d1a3060c182c58d183058c162c50,
  0xd1a3461d1a3460d1a3460d1a3460d1a30e1d1a3060d1870d9d183058,0xd1a3468d1a3460d1a3461d1a3460d1a3461d1a3060d1870d9d183058,0xd1a3462d18b15ad1a3461d1830d9d18b15ac56ad52d1870d9c366cd1,0xd1a3468d1a3162d1a3462d18b15ad1a3462d18b15ad1a3461d1870d9,
  0xd1a3462d1a30e0d18b0dad183058d1a3161c586d59d1870d9c366cd1,0xd1a3468d1a3461d1a3462d1a3460d1a3468d1a3161d1a3461d1870d9,0xd1a3468d1a3462d1a3461d187460d1a3461d18715ad1870d9d183058,0xd1a3468d1a3462d1a3468d1a3460d1a3468d1a3161d1a3461d1870d9,
  0xd1a3468d1a3468d187461d183460d1a3461d183460d1870d9d183058,0xd1a3468d1a3460d1a3468d1a3460d1a3468d1a3060d1a3460d183058,0xd1a3468d1a3468d1a3468d183460d1a3468d1a3060d1a3460d183058,0xd1a3468d1a3468d1a3461d187460d1a3461d187460d1870d9d183058,
  0xd1a3461d1a3460d1a30e0d183058d1a3461d1a3460d1870d9d183058,0xd18f460d1831dbd1831dbc162dd3c78f1dbc76edd3c76edd3b74e9cb,0xc76f1dbc16edd3c76edd3b74e9cbb76edd3b74e9cbb74e9cba72e5c3,0xd18f463d18305bd18f1dbc76edd3c78f1dbc76edd3c76edd3b74e9cb,
  0xd18f463d18305bd18f0dbc76edd3c78f1dbc36edd3c76edd3b74e9cb,0xd18f461d18b15ad18b0dac76edd3c78f1dbc76edd3c76edd3b74e9cb,0xd1a3460d183058d183058d183058d1a3460d183058d183058c162c50,0xd1a3460d183460d1a3460d183058d183460c163058d183058c162c50,
  0xd1a3468d1a3060d1a3460d183058d1a3460d183058d1a3460d183058,0xd1a3468d1a3460d1a3460d1a3460d1a3468d1a3060d1a3460d183058,0xd1a3468d1a3460d1a3468d1a3460d1a3460d183058d1a3460d183058,0xd1a3462d18b15ad18b15ad183058d1a3462d18b15ad18b15ac56ad52,
  0xd1a3462d18b462d1a3462d18315ad18b462c56b15ad18b15ac56ad52,0xd1a3462d1a3462d1a3462d18315ad1a3462d18b15ad18b15ac56ad52,0xd1a3462d18b15ad1a3462d18315ad18b15ac56ad52d18b15ac56ad52,0xd1a3468d1a3162d1a3462d18b15ad1a3462d18b15ad1a3462d18b15a,
  0xd18b462d18b15ad18b15ac56ad52c58b15ac56ad52c56ad52b54a94a,0xd1a3462d1a3462d1a3462d18b15ad1a3462d18b15ad18b15ac56ad52,0xd1a3462d1a3160d18b15ad183058d1a3162c58ad5ad18b15ac56ad52,0xd1a3468d1a3462d1a3462d1a3460d1a3468d1a3162d1a3462d18b15a,
  0xd1a3468d1a3462d1a3468d1a3460d1a3462d18b15ad1a3460d183058,0xd1a3468d1a3462d1a3468d1a3460d1a3468d1a3162d1a3462d18b15a,0xd1a3468d1a3468d1a3468d183460d1a3468d183460d1a3460d183058,0xd1a3468d1a3460d1a3463d1831dbd1a3460d183058d18f1dbc76edd3,
  0xd1a3468d1a3468d1a3468d1a3460d1a3468d1a3460d1a3463d18f1db,0xd1a3468d1a3468d1a3468d1a3460d1a3468d1a3460d1a3460d183058,0xd1a3468d1a3468d1a3468d1a3460d1a3468d1a3463d1a3463d18f1db,0xd1a3468d1a3060d1a3460d183058d1a3460d183058d18f1dbc76edd3,
  0xd1a3468d1a3460d1a3460d18f1dbd1a3463d18f05bd18f1dbc76edd3,0xd1a3468d1a3460d1a3060d183058d1a3460d183058d183058c162c50,0xd1a3468d1a3460d1a3460d183058d1a3468d183460d1a3460d183058,0xd1a3461d1a3460d1a3460d1a3460d1a3461d1a3460d1870d9d183058,
  0xd1a3468d1a3468d1a3461d1a3460d1a3461d183460d1870d9d183058,0xd1a3468d1a3468d1a3460d1a3460d1a3468d1a3460d1a3460d183058,0xd1a3468d1a3468d1a3461d1a3460d1a3468d1a3460d1a3460d183058,0xd1a3468d1a3463d1a3463d18f1dbd1a3463d18f05bd18f1dbc76edd3,
  0xd1a3468d1a3463d1a3461d18f1dbd1a3461d18f1dbd1870d9c76edd3,0xd1a3468d1a3463d1a3460d18f1dbd1a3463d18f05bd18f1dbc76edd3,0xd1a3468d1a3468d1a3468d1a3463d1a3468d1a3463d1a3461d18f1db,0xd1a3468d1a3463d1a3463d18f1dbd1a3463d18f1dbd18f1dbc76edd3,
  0xd1a3468d1a3468d1a3468d1a3461d1a3468d1a3460d1a3461d1870d9,0xd18b162d18b15ac58ad5ac56ad52c58b15ac56ad52c56ad52b54a94a,0xd1a3462d18b15ad1a3162d18b15ad1a3462d18b15ad18b15ac56ad52,0xd1a3468d1a3462d1a3162d18315ad1a3462d18b15ad18b15ac56ad52,
  0xd1a3468d1a3462d1a3462d18b15ad1a3468d18b462d1a3462d18b15a,0xd1a3462d1a3462d1a3461d18b15ad1a3461d18b15ad1870d9c56ad52,0xd1a3468d1a3462d1a3462d1a3460d1a3468d1a3462d1a3461d18b15a,0xd1a3468d1a3468d1a3468d1a3462d1a3468d18b462d1a3461d18b15a,
  0xd1a3468d1a3468d1a3462d1a3460d1a3468d1a3462d1a3462d18b15a,0xd1a3468d1a3468d1a3468d1a3462d1a3468d1a3462d1a3462d18b15a,0xd1a3468d1a3462d1a3463d18f1dbd1a3462d18b15ad18f1dbc76edd3,0xd1a3468d1a3463d1a3463d18f1dbd1a3463d18f15bd18f1dbc76edd3,
  0xd1a3468d1a3468d1a3468d1a3462d1a3468d1a3462d1a3463d18f1db,0xd1a3468d1a3461d1a3461d1870d9d1a3461d1870d9d1870d9c366cd1,0xd1a3468d1a3468d1a3468d1a3461d1a3468d1a3461d1a3461d1870d9,0xd1a3468d1a3463d1a3462d18f1dbd1a3463d18f15bd18f1dbc76edd3,
  0xd1a3468d1a3468d1a3468d1a3463d1a3468d1a3463d1a3463d18f1db,0xd1a3468d1a3468d1a3468d1a3463d1a3468d1a3462d1a3461d18f1db,0xd1a3468d1a3162d1a3162d18b15ad1a3162c58ad5ad18b15ac56ad52,0xd1a3468d1a3462d1a3468d1a3462d1a3468d1a3162d1a3462d18b15a,
  0xd1a3468d1a3468d1a3468d1a3462d1a3468d1a3162d1a3462d18b15a,0xd18f463d1831dbd18305bc162dd3c78f1dbc76edd3c76edd3b74e9cb,0xd1a3468d183460d1a3460d183058d1a3463d1831dbd18f1dbc76edd3,0xd18f463d18f1dbd1871dbc76edd3c78f1dbc76edd3c76edd3b74e9cb,
  0xd1a3468d1a3463d1a3461d1831dbd1a3463d18f1dbd18f1dbc76edd3,0xd18f462d18b1dbd1871dbc76edd3c78b1dbc56add3c76edd3b74e9cb,0xd1a3468d1a3463d1a3463d1831dbd1a3463d1831dbd18f1dbc76edd3,0xd1a3468d1a3460d1a3468d183460d1a3460d183058d1a3460d183058,
  0xd1a3468d1a3468d1a3468d1a3460d1a3468d1a3460d1a3468d1a3460,0xd1a3468d1a3468d1a3468d1a3460d1a3468d1a3468d1a3468d1a3460,0xd1a3468d1a3468d1a3461d1a3460d1a3461d1a3460d1870d9d183058,0xd1a3468d1a3468d1a3460d1a3460d1a3468d1a3060d1a3460d183058,
  0xd1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3461d1a3460,0xd1a3468d1a3468d1a3462d1a3460d1a3468d1a3161d1a3461d1870d9,0xd1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3461,0xd1a3468d1a3468d1a3468d1a3460d1a3468d1a3060d1a3460d183058,
  0xd1a3468d1a3462d1a3468d1a3461d1a3462d18b15ad1a3461d1870d9,0xd1a3468d1a3468d1a3468d1a3462d1a3468d1a3462d1a3468d1a3461,0xd1a3468d1a3468d1a3468d1a3468d1a3468d1a3462d1a3461d1a3460,0xd1a3461d1a3460d1a3460d18f1dbd1a3461d18f1dbd1870d9c76edd3,
  0xd1a3468d1a3463d1a3461d18f1dbd1a3461d1831dbd1870d9c76edd3,0xd1a3468d1a3462d1a3462d18f1dbd1a3463d18f1dbd18f1dbc76edd3,0xd1a3468d1a3460d1a3460d1a3460d1a3468d1a3460d1a3460d183058,0xd1a3468d1a3468d1a3468d1a3460d1a3468d183460d1a3460d183058,
  0xd1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3460,0xd1a3468d1a3468d1a3468d1a3468d1a3468d1a3460d1a3468d1a3460,0xd1a3468d1a3462d1a3462d1a3460d1a3468d1a3462d1a3462d18b15a,0xd1a3468d1a3468d1a3468d1a3462d1a3468d18b462d1a3462d18b15a,
  0xd1a3468d1a3462d1a3468d1a3462d1a3462d18b15ad1a3462d18b15a,0xd1a3468d1a3468d1a3468d1a3462d1a3468d1a3462d1a3468d1a3462,0xd1a3468d1a3462d1a3462d18b15ad1a3462d18b15ad18b15ac56ad52,0xd1a3468d1a3468d1a3462d1a3460d1a3468d1a3162d1a3462d18b15a,
  0xd1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3462,0xd1a3468d1a3468d1a3468d1a3468d1a3468d1a3462d1a3468d1a3460,0x70c9c3070c182870c182860a142064c992a64a952264a9522548911a,0x80e9db380e1c3080e1c3070c182874e9d3274c992a74c992a64a9522,
  0x80ea03880e1c3080e1c3070c182874e9d3274c992a74c992a64a9522,0x80ea03880e1c3080e1c3070c182874e9c3270c982a74c992a64a9522,0x910a03b9102038910203880e1c30850a03a80e9c3284e9d3274c992a,0x91060b991020388301cb880e1c3085060b984e9d3282e5cb174c992a,
  0x910a4409102038910203880e1c30850a13a84e9d3284e9d3274c992a,0x84e9db384e9d3284e9d3274c992a74e9d3274c992a74c992a64a9522,0x80e9e3a80e9c3278e9a3274c992a74e9c3270c982a74c992a64a9522,0x890a03b88f1e348909e3a84e9d32850a03a80e9c3284e9d3274c992a,
  0x91021bb88f203891020b980e1cb182f203878d1c3082e5cb172c58a9,0x910a242810203a8901e3a80e1d32850a03a80e9c3284e9d3274c992a,0x9312443910203c93120bc88f1e34931244082f203893060b982e5cb1,0x910a442910203a910203a80e1d32850a13a84e9d3284e9d3274c992a,
  0x9326443930644093220c091020389326441910603993060b982e5cb1,0x82e5db380e1c3082e5cb172c58a972e1c3070c182872c58a962a54a1,0x80ea03a80e9c3280e9c3274c992a74e9c3270c982a74c992a64a9522,0x830203b8101c388301cb880e1c30830203872e1c3082e5cb172c58a9,
  0x93061bb910203893060b982e5cb1830203880e1c3082e5cb172c58a9,0x91021bb910203891020b980e1cb1830203880e1c3082e5cb172c58a9,0x910a442810203a910203a80e1d32850a03a80e9c3284e9d3274c992a,0x9322443910204093220c091020389322440830203893060b982e5cb1,
  0x910a1bb9102038910203880e1c30850a13a84e9d3284e9d3274c992a,0x910a4409102038910203880e1c30850a03a80e9c3284e9d3274c992a,0xa12a443a122440a1224409102038952a442910a03a950a13a84e9d32,0x910a442910a03a910a03a84e9d32850a03a80e9c3284e9d3274c992a,
  0x9322443912204093220c091020389322440830203893060b982e5cb1,0xa3265c3a122440a3264c193060b99322440910203893060b982e5cb1,0x84e9e3a84e9d3278e9a3274c992a74e9d3274c992a74c992a64a9522,0x890a1bb88f1e348909e3a84e9d32850a13a84e9d3284e9d3274c992a,
  0x91021bb88f213a910213a80e1d3284f213a78d1d3284e9d3274c992a,0x910a242910213a8901e3a80e1d32850a13a84e9d3284e9d3274c992a,0x99125c3910223c991223c88f1e34951254288f213a950a13a84e9d32,0x950a1bb950a13a93060b984e9d3285060b984e9d3282e5cb174c992a,
  0x910a24091020388901e3880e1c30850a13a84e9d3284e9d3274c992a,0x99264c1991223c93220c0910203895264c1950a13a93060b984e9d32,0xa1225c3991254293064c1910213a93124c188f213a93060b984e9d32,0xa12a648a12244099222409102038952a542950a13a950a13a84e9d32,
  0xa12a848a122542a1224c1910213a952a542950a13a950a13a84e9d32,0x950a1bb950a13a950a13a84e9d32850a13a84e9d3284e9d3274c992a,0x910a242910a03a8909e3a84e9d32850a03a80e9c3284e9d3274c992a,0x992a443991223c992a242950a13a952a442910a03a950a13a84e9d32,
  0xa1225c39912440a1224c191020b9931244088f203893060b982e5cb1,0xa12a64a91224429922242910213a952a442910a03a950a13a84e9d32,0xa33284ba122444a3324c4991223ca3328489312440a3264c193060b9,0xa3265c3a326542a3264c1930613a93264c1930613a93060b984e9d32,
  0xa34684ba326848a3424c8a122440a346849a126441a3264c193060b9,0x74c9c3074c992a72c58a964a952264c58a964a952262a54a1548911a,0x80e5cb180e1c3080e1c3074c992a74e5cb174c992a72c58a964a9522,0x82e603880e1d3282e5cb174c992a72e1cb170c192a72c58a964a9522,
  0x84ea03884e9d3282e5cb174c992a74e5cb174c992a72c58a964a9522,0x91060399102038910203884e9d328305cb980e9c3282e5cb174c992a,0x9306440910203893060b984e9d32830603980e9c3282e5cb174c992a,0x9102440910213a82e60b980e1d3283020b980e1d3282e5cb174c992a,
  0x9306440930613a93060b982e5d3283060b982e5d3282e5cb174c992a,0x80e9e3880e1c3078e1a3070c182874e9d3274c992a74c992a64a9522,0x890a1bb88f1e348901e3880e1c30850a13a84e9d3284e9d3274c992a,0x9112440910223c910223c80e1e34911244088f2038910203880e1c30,
  0x910a24091020388901e3880e1c30850a03a80e9c3284e9d3274c992a,0x992a443991223c99222409102038952a442910a03a950a13a84e9d32,0xa1224409912440a1224409102038911244088f2038910203880e1c30,0xa132448a122440a1224409102038a1324489112040a1224409102038,
  0x91060b99102038910203884e9d3285060b984e9d3282e5cb174c992a,0x9306440910213a93060b984e9d3283020b980e1d3282e5cb174c992a,0x950a440950a13a93060b984e9d3285060b984e9d3282e5cb174c992a,0xa126441a122440a122440950a13a93260c1910a03a93060b984e9d32,
  0xa326848a122440a3264c1950a13a9326441910a03a93060b984e9d32,0xa132848a122644a1224c1910223ca1328489912440a1224409102038,0x950a4c1950a13a950a13a84e9d32850a13a84e9d3284e9d3274c992a,0xa32a4c9a3264c1a32a4c2950a13a952a4c2950a13a950a13a84e9d32,
  0xa326848a326542a3264c1930613a93264c1930613a93060b984e9d32,0xa1264c1a12244093220c0910203895264c1950a13a93060b984e9d32,0xa122848a12254293064c1910213a93224c1910213a93060b984e9d32,0xa1225c3a122440a1224c191020b99322440910203893060b982e5cb1,
  0xa12a84a9122442a122442910213a952a442910a03a950a13a84e9d32,0xa34284ba122448a3424c8a122440a3428489322440a3264c193060b9,0x992a5c3991223c99222409102038952a542950a13a950a13a84e9d32,0xa1225c39912542a122542910213a951254288f213a950a13a84e9d32,
  0xa132848a122644a122644910223ca1328489912440a1224409102038,0xa52a5c3a52a542a52a542950a13a952a542950a13a950a13a84e9d32,0xa12a648a12244099222409102038952a442910a03a950a13a84e9d32,0xa94a84ba932644a942648a122440a54a84aa12a442a52a542950a13a,
  0xb142848a932848b142848a122440a1328489912440a1224409102038,0xb152850b142848b142848a122440b152850a132448b142848a122440,0x950a440950a13a950a13a84e9d32850a13a84e9d3284e9d3274c992a,0xa12a848a122440a1224409102038952a542950a13a950a13a84e9d32,
  0xa122848a122542a122542910213a9522542910213a950a13a84e9d32,0x70c9c3270c982a70c982a64a952264c982a60a942264a9522548911a,0x80e9c3380e1c3080e9c3274c992a74e9c3270c982a74c992a64a9522,0x910203b8101c38910203880e1c30850203880e1c3084e9d3274c992a,
  0x80ea03880e9c3280e1c3074c992a74e9c3270c982a74c992a64a9522,0x910a03b9102038910203884e9d32850a03a80e9c3284e9d3274c992a,0x910a03b9102038910a03a84e9d32850a03a80e9c3284e9d3274c992a,0xa1224439102040a122440910203895224409102038950a13a84e9d32,
  0x910a440910a03a910203884e9d32850a03a80e9c3284e9d3274c992a,0x930a4c2930a0ba930a0ba84e9d32850a13a84e9d3284e9d3274c992a,0xa32a4c3a3264c1a32a4c2950a13a952a4c2950a13a950a13a84e9d32,0x93061bb88f203893060b982e5cb182f203878d1c3082e5cb172c58a9,
  0x9312443911203c93120bc88f1e34931244082f203893060b982e5cb1,0x910a240910a03a8901e3884e9d32850a03a80e9c3284e9d3274c992a,0x9926441991223c9922240950a13a93260c1910a03a93060b984e9d32,0xa3265c39912440a3264c193060b9931244088f203893060b982e5cb1,
  0xa122648a1224409922240910203891224409102038910203880e1c30,0xa1224439122040a122440910203895224409102038950a13a84e9d32,0xa12a443a122440a122440950a13a952a442910a03a950a13a84e9d32,0xa12a5c3a122440a1224409102038952a542950a13a950a13a84e9d32,
  0xa12a443a122440a12a442950a13a952a442910a03a950a13a84e9d32,0xb14284ba122448b142848a122440a542848a122440a52a542950a13a,0xa12a848a122440a1224409102038952a442910a03a950a13a84e9d32,0xb14a84bb142848b142848a122440a54a84aa12a442a52a542950a13a,
  0xa12a64aa12a442992a242950a13a952a442910a03a950a13a84e9d32,0xa33284ba132444a3324c4991223ca3328489312440a3264c193060b9,0xa52a5c3a52a542a3264c1950a13a95264c1950a13a93060b984e9d32,0xa12a648a12a4429922240950a13a952a442910a03a950a13a84e9d32,
  0xa946849a932644a942648a52a542a3464c9a12a442a3264c1950a13a,0xb3469cba932848b3468c9a3264c1a3328489912440a3264c193060b9,0xb142a50b142848a942648a122440a142848a122440a1224409102038,0xb346c50b142848b3468c9a52a542a346849a12a442a3264c1950a13a,
  0x950a242950a13a8909e3a84e9d32850a13a84e9d3284e9d3274c992a,0x992a5c3991223c992a242950a13a952a542950a13a950a13a84e9d32,0xa12a64aa1225429922242910213a952a542950a13a950a13a84e9d32,0xa9329cba122644a932644991223ca53294a9912542a52a542950a13a,
  0xa9468c9a932644a3424c8a122440a5468c9a52a542a3264c1950a13a,0xb1429cba93294aa3268c9a122542a3328c99912542a3264c1950a13a,0xb14aa50b142848a942648a122440a54a94aa52a542a52a542950a13a,0xb14ac50b14294ab1428c9a122542a54a94aa52a542a52a542950a13a,
  0xb1429cba932848b1428c9a1224c1a3328489912440a3264c193060b9,0xa52a94aa12a542a52a542950a13a952a542950a13a950a13a84e9d32,0xb34a9cbb14284ab34a8caa52a542a54a94aa32a542a52a542950a13a,0xa32a8caa32a4c2a32a4c2950a13a952a542950a13a950a13a84e9d32,
  0xb34a8cbb3468c9b34a8caa52a542a54a8caa52a542a52a542950a13a,0xb3469cbb34694ab3468c9a326542a3468c9a326542a3264c1950a13a,0xb34ac52b34694ab34a8caa52a542a54a94aa52a542a52a542950a13a,0xa1264c1a122440a122440950a13a95264c1950a13a93060b984e9d32,
  0xa326848a122542a3264c1950a13a93224c1910213a93060b984e9d32,0xa12a84aa12a442a12a442950a13a952a442910a03a950a13a84e9d32,0xa34284ba142448a3424c8a122440a3428489322440a3264c193060b9,0xa52a848a52a542a3264c1950a13a95264c1950a13a93060b984e9d32,
  0xa12a848a12a442a122440950a13a952a442910a03a950a13a84e9d32,0xa52a849a52a542a52a542950a13a952a4c2950a13a950a13a84e9d32,0xb152c50b142a4cb1428c9a122644b152c50a932848b142848a122440,0xa94a84ba932644a94a64aa52a542a54a84aa12a442a52a542950a13a,
  0xb14aa52a14284aa94264aa122542a54a84aa12a442a52a542950a13a,0xb352c53b14284cb3528cca932644b352c50a332848b3468c9a3264c1,0xa52a8c9a52a542a52a542950a13a952a542950a13a950a13a84e9d32,0xb346c50b34694ab3468c9a326542a3468c9a326542a3264c1950a13a,
  0xb366c53b346c50b3628d0b142848b366c51b146849b3468c9a3264c1,0xb1468c9b142848a3424c8a122440a5468c9a52a542a3264c1950a13a,0xb142c50b14294aa3268c9a122542a3428c9a122542a3264c1950a13a,0xb146849b142848b142848a52a542a3464c9a12a442a3264c1950a13a,
  0x74c9d3270c192a70c192a60a152264c992a64a952264a9522548911a,0x80e1db380e1d3280e1d3270c192a74e1d3270c192a74c992a64a9522,0x80ea03a80e1d3280e1c3270c192a74e9d3274c992a74c992a64a9522,0x91021bb80e2038910203880e1c30850213a80e1d3284e9d3274c992a,
  0x91021bb910213a910213a80e1d32850213a80e1d3284e9d3274c992a,0x91021bb9102038910213a80e1d32850203880e1c3084e9d3274c992a,0x910a442910213a910203a80e1d32850a13a84e9d3284e9d3274c992a,0xa1225c39102440a12244091020389522542910213a950a13a84e9d32,
  0xa1225c3a12254293064c1910213a93224c1910213a93060b984e9d32,0xa1225c3a122542a122542910213a9522542910213a950a13a84e9d32,0xa12a848a122542a122542910213a952a542950a13a950a13a84e9d32,0xa1225c3a122440a122542910213a95224409102038950a13a84e9d32,
  0xb3469cbb142848b3468c9a3264c1a342848a122440a3264c193060b9,0x84ea03a84e9d3280e9c3274c992a74e9d3274c992a74c992a64a9522,0x910a1bb9102038910a03a84e9d32850a13a84e9d3284e9d3274c992a,0x950a442950a13a910a03a84e9d32850a13a84e9d3284e9d3274c992a,
  0xa12a5c3a122440a12a442950a13a952a542950a13a950a13a84e9d32,0xa12a84aa122542a122442910213a952a542950a13a950a13a84e9d32,0xb1429cba122848b142848a122440a54294aa122542a52a542950a13a,0xa52a8c9a52a542a32a4c2950a13a952a542950a13a950a13a84e9d32,
  0xb34ac52b14284ab34a8caa52a542a54a94aa32a542a52a542950a13a,0xb34a8d1b3468c9b34a8caa52a542a54a8caa52a542a52a542950a13a,0xa52a94aa52a542a326542950a13a952a542950a13a950a13a84e9d32,0xb14ac50b142848b142848a122440a54a94aa52a542a52a542950a13a,
  0xb1429cbb142848b1428c9a1224c1a342848a122440a3264c193060b9,0xb14ac52a14284ab14284aa122542a54a84aa12a442a52a542950a13a,0xb362c53b142850b3628d0b142848b362c50a342848b3468c9a3264c1,0xa94a9cba932644a942648a122440a54a94aa52a542a52a542950a13a,
  0xb1429cba93294ab14294aa122542a53294a9912542a52a542950a13a,0xb14ac50b14294ab14294aa122542a54a94aa52a542a52a542950a13a,0xb14a84bb142848b14a84aa52a542a54a84aa12a442a52a542950a13a,0xb1429cbb142848b14294aa122542a542848a122440a52a542950a13a,
  0xc162c53b142850c162c50b142848b562c50b142848b54a94aa52a542,0xb54a9cbb54a94ab54a94aa52a542a54a94aa52a542a52a542950a13a,0xb14aa50b142848a942648a122440a54a84aa12a442a52a542950a13a,0xb96ac53b952a4cb962a50b142848b56ac52b14a84ab54a94aa52a542,
  0xc162c50b952c50c162c50b142848b152c50a932848b142848a122440,0xc16ac53c162c50c162c50b142848b56ac52b14a84ab54a94aa52a542,0xa52a848a52a542a52a542950a13a952a542950a13a950a13a84e9d32,0xb1429cbb14294ab14294aa122542a54294aa122542a52a542950a13a,
  0xb1429cbb14294aa3268c9a122542a3428c9a122542a3264c1950a13a,0xb14284ba142448b142848a122440a542848a122440a52a542950a13a,0xb14a84bb142848b142848a52a542a54a84aa12a442a52a542950a13a,0xb14a9cbb142848b142848a122440a54a94aa52a542a52a542950a13a,
  0xb54a9cbb14284ab54a94aa52a542a54a94aa52a542a52a542950a13a,0xb14ac50b142848b142848a122440a54a84aa12a442a52a542950a13a,0xb14aa52b14a84aa94a64aa52a542a54a84aa12a442a52a542950a13a,0xb352c53b15284cb3528cca932644b352c50a332848b3468c9a3264c1,
  0xb54a9cbb54a94ab3468c9a52a542a5468c9a52a542a3264c1950a13a,0xb14aa50b14a84aa942648a52a542a54a84aa12a442a52a542950a13a,0xb966c51b952a4cb962a50b54a94ab3668d1b14a84ab3468c9a52a542,0xc366dd3b952c50c366cd1b3468c9b352c50a932848b3468c9a3264c1,
  0xc162e58c162c50b962a50b142848b162c50b142848b142848a122440,0xc367058c162c50c366cd1b54a94ab366c51b14a84ab3468c9a52a542,0xa52a64aa52a542992a242950a13a952a542950a13a950a13a84e9d32,0xa94a9cba932644a94a64aa52a542a54a94aa52a542a52a542950a13a,
  0xb14aa52b14294aa94264aa122542a54a94aa52a542a52a542950a13a,0xb952dd3b142a4cb952a4ca932644b552d52a93294ab54a94aa52a542,0xb966cd1b952a4cb3628d0b142848b566cd1b54a94ab3468c9a52a542,0xc162dd3b952d52b346cd1b14294ab352cd1a93294ab3468c9a52a542,
  0xc16ae58c162c50b962a50b142848b56ad52b54a94ab54a94aa52a542,0xc16b058c162d52c162cd1b14294ab56ad52b54a94ab54a94aa52a542,0xb54ad52b14a94ab54a94aa52a542a54a94aa52a542a52a542950a13a,0xc36add3c162c52c36acd2b54a94ab56ad52b34a94ab54a94aa52a542,
  0xb34acd2b34a8cab34a8caa52a542a54a94aa52a542a52a542950a13a,0xc36acd3c366cd1c36acd2b54a94ab56acd2b54a94ab54a94aa52a542,0xc366dd3c366d52c366cd1b34694ab366cd1b34694ab3468c9a52a542,0xc36b05ac366d52c36acd2b54a94ab56ad52b54a94ab54a94aa52a542,
  0xb1468c9b142848b142848a52a542a5468c9a52a542a3264c1950a13a,0xb346c50b14294ab3468c9a52a542a3428c9a122542a3264c1950a13a,0xb14ac52b14a84ab14a84aa52a542a54a84aa12a442a52a542950a13a,0xb362c53b162850b3628d0b142848b362c50a342848b3468c9a3264c1,
  0xb54ac50b54a94ab3468c9a52a542a5468c9a52a542a3264c1950a13a,0xb14ac50b14a84ab142848a52a542a54a84aa12a442a52a542950a13a,0xb54ac51b54a94ab54a94aa52a542a54a8caa52a542a52a542950a13a,0xa52a84aa52a542a12a442950a13a952a542950a13a950a13a84e9d32,
  0xb14a9cbb142848b14a84aa52a542a54a94aa52a542a52a542950a13a,0xb14ac52b14294ab14284aa122542a54a94aa52a542a52a542950a13a,0xc162dd3b142c50c162c50b142848b562d52b14294ab54a94aa52a542,0xb54acd1b54a94ab34a8caa52a542a54a94aa52a542a52a542950a13a,
  0xb96ac53b952a4cb96aa52b54a94ab56ac52b14a84ab54a94aa52a542,0xc16ae5ab162c52b962a52b14294ab56ac52b14a84ab54a94aa52a542,0xc36b05ac162c52c36acd2b54a94ab56ad52b34a94ab54a94aa52a542,0xb54acd1b54a94ab54a94aa52a542a54a94aa52a542a52a542950a13a,
  0xc367058c366d52c366cd1b34694ab366cd1b34694ab3468c9a52a542,0xc166c51c162c50c162c50b54a94ab3668d1b14a84ab3468c9a52a542,0xc166cd1c162c50b3628d0b142848b566cd1b54a94ab3468c9a52a542,0xc162dd3c162d52b346cd1b14294ab362cd1b14294ab3468c9a52a542,
  0xc16b058c162c50c162c50b142848b56ad52b54a94ab54a94aa52a542,0x84e9db384e9d3282e5cb174c992a74e5cb174c992a72c58a964a9522,0x86ee03886eddb380e1c3076cd9ab76eddb376cd9ab76cd9ab66ad5a3,0x93061bb910213a93060b984e9d3283020b980e1d3282e5cb174c992a,
  0x970e440970e1bb910203886eddb3870e1bb86eddb386eddb376cd9ab,0xa3265c3a122542a3264c1950a13a93224c1910213a93060b984e9d32,0xa72e848a72e5c3a122440970e1bb972e5c3970e1bb970e1bb86eddb3,0xb3469cbb142848b3468c9a52a542a346849a12a442a3264c1950a13a,
  0xb152c50b142a4cb142a4ca122644b152c50a932848b142848a122440,0xc172c58c162c50c162c50b142848c172c58b152850c162c50b142848,0xb14284ba142448b142848a122440a742848a122440a72e5c3970e1bb,0xb14e9cbb142848b142848a122440a74e9cba72e5c3a72e5c3970e1bb,
  0xb3469cbb14294ab3468c9a52a542a3428c9a122542a3264c1950a13a,0xb74ec50b74e9cbb142848a72e5c3a74e9cba72e5c3a72e5c3970e1bb,0xb54a9cbb54a94ab54a94aa52a542a54a8caa52a542a52a542950a13a,0xc366dd3c162c50c366cd1b3468c9b362c50b142848b3468c9a3264c1,
  0xc366dd3c162c50c366cd1b54a94ab366c51b14a84ab3468c9a52a542,0xc173058c162e54c162cd1b142a4cc173058b952c50c162c50b142848,0xc162dd3b952c50c162cd1b1428c9b352c50a932848b3468c9a3264c1,0xc37305bc162c54c372cd4b952a4cc373058b352c50c366cd1b3468c9,
  0xc38705bc367058c382cd8c162c50c387059c166c51c366cd1b3468c9,0xa72e5c3a72e5c3a3264c1970e1bb97264c1970e1bb93060b986eddb3,0xb3469cbb1429cbb3468c9a72e5c3a3428c9a1225c3a3264c1970e1bb,0xb54a9cbb54a94ab34a8caa52a542a54a94aa52a542a52a542950a13a,
  0xc16add3c162d52c162cd1b14294ab56ad52b54a94ab54a94aa52a542,0xb54a9cbb54a94ab34694aa52a542a54a94aa52a542a52a542950a13a,0xc162dd3c162c50c162cd1b1428c9b362c50b142848b3468c9a3264c1,0xc16b05ab162c52c162c52b14294ab56ac52b14a84ab54a94aa52a542,
  0xc38305bc162c58c382cd8c162c50c383058b362c50c366cd1b3468c9,0xb96add3b952a4cb962a50b142848b56ad52b54a94ab54a94aa52a542,0xc162dd3b952d52c162d52b14294ab552d52a93294ab54a94aa52a542,0xc16b058c162d52c162d52b14294ab56ad52b54a94ab54a94aa52a542,
  0xc16ac53c162c50c16ac52b54a94ab56ac52b14a84ab54a94aa52a542,0xc162dd3c162c50c162d52b14294ab562c50b142848b54a94aa52a542,0xd18305bc162c58d183058c162c50c583058c162c50c56ad52b54a94a,0xc56add3c56ad52c56ad52b54a94ab56ad52b54a94ab54a94aa52a542,
  0xc16ae58c162c50b962a50b142848b56ac52b14a84ab54a94aa52a542,0xc98b05bc972e54c982e58c162c50c58b05ac16ac52c56ad52b54a94a,0xd183058c973058d183058c162c50c173058b952c50c162c50b142848,0xd18b05bd183058d183058c162c50c58b05ac16ac52c56ad52b54a94a,
  0xc16add3c162c50c162c50b142848b56ad52b54a94ab54a94aa52a542,0xc162dd3c162d52c162d52b14294ab562d52b14294ab54a94aa52a542,0xb142c50b142848b14294aa122542a542848a122440a52a542950a13a,0xc162c58b142850c162c50b142848b562c50b142848b54a94aa52a542,
  0xc162c53b162850c162c50b142848b562c50b142848b54a94aa52a542,0xc16ac53c162c50c162c50b54a94ab56ac52b14a84ab54a94aa52a542,0xc56add3c162c52c56ad52b54a94ab56ad52b54a94ab54a94aa52a542,0xc16b058c162c50c162c50b142848b56ac52b14a84ab54a94aa52a542,
  0xc162c53b162850c162c50b142848b762c50b142848b74e9cba72e5c3,0xc16edd3c162c50c162c50b142848b76edd3b74e9cbb74e9cba72e5c3,0xb14e84bb142848b14e84ba72e5c3a74e84ba12e443a72e5c3970e1bb,0xc162c53b142850c162c50b142848b762c50b142848b74e9cba72e5c3,
  0xc16ec53c162c50c162c50b142848b76ec53b14e84bb74e9cba72e5c3,0xb74e9cbb74e9cbb74e9cba72e5c3a74e9cba72e5c3a72e5c3970e1bb,0xc16ec53c162c50c16ec53b74e9cbb76ec53b14e84bb74e9cba72e5c3,0xc36ecd3c366cd1c36ecd3b74e9cbb76ecd3b74e9cbb74e9cba72e5c3,
  0xb1429cbb1429cbb1429cba1225c3a7429cba1225c3a72e5c3970e1bb,0xc162dd3b142c50c162c50b142848b762dd3b1429cbb74e9cba72e5c3,0xb74e9cbb74e9cbb3468c9a72e5c3a7468c9a72e5c3a3264c1970e1bb,0xb142c50b14294ab14294aa122542a54294aa122542a52a542950a13a,
  0xc163058c162d52b346cd1b14294ab362cd1b14294ab3468c9a52a542,0xb54ad52b54a94ab34694aa52a542a54a94aa52a542a52a542950a13a,0xc16ae5ac16ac52b96aa52b54a94ab56ac52b14a84ab54a94aa52a542,0xc37305bc172c54c372cd4b952a4cc373058b352c50c366cd1b3468c9,
  0xc56add3c56ad52c366cd1b54a94ab566cd1b54a94ab3468c9a52a542,0xc16ae58c16ac52b962a50b54a94ab56ac52b14a84ab54a94aa52a542,0xc987059c972e54c982e58c56ad52c386cd9c16ac52c366cd1b54a94a,0xd3871dbc973058d3870d9c366cd1c373058b952c50c366cd1b3468c9,
  0xd183260d183058c982e58c162c50c183058c162c50c162c50b142848,0xd387460d183058d3870d9c56ad52c387059c16ac52c366cd1b54a94a,0xb54aa52b54a94aa94a64aa52a542a54a94aa52a542a52a542950a13a,0xb96add3b952a4cb96aa52b54a94ab56ad52b54a94ab54a94aa52a542,
  0xc16ae5ac162d52b962a52b14294ab56ad52b54a94ab54a94aa52a542,0xc9731dbc162e54c972e54b952a4cc57315ab952d52c56ad52b54a94a,0xc9870d9c972e54c382cd8c162c50c5870d9c56ad52c366cd1b54a94a,0xd1831dbc97315ac3670d9c162d52c3730d9b952d52c366cd1b54a94a,
  0xd18b260d183058c982e58c162c50c58b15ac56ad52c56ad52b54a94a,0xd18b460d18315ad1830d9c162d52c58b15ac56ad52c56ad52b54a94a,0xc56b15ac16ad52c56ad52b54a94ab56ad52b54a94ab54a94aa52a542,0xd38b1dbd18305ad38b0dac56ad52c58b15ac36ad52c56ad52b54a94a,
  0xd3870d9d3870d9d3870d9c366cd1c3870d9c366cd1c366cd1b3468c9,0xc36b0dac36acd2c36acd2b54a94ab56ad52b54a94ab54a94aa52a542,0xd38b0dbd3870d9d38b0dac56ad52c58b0dac56ad52c56ad52b54a94a,0xd3871dbd38715ad3870d9c366d52c3870d9c366d52c366cd1b54a94a,
  0xd38b462d38715ad38b0dac56ad52c58b15ac56ad52c56ad52b54a94a,0xc16b05ac16ac52c16ac52b54a94ab56ac52b14a84ab54a94aa52a542,0xc38305bc182c58c382cd8c162c50c383058b362c50c366cd1b3468c9,0xc56b058c56ad52c366cd1b54a94ab566cd1b54a94ab3468c9a52a542,
  0xc16b058c16ac52c162c50b54a94ab56ac52b14a84ab54a94aa52a542,0xd187059d183058d183058c56ad52c386cd9c16ac52c366cd1b54a94a,0xd387460d183058d3870d9c366cd1c383058c162c50c366cd1b3468c9,0xb54ac52b54a94ab14a84aa52a542a54a94aa52a542a52a542950a13a,
  0xc16add3c162c50c16ac52b54a94ab56ad52b54a94ab54a94aa52a542,0xc16b05ac162d52c162c52b14294ab56ad52b54a94ab54a94aa52a542,0xd1831dbc163058d183058c162c50c58315ac162d52c56ad52b54a94a,0xd1870d9d183058c382cd8c162c50c5870d9c56ad52c366cd1b54a94a,
  0xd1831dbd18315ac3670d9c162d52c3830d9c162d52c366cd1b54a94a,0xd18b460d183058d183058c162c50c58b15ac56ad52c56ad52b54a94a,0xc98b05bc972e54c98ae5ac56ad52c58b05ac16ac52c56ad52b54a94a,0xd18b262c18305ac982e5ac162d52c58b05ac16ac52c56ad52b54a94a,
  0xd38b462d18305ad38b0dac56ad52c58b15ac36ad52c56ad52b54a94a,0xd387460d38715ad3870d9c366d52c3870d9c366d52c366cd1b54a94a,0xc173058c162e54c162e54b142a4cc173058b952c50c162c50b142848,0xd193060d183058d183058c162c50d193060c172c58d183058c162c50,
  0xc166cd1c162c50c162c50b54a94ab566cd1b54a94ab3468c9a52a542,0xc366dd3c162d52c366cd1b54a94ab362cd1b14294ab3468c9a52a542,0xc76f058c76edd3c162c50b74e9cbb76edd3b74e9cbb74e9cba72e5c3,0xc56add3c56ad52c56ad52b54a94ab56acd2b54a94ab54a94aa52a542,
  0xd3871dbd183058d3870d9c366cd1c383058c162c50c366cd1b3468c9,0xd3871dbd183058d3870d9c56ad52c387059c16ac52c366cd1b54a94a,0xd193460d18325cd1830d9c162e54d193460c973058d183058c162c50,0xd1831dbc973058d1830d9c162cd1c373058b952c50c366cd1b3468c9,
  0xd393463d18305cd3930dcc972e54d393460c373058d3870d9c366cd1,0xd3a7463d387460d3a30e0d183058d3a7461d187059d3870d9c366cd1,0xc366dd3c162dd3c366cd1b74e9cbb362cd1b1429cbb3468c9a72e5c3,0xd3a70e1d3870d9d3a30e0d183058d3a70e1d187059d3870d9c366cd1,
  0xd387460d183058d3870d9d183058c387059c182c58c366cd1c162c50,0xc56add3c56ad52c366d52b54a94ab56ad52b54a94ab54a94aa52a542,0xd18b1dbd18315ad1830d9c162d52c58b15ac56ad52c56ad52b54a94a,0xd1831dbd183058d1830d9c162cd1c383058c162c50c366cd1b3468c9,
  0xd18b462c18305ad18305ac162d52c58b05ac16ac52c56ad52b54a94a,0xd3a3463d183060d3a30e0d183058d3a3460c383058d3870d9c366cd1,0xd387460d387460d3870d9c367058c3870d9c367058c366cd1c162c50,0xd18b05bd183058d18b05ac56ad52c58b05ac16ac52c56ad52b54a94a,
  0xd18305bc162c58d183058c162c50c783058c162c50c76edd3b74e9cb,0xd18f05bd183058d183058c162c50c78f05bc16ec53c76edd3b74e9cb,0xc76edd3c76edd3c76edd3b74e9cbb76edd3b74e9cbb74e9cba72e5c3,0xd18f05bd183058d18f05bc76edd3c78f05bc16ec53c76edd3b74e9cb,
  0xd38f0dbd3870d9d38f0dbc76edd3c78f0dbc76edd3c76edd3b74e9cb,0xc162dd3c162dd3c162dd3b1429cbb762dd3b1429cbb74e9cba72e5c3,0xd1831dbc163058d183058c162c50c7831dbc162dd3c76edd3b74e9cb,0xc76edd3c76edd3c366cd1b74e9cbb766cd1b74e9cbb3468c9a72e5c3,
  0xc36acd9c366cd1c36acd2b54a94ab56acd2b54a94ab54a94aa52a542,0xb54ac50b54a94ab54a94aa52a542a54a94aa52a542a52a542950a13a,0xc367058c162d52c366cd1b54a94ab362cd1b14294ab3468c9a52a542,0xc56b059c56ad52c56ad52b54a94ab56acd2b54a94ab54a94aa52a542,
  0xc56b0d9c56ad52c36acd2b54a94ab56ad52b54a94ab54a94aa52a542,0xc56b0d9c56ad52c56ad52b54a94ab56ad52b54a94ab54a94aa52a542,0xc56add3c56ad52c36acd2b54a94ab56ad52b54a94ab54a94aa52a542,0xe1a3460d183058e1a3460d183058d183058c162c50d183058c162c50,
  0xe1a3460d183058e1a3460d183058d1a3060c182c58d183058c162c50,0xc98b1dbc972e54c982e58c162c50c58b15ac56ad52c56ad52b54a94a,0xd1831dbc97315ad18315ac162d52c57315ab952d52c56ad52b54a94a,0xd18b460d18315ad18315ac162d52c58b15ac56ad52c56ad52b54a94a,
  0xd1831dbd183058d18315ac162d52c583058c162c50c56ad52b54a94a,0xe1a3463d183060e1a3460d183058d5a3460d183058d58b15ac56ad52,0xd58b1dbd58b15ad58b15ac56ad52c58b15ac56ad52c56ad52b54a94a,0xd18b260d183058c982e58c162c50c58b05ac16ac52c56ad52b54a94a,
  0xd9ab463d99325cd9a3260d183058d5ab462d18b05ad58b15ac56ad52,0xe1a3460d993460e1a3460d183058d193460c973058d183058c162c50,0xe1ab463e1a3460e1a3460d183058d5ab462d18b05ad58b15ac56ad52,0xd18b1dbd183058d183058c162c50c58b15ac56ad52c56ad52b54a94a,
  0xd1831dbd18315ad18315ac162d52c58315ac162d52c56ad52b54a94a,0xe1a3460e1a3460e1a3460d183058d1a3460d183058d183058c162c50,0xd18b460d183058d183058c162c50c58b05ac16ac52c56ad52b54a94a,0xd18f1dbd183058d183058c162c50c78f1dbc76edd3c76edd3b74e9cb,
  0xc163058c162d52c162d52b14294ab562d52b14294ab54a94aa52a542,0xd183460d18315ac3670d9c162d52c3830d9c162d52c366cd1b54a94a,0xd3a7468d387460d3a30e0d183058d3a7461d187059d3870d9c366cd1,0xc56b15ac56ad52c366d52b54a94ab56ad52b54a94ab54a94aa52a542,
  0xd18305bc182c58d183058c162c50c583058c162c50c56ad52b54a94a,0xd18b05bd183058d183058c56ad52c58b05ac16ac52c56ad52b54a94a,0xd58b1dbd18305ad58b15ac56ad52c58b15ac56ad52c56ad52b54a94a,0xd387460d183460d3870d9d183058c3830d9c163058c366cd1c162c50,
  0xe1a3460e1a3460d183058d183058d1a3460d183058d183058c162c50,0xe1a3460e1a3460d3870d9d183058d1a3460d183058d183058c162c50,0xd18b262d18b05ac98ae5ac56ad52c58b05ac16ac52c56ad52b54a94a,0xd393463d19305cd3930dcc972e54d393460c373058d3870d9c366cd1,
  0xd58b1dbd58b15ad3870d9c56ad52c5870d9c56ad52c366cd1b54a94a,0xd18b260d18b05ac982e58c56ad52c58b05ac16ac52c56ad52b54a94a,0xd9a7461d99325cd9a3260d58b15ad3a70e1d18b05ad3870d9c56ad52,0xd58b562d58b15ad58b15ac56ad52c58b15ac56ad52c56ad52b54a94a,
  0xe1a75e3d993460e1a74e1d3870d9d393460c973058d3870d9c366cd1,0xe1a3668e1a3460d9a3260d183058d1a3460d183058d183058c162c50,0xe1a7868e1a3460e1a74e1d58b15ad3a7461d18b05ad3870d9c56ad52,0xc56ae5ac56ad52b96aa52b54a94ab56ad52b54a94ab54a94aa52a542,
  0xc98b1dbc972e54c98ae5ac56ad52c58b15ac56ad52c56ad52b54a94a,0xd18b262d18315ac982e5ac162d52c58b15ac56ad52c56ad52b54a94a,0xd9935e3d18325cd99325cc972e54d593562c97315ad58b15ac56ad52,0xd9a74e1d99325cd3a30e0d183058d5a74e1d58b15ad3870d9c56ad52,
  0xd58b562d18315ad18315ac162d52c58b15ac56ad52c56ad52b54a94a,0xe1a35e3d993562d3874e1d18315ad3934e1c97315ad3870d9c56ad52,0xe1ab668e1a3460d9a3260d183058d5ab562d58b15ad58b15ac56ad52,0xe1ab868e1a3562e1a34e1d18315ad5ab562d58b15ad58b15ac56ad52,
  0xd58b562d18b15ad58b15ac56ad52c58b15ac56ad52c56ad52b54a94a,0xe1ab5e3e1a3462e1ab4e2d58b15ad5ab562d38b15ad58b15ac56ad52,0xd3874e1d3870d9d3870d9c366cd1c3870d9c366cd1c366cd1b3468c9,0xe1a74e1e1a74e1e1a74e1d3870d9d3a74e1d3870d9d3870d9c366cd1,
  0xd38b4e2d38b0dad38b0dac56ad52c58b15ac56ad52c56ad52b54a94a,0xe1ab4e3e1a74e1e1ab4e2d58b15ad5ab4e2d58b15ad58b15ac56ad52,0xe1a75e3e1a7562e1a74e1d38715ad3a74e1d38715ad3870d9c56ad52,0xe1ab86ae1a3462e1a3462d18315ad5ab562d58b15ad58b15ac56ad52,
  0xe1ab86ae1a7562e1ab4e2d58b15ad5ab562d58b15ad58b15ac56ad52,0xd3a3468d183060d3a30e0d183058d3a3460c383058d3870d9c366cd1,0xd18b462d18b05ad18b05ac56ad52c58b05ac16ac52c56ad52b54a94a,0xd3a3463d1a3060d3a30e0d183058d3a3460c383058d3870d9c366cd1,
  0xd58b460d58b15ad3870d9c56ad52c5870d9c56ad52c366cd1b54a94a,0xd18b460d18b05ad183058c56ad52c58b05ac16ac52c56ad52b54a94a,0xe1a7461e1a3460e1a3460d58b15ad3a70e1d18b05ad3870d9c56ad52,0xe1a3868e1a3460e1a3460d183058d1a3460d183058d183058c162c50,
  0xe1a7868e1a3460e1a74e1d3870d9d3a3460d183058d3870d9c366cd1,0xc56b05ac56ad52c16ac52b54a94ab56ad52b54a94ab54a94aa52a542,0xd18b1dbd183058d18b05ac56ad52c58b15ac56ad52c56ad52b54a94a,0xd18b462d18315ad18305ac162d52c58b15ac56ad52c56ad52b54a94a,
  0xe1a35e3d183460e1a3460d183058d5a3562d18315ad58b15ac56ad52,0xe1a74e1e1a3460d3a30e0d183058d5a74e1d58b15ad3870d9c56ad52,0xe1a35e3e1a3562d3874e1d18315ad3a34e1d18315ad3870d9c56ad52,0xe1ab868e1a3460e1a3460d183058d5ab562d58b15ad58b15ac56ad52,
  0xd9ab463d99325cd9ab262d58b15ad5ab462d18b05ad58b15ac56ad52,0xe1ab66ad1a3462d9a3262d18315ad5ab462d18b05ad58b15ac56ad52,0xe1ab86ae1a3462e1ab4e2d58b15ad5ab562d38b15ad58b15ac56ad52,0xe1a7868e1a7562e1a74e1d38715ad3a74e1d38715ad3870d9c56ad52,
  0xd193460d18325cd18325cc162e54d193460c973058d183058c162c50,0xe1a3468d183060e1a3460d183058e1a3460d183058e1a3460d183058,0xe1b3468e1a3460e1a3460d183058e1b3468d193060e1a3460d183058,0xd1870d9d183058d183058c56ad52c5870d9c56ad52c366cd1b54a94a,
  0xd3871dbd18315ad3870d9c56ad52c3830d9c162d52c366cd1b54a94a,0xd78f460d78f1dbd183058c76edd3c78f1dbc76edd3c76edd3b74e9cb,0xd58b1dbd58b15ad58b15ac56ad52c58b0dac56ad52c56ad52b54a94a,0xd78f5e3d78f1dbd78f1dbc76edd3c78f1dbc76edd3c76edd3b74e9cb,
  0xe1a75e3e1a3460e1a74e1d3870d9d3a3460d183058d3870d9c366cd1,0xe1a75e3e1a3460e1a74e1d58b15ad3a7461d18b05ad3870d9c56ad52,0xe1a3868d183460e1a3460d183058e1a3868d183460e1a3460d183058,0xe1b3868e1a3664e1a34e1d18325ce1b3868d993460e1a3460d183058,
  0xe1a35e3d993460e1a34e1d1830d9d393460c973058d3870d9c366cd1,0xe1b386be1a3464e1b34e4d99325ce1b3868d393460e1a74e1d3870d9,0xe1c386be1a7868e1c34e8e1a3460e1c3869e1a7461e1a74e1d3870d9,0xe1c3468e1a3460e1a3460d183058e1c3468d1a3060e1a3460d183058,
  0xd3871dbd1831dbd3870d9c76edd3c3830d9c162dd3c366cd1b74e9cb,0xd78f5e3d1831dbd1831dbc162dd3c78f1dbc76edd3c76edd3b74e9cb,0xe1af868e1a3460e1a3460d183058d7af5e3d78f1dbd78f1dbc76edd3,0xe1c3868e1a3868e1a34e1d183460e1c3868e1a3460e1a3460d183058,
  0xd3a74e8d3a30e0d3a30e0d183058d3a7461d187059d3870d9c366cd1,0xe1c34e9e1a74e1e1c34e8e1a3460e1c34e9e1a7461e1a74e1d3870d9,0xe1af86be1a3463e1a3463d1831dbd7af5e3d78f1dbd78f1dbc76edd3,0xa932a4ca932644a932644991223c9932644991223c991223c88f1e34,
  0xb952a4cb952a4cb952a4ca932644a952a4ca932644a932644991223c,0xb152a54b15284ca95264ca932644a95284ca132444a932644991223c,0xb972c54b952a4cb972a54b952a4cb972c54b15284cb952a4ca932644,0xb952e54b142a4cb142a4ca122644a952a4ca932644a932644991223c,
  0xc162e54b952c50c162cd1b1428c9b352c50a932848b3468c9a3264c1,0xc172e5cb162c54b962a54b142a4cb972c54b15284cb952a4ca932644,0xc37305cc162c54c372cd4b952a4cc373058b352c50c366cd1b3468c9,0xb952a54b952a4ca95264ca932644a952a4ca932644a932644991223c,
  0xb972e54b952a4cb972a54b952a4cb972e54b952a4cb952a4ca932644,0xc162e54b952e54c162e54b142a4cb952e54a932a4cb952a4ca932644,0xc172e5cc162e54b962a54b142a4cb972e54b952a4cb952a4ca932644,0xc97325cc162e54c972e54b952a4cc97325cb952e54c972e54b952a4c,
  0xb952e54b952a4cb952a4ca932644a952a4ca932644a932644991223c,0xc972e54c972e54c366cd1b952a4cb966cd1b952a4cb3468c9a932644,0xc172e58c162c50b962a50b142848b972e54b952a4cb952a4ca932644,0xc9870d9c972e54c382cd8c162c50c9870d9c972e54c366cd1b952a4c,
  0xc97325cc162e54c162e54b142a4cb972e54b952a4cb952a4ca932644,0xd18325cc97325cc3670d9c162e54c3730d9b952e54c366cd1b952a4c,0xd193260d183058c982e58c162c50c99325cc972e54c972e54b952a4c,0xc972e54c972e54c972e54b952a4cb972e54b952a4cb952a4ca932644,
  0xc172e5cc172c54b972a54b952a4cb972c54b15284cb952a4ca932644,0xc99305cc972e54c992e5cc972e54c99305cc172c54c972e54b952a4c,0xb152a50b142848a942648a122440a952a4ca932644a932644991223c,0xb972e54b952a4cb962a50b142848b972e54b952a4cb952a4ca932644,
  0xc172e58c162c50b962a50b142848b972c54b15284cb952a4ca932644,0xc99305cc972e54c982e58c162c50c99305cc172c54c972e54b952a4c,0xc16ee58c162c50b962a50b142848b76edd3b74e9cbb74e9cba72e5c3,0xd18f260d183058c982e58c162c50c78f1dbc76edd3c76edd3b74e9cb,
  0xd18325cc973058d1830d9c162cd1c373058b952c50c366cd1b3468c9,0xd193264c18305cc982e5cc162e54c99305cc172c54c972e54b952a4c,0xd393464d18305cd3930dcc972e54d393460c373058d3870d9c366cd1,0xc99325cc972e54c982e58c162c50c99325cc972e54c972e54b952a4c,
  0xd18325cc97325cd18325cc162e54c97325cb952e54c972e54b952a4c,0xc97325cc972e54c972e54b952a4cb972e54b952a4cb952a4ca932644,0xd99325cd99325cd99325cc972e54c99325cc972e54c972e54b952a4c,0xd193260d183058c982e58c162c50c99305cc172c54c972e54b952a4c,
  0xd9b3464d99325cd9a3260d183058d9b3464d19305cd99325cc972e54,0xc366e54b952c50c366cd1b3468c9b352c50a932848b3468c9a3264c1,0xc37305cc172c54c372cd4b952a4cc373058b352c50c366cd1b3468c9,0xc172e58c172c54b962a50b952a4cb972c54b15284cb952a4ca932644,
  0xc987059c972e54c982e58c972e54c386cd9c172c54c366cd1b952a4c,0xd38725cc973058d3870d9c366cd1c373058b952c50c366cd1b3468c9,0xd387460d183058d3870d9c972e54c387059c172c58c366cd1c162c50,0xd18f263d18f05bc98ee5bc76edd3c78f05bc16ec53c76edd3b74e9cb,
  0xd99325cd99325cd3870d9c972e54c9870d9c972e54c366cd1b952a4c,0xd193260d19305cc982e58c972e54c99305cc172c54c972e54b952a4c,0xd9a7461d99325cd9a3260d99325cd3a70e1d19305cd3870d9c972e54,0xd993664d99325cd99325cc972e54c99325cc972e54c972e54b952a4c,
  0xe1a7664d993460e1a74e1d3870d9d393460c973058d3870d9c366cd1,0xe1a7868e1a3460e1a74e1d99325cd3a7461d193060d3870d9d183058,0xc972e5cc972e54b972a54b952a4cb972e54b952a4cb952a4ca932644,0xc99325cc972e54c992e5cc972e54c99325cc972e54c972e54b952a4c,
  0xd193264d18325cc982e5cc162e54c99325cc972e54c972e54b952a4c,0xd993664d18325cd99325cc972e54d993664c97325cd99325cc972e54,0xd9a74e1d99325cd3a30e0d183058d7a74e1d78f1dbd3870d9c76edd3,0xd993664d18325cd18325cc162e54c99325cc972e54c972e54b952a4c,
  0xe1a3664d993664d3874e1d18325cd3934e1c97325cd3870d9c972e54,0xe1af668e1a3460d9a3260d183058d7af5e3d78f1dbd78f1dbc76edd3,0xe1a7868e1a7868e1a74e1d387460d3a74e1d387460d3870d9d183058,0xc98f1dbc972e54c982e58c162c50c78f1dbc76edd3c76edd3b74e9cb,
  0xe1a3463d183060e1a3460d183058d7a3460d183058d78f1dbc76edd3,0xd18f260d183058c982e58c162c50c78f05bc16ec53c76edd3b74e9cb,0xd9af463d99325cd9a3260d183058d7af463d18f05bd78f1dbc76edd3,0xe1af463e1a3460e1a3460d183058d7af463d18f05bd78f1dbc76edd3,
  0xd3a3468d1a3060d3a30e0d183058d3a3460c383058d3870d9c366cd1,0xe1a3460e1a3460d3870d9d183058d1870d9d183058c366cd1c162c50,0xe1a7868e1a3460e1a74e1e1a3460d3a7461d1a3060d3870d9d183058,0xd78f1dbd78f1dbd78f1dbc76edd3c78f1dbc76edd3c76edd3b74e9cb,
  0xd9af463d99325cd9af263d78f1dbd7af463d18f05bd78f1dbc76edd3,0xe1af66bd1a3463d9a3263d1831dbd7af463d18f05bd78f1dbc76edd3,0xd38f4e3d38f0dbd38f0dbc76edd3c78f1dbc76edd3c76edd3b74e9cb,0xe1af4e3e1a74e1e1af4e3d78f1dbd7af4e3d78f1dbd78f1dbc76edd3,
  0xe1a7461e1a3460e1a3460e1a3460d3a70e1d1a3060d3870d9d183058,0xe1a74e1e1a3460d3a30e0d183058d7a74e1d78f1dbd3870d9c76edd3,0xe1a3868d183460d183460c163058d1a3460d183058d183058c162c50,0xe1a3868e1a3868d3874e1d183460d3a34e1d183460d3870d9d183058,
  0xd193264d19305cc992e5cc972e54c99305cc172c54c972e54b952a4c,0xd9b3464d99325cd9b3264d99325cd9b3464d19305cd99325cc972e54,0xc163058c162c50c162d52b14294ab562c50b142848b54a94aa52a542,0xd183060c162c58d183058c162c50c583058c162c50c56ad52b54a94a,
  0xd18b060d183058d183058c162c50c58b05ac16ac52c56ad52b54a94a,0xd18305bc182c58d183058c162c50c783058c162c50c76edd3b74e9cb,0xe1c3468e1a3460e1c3468e1a3460e1c3468d1a3060e1a3460d183058,0xe1a35e3e1a3460e1a34e1d1830d9d3a3460d183058d3870d9c366cd1,
  0xe1ab86ad1a3462e1a3462d18315ad5ab462d18b05ad58b15ac56ad52,0xe1c386be1a3468e1c34e8e1a3460e1c3868d3a3460e1a74e1d3870d9,0xe1ab463e1a3460e1ab462d58b15ad5ab462d18b05ad58b15ac56ad52,0xe1af86bd1a3463e1a3463d1831dbd7af463d18f05bd78f1dbc76edd3,
  0xd38b0e1d3870d9d38b0dac56ad52c58b0dac56ad52c56ad52b54a94a,0xc56b058c56ad52c56ad52b54a94ab56ad52b54a94ab54a94aa52a542,0xd387460d18315ad3870d9c56ad52c3830d9c162d52c366cd1b54a94a,0xd58b461d58b15ad58b15ac56ad52c58b0dac56ad52c56ad52b54a94a,
  0xd58b4e1d58b15ad38b0dac56ad52c58b15ac56ad52c56ad52b54a94a,0xd58b4e1d58b15ad58b15ac56ad52c58b15ac56ad52c56ad52b54a94a,0xd183460d183058d18315ac162d52c583058c162c50c56ad52b54a94a,0xe1a3468d183060e1a3460d183058d5a3460d183058d58b15ac56ad52,
  0xe1ab468e1a3460e1a3460d183058d5ab462d18b05ad58b15ac56ad52,0xe1a3460d183460e1a3460d183058d183460c163058d183058c162c50,0xe1a3468d1a3060e1a3460d183058e1a3460d183058e1a3460d183058,0xe1c3468e1a3460e1a3460e1a3460e1c3468d1a3060e1a3460d183058,
  0xe1c3868e1a3460e1c3868e1a3460e1a3460d183058e1a3460d183058,0xe1c3868e1a3460e1c3868e1a3460e1c3468d1a3060e1a3460d183058,0xd9ab5e3d99325cd9a3260d183058d5ab562d58b15ad58b15ac56ad52,0xe1a35e3d993562e1a3562d18315ad593562c97315ad58b15ac56ad52,
  0xe1ab868e1a3562e1a3562d18315ad5ab562d58b15ad58b15ac56ad52,0xe1a35e3e1a3460e1a3562d18315ad5a3460d183058d58b15ac56ad52,0xe1c386be1a3468e1c3868e1a3460e1c3868e1a3460e1ab562d58b15a,0xe1ab5e3e1ab562e1ab562d58b15ad5ab562d58b15ad58b15ac56ad52,
  0xe1ab668e1a3460d9a3260d183058d5ab462d18b05ad58b15ac56ad52,0xe1c386be1b3664e1c3668e1a3460e1c386ae1ab462e1ab562d58b15a,0xe1c3868e1b3868e1c3868e1a3460e1b3868d993460e1a3460d183058,0xe1c386be1c3868e1c3868e1a3460e1c386ae1ab462e1ab562d58b15a,
  0xe1ab5e3e1a3460e1a3460d183058d5ab562d58b15ad58b15ac56ad52,0xe1a35e3e1a3562e1a3562d18315ad5a3562d18315ad58b15ac56ad52,0xe1af463e1a3460e1af463d78f1dbd7af463d18f05bd78f1dbc76edd3,0xe1c3868e1c3868e1c3868e1a3460e1c3868e1a3460e1a3460d183058,
  0xe1ab868e1a3460e1a3460d183058d5ab462d18b05ad58b15ac56ad52,0xe1af5e3e1a3460e1a3460d183058d7af5e3d78f1dbd78f1dbc76edd3,0xe1a3868e1a3868e1a3868d183460e1a3868d183460e1a3460d183058,0xe1c3868e1a3868e1a3868d183460e1c3868e1a3460e1a3460d183058,
  0xd183460d18315ad18315ac162d52c58315ac162d52c56ad52b54a94a,0xe1a3868e1a3562d3874e1d18315ad3a34e1d18315ad3870d9c56ad52,0xe1c3868e1a3460e1a3460d183058e1c3868e1a3460e1a3460d183058,0xe1c3870e1a3468e1a3468d183460e1c3868e1a3460e1a3460d183058,
  0xe1c3870e1a7868e1c34e8e1a3460e1c3869e1a7461e1a74e1d3870d9,0xe1a74e1e1a3460d3a30e0d183058e1a74e1e1a3460d3870d9d183058,0xe1a3463d1a3060e1a3460d183058d5a3460d183058d58b15ac56ad52,0xe1ab463e1a3460e1a3460d58b15ad5ab462d18b05ad58b15ac56ad52,
  0xe1ab5e3e1a3462e1ab562d58b15ad5ab562d58b15ad58b15ac56ad52,0xe1a3468e1a3460d1a3060d183058d1a3460d183058d183058c162c50,0xe1a3868e1a3460e1a3460d183058e1a3868d183460e1a3460d183058,0xe1a74e1e1a3460e1a3460e1a3460e1a74e1e1a3460d3870d9d183058,
  0xe1a7868e1a3868e1a74e1e1a3460d3a34e1d183460d3870d9d183058,0xe1c3868e1c3868e1a3460e1a3460e1c3868e1a3460e1a3460d183058,0xe1c3868e1c3868e1a74e1e1a3460e1c3868e1a3460e1a3460d183058,0xe1ab66ae1ab462d9ab262d58b15ad5ab462d18b05ad58b15ac56ad52,
  0xe1b386be1b3464e1b34e4d99325ce1b3868d393460e1a74e1d3870d9,0xe1ab5e3e1ab562e1a74e1d58b15ad5a74e1d58b15ad3870d9c56ad52,0xe1ab668e1ab462d9a3260d58b15ad5ab462d18b05ad58b15ac56ad52,0xe1c3869e1b3664e1c3668e1ab562e1c34e9e1ab462e1a74e1d58b15a,
  0xe1ab86ae1ab562e1ab562d58b15ad5ab562d58b15ad58b15ac56ad52,0xe1c386be1b3868e1c3869e1a74e1e1b3868d993460e1a74e1d3870d9,0xe1c3870e1c3868e1c3668e1a3460e1c3868e1a3460e1a3460d183058,0xe1c3870e1c3868e1c3869e1ab562e1c3869e1ab462e1a74e1d58b15a,
  0xd58b262d58b15ac98ae5ac56ad52c58b15ac56ad52c56ad52b54a94a,0xd9ab5e3d99325cd9ab262d58b15ad5ab562d58b15ad58b15ac56ad52,0xe1ab66ae1a3562d9a3262d18315ad5ab562d58b15ad58b15ac56ad52,0xe1b386be1a3664e1b3664d99325ce1b386ad993562e1ab562d58b15a,
  0xe1c3869e1b3664e1c34e8e1a3460e1c3869e1ab562e1a74e1d58b15a,0xe1ab86ae1a3562e1a3562d18315ad5ab562d58b15ad58b15ac56ad52,0xe1c386be1b386ae1a7869e1a3562e1b3869d993562e1a74e1d58b15a,0xe1c3870e1c3868e1c3668e1a3460e1c386ae1ab562e1ab562d58b15a,
  0xe1c3870e1c386ae1c3869e1a3562e1c386ae1ab562e1ab562d58b15a,0xe1c386be1c386ae1c386ae1ab562e1c386ae1ab562e1ab562d58b15a,0xe1a7869e1a74e1e1a74e1d3870d9d3a74e1d3870d9d3870d9c366cd1,0xe1c3869e1c3869e1c3869e1a74e1e1c3869e1a74e1e1a74e1d3870d9,
  0xe1ab86ae1ab4e2e1ab4e2d58b15ad5ab562d58b15ad58b15ac56ad52,0xe1c386be1c3869e1c386ae1ab562e1c386ae1ab562e1ab562d58b15a,0xe1c386be1c386ae1c3869e1a7562e1c3869e1a7562e1a74e1d58b15a,0xe1c3870e1c386ae1c386ae1a3562e1c386ae1ab562e1ab562d58b15a,
  0xe1c3870e1c386ae1c386ae1ab562e1c386ae1ab562e1ab562d58b15a,0xe1a3868e1a3460e1a34e1d1830d9d3a3460d183058d3870d9c366cd1,0xe1c3870d1a3468e1a3468d183460e1c3468d1a3060e1a3460d183058,0xe1c3870e1a3468e1c34e8e1a3460e1c3868d3a3460e1a74e1d3870d9,
  0xe1ab86ae1ab462e1ab462d58b15ad5ab462d18b05ad58b15ac56ad52,0xe1c386be1c3468e1c34e8e1a3460e1c3868d3a3460e1a74e1d3870d9,0xe1ab868e1ab562e1a74e1d58b15ad5a74e1d58b15ad3870d9c56ad52,0xe1ab868e1ab462e1a3460d58b15ad5ab462d18b05ad58b15ac56ad52,
  0xe1c3869e1c3868e1c3868e1ab562e1c34e9e1ab462e1a74e1d58b15a,0xe1c3870e1c3868e1c3868e1a3460e1c3868e1a3460e1a3460d183058,0xe1c3870e1c3868e1c3869e1a74e1e1c3868e1a3460e1a74e1d3870d9,0xd58b462d58b15ad18b05ac56ad52c58b15ac56ad52c56ad52b54a94a,
  0xe1ab5e3e1a3460e1ab462d58b15ad5ab562d58b15ad58b15ac56ad52,0xe1ab86ae1a3562e1a3462d18315ad5ab562d58b15ad58b15ac56ad52,0xe1c386be1a3868e1c3868e1a3460e1c386ae1a3562e1ab562d58b15a,0xe1c3869e1c3868e1c34e8e1a3460e1c3869e1ab562e1a74e1d58b15a,
  0xe1c386be1c386ae1a7869e1a3562e1c3869e1a3562e1a74e1d58b15a,0xe1c3870e1c3868e1c3868e1a3460e1c386ae1ab562e1ab562d58b15a,0xe1c386be1b3664e1c366ae1ab562e1c386ae1ab462e1ab562d58b15a,0xe1c3870e1c386ae1c366ae1a3562e1c386ae1ab462e1ab562d58b15a,
  0xe1c3870e1c386ae1c3869e1a7562e1c3869e1a7562e1a74e1d58b15a,0xc16ac58c162c50c162c50b142848b56ac52b14a84ab54a94aa52a542,0xb54aa4cb54a94ab54a94aa52a542a54a94aa52a542a52a542950a13a,0xb96ac54b952a4cb96aa52b54a94ab56ac52b14a84ab54a94aa52a542,
  0xb96ae54b952a4cb96aa52b54a94ab56ad52b54a94ab54a94aa52a542,0xc162e54b952d52c162d52b14294ab552d52a93294ab54a94aa52a542,0xc97325cc162e54c972e54b952a4cc57315ab952d52c56ad52b54a94a,0xc56ae54c56ad52c366cd1b54a94ab566cd1b54a94ab3468c9a52a542,
  0xd18325cc97315ac3670d9c162d52c3730d9b952d52c366cd1b54a94a,0xc56ae54c56ad52c56ad52b54a94ab56ad52b54a94ab54a94aa52a542,0xc98b05cc972e54c98ae5ac56ad52c58b05ac16ac52c56ad52b54a94a,0xb96ae54b952a4cb962a50b142848b56ad52b54a94ab54a94aa52a542,
  0xc98b05cc972e54c982e58c162c50c58b05ac16ac52c56ad52b54a94a,0xc98b25cc972e54c982e58c162c50c58b15ac56ad52c56ad52b54a94a,0xd18325cc97315ad18315ac162d52c57315ab952d52c56ad52b54a94a,0xd58b25cd58b15ad58b15ac56ad52c58b15ac56ad52c56ad52b54a94a,
  0xd9ab464d99325cd9a3260d183058d5ab462d18b05ad58b15ac56ad52,0xb14a850b142848b14a84aa52a542a54a84aa12a442a52a542950a13a,0xc162c58b162850c162c50b142848b562c50b142848b54a94aa52a542,0xc16ac58c162c50c162c50b54a94ab56ac52b14a84ab54a94aa52a542,
  0xc16ac58c162c50c16ac52b54a94ab56ac52b14a84ab54a94aa52a542,0xd183060c182c58d183058c162c50c583058c162c50c56ad52b54a94a,0xd18b060d183058d183058c56ad52c58b05ac16ac52c56ad52b54a94a,0xd18b060d183058d18b05ac56ad52c58b05ac16ac52c56ad52b54a94a,
  0xd58b25cd58b15ad3870d9c56ad52c5870d9c56ad52c366cd1b54a94a,0xc98b25cc972e54c98ae5ac56ad52c58b15ac56ad52c56ad52b54a94a,0xd993664d18325cd99325cc972e54d593562c97315ad58b15ac56ad52,0xe1a3664d993562d3874e1d18315ad3934e1c97315ad3870d9c56ad52,
  0xd58b462d58b15ad58b15ac56ad52c58b15ac56ad52c56ad52b54a94a,0xe1a3664d993460e1a34e1d1830d9d393460c973058d3870d9c366cd1,0xe1ab4e9e1a74e1e1ab4e2d58b15ad5ab4e2d58b15ad58b15ac56ad52,0xd9ab464d99325cd9ab262d58b15ad5ab462d18b05ad58b15ac56ad52,
  0xe1b386ce1a3464e1b34e4d99325ce1b3868d393460e1a74e1d3870d9,0xd393464d19305cd3930dcc972e54d393460c373058d3870d9c366cd1,0xc163058b142c50c162c50b142848b562d52b14294ab54a94aa52a542,0xd183460c163058d183058c162c50c58315ac162d52c56ad52b54a94a,
  0xc16b058c162c50c16ac52b54a94ab56ad52b54a94ab54a94aa52a542,0xd58b460d58b15ad58b15ac56ad52c58b15ac56ad52c56ad52b54a94a,0xd18b460d183058d18b05ac56ad52c58b15ac56ad52c56ad52b54a94a,0xe1a3868d183460e1a3460d183058d5a3562d18315ad58b15ac56ad52,
  0xd9ab664d99325cd9a3260d183058d5ab562d58b15ad58b15ac56ad52,0xe1a3664d993562e1a3562d18315ad593562c97315ad58b15ac56ad52,0xe1ab468e1a3460e1ab462d58b15ad5ab462d18b05ad58b15ac56ad52,0xe1a3868e1a3460e1a3562d18315ad5a3460d183058d58b15ac56ad52,
  0xe1c3870e1a3468e1c3868e1a3460e1c3868e1a3460e1ab562d58b15a,0xe1ab664e1ab562e1ab562d58b15ad5ab562d58b15ad58b15ac56ad52,0xe1c386ce1b3664e1c3668e1a3460e1c386ae1ab462e1ab562d58b15a,0xe1c3870e1c3868e1c3868e1a3460e1c386ae1ab462e1ab562d58b15a,
  0xe1a3868e1a3562e1a3562d18315ad5a3562d18315ad58b15ac56ad52,0xe1a3468d1a3060e1a3460d183058d5a3460d183058d58b15ac56ad52,0xe1ab468e1a3460e1a3460d58b15ad5ab462d18b05ad58b15ac56ad52,0xe1ab86ae1a3462e1ab562d58b15ad5ab562d58b15ad58b15ac56ad52,
  0xe1ab664e1ab562e1a74e1d58b15ad5a74e1d58b15ad3870d9c56ad52,0xe1c386ce1b3868e1c3869e1a74e1e1b3868d993460e1a74e1d3870d9,0xd9ab664d99325cd9ab262d58b15ad5ab562d58b15ad58b15ac56ad52,0xe1b386ce1a3664e1b3664d99325ce1b386ad993562e1ab562d58b15a,
  0xe1c386ce1b386ae1a7869e1a3562e1b3869d993562e1a74e1d58b15a,0xe1c3870e1c3869e1c386ae1ab562e1c386ae1ab562e1ab562d58b15a,0xe1c3870e1c3468e1c34e8e1a3460e1c3868d3a3460e1a74e1d3870d9,0xe1ab868e1a3460e1ab462d58b15ad5ab562d58b15ad58b15ac56ad52,
  0xe1c3870e1a3868e1c3868e1a3460e1c386ae1a3562e1ab562d58b15a,0xe1c3870e1c386ae1a7869e1a3562e1c3869e1a3562e1a74e1d58b15a,0xe1c386ce1b3664e1c366ae1ab562e1c386ae1ab462e1ab562d58b15a,0xd58b1dbd58b15ad38715ac56ad52c58b15ac56ad52c56ad52b54a94a,
  0xe1ab5e3e1a3562e1a34e1d18315ad5ab562d58b15ad58b15ac56ad52,0xd1831dbd1831dbd1831dbc162dd3c7831dbc162dd3c76edd3b74e9cb,0xe1a35e3d183460e1a3460d183058d7a35e3d1831dbd78f1dbc76edd3,0xd78f1dbd78f1dbd3870d9c76edd3c7870d9c76edd3c366cd1b74e9cb,
  0xd58b1dbd58b15ad38b0dac56ad52c58b15ac56ad52c56ad52b54a94a,0xd58b562d58b15ad38715ac56ad52c58b15ac56ad52c56ad52b54a94a,0xe1b3868e1a3664e1a3664d18325ce1b3868d993460e1a3460d183058,0xe1a3868e1a3460e1a3868d183460e1a3460d183058e1a3460d183058,
  0xe1c3870e1a3468e1c3868e1a3460e1c3868e1a3460e1c3868e1a3460,0xe1c3870e1c3868e1c3868e1a3460e1c3870e1b3468e1c3868e1a3460,0xe1c3868e1a3460e1a3460d183058e1c3468d1a3060e1a3460d183058,0xe1c3870e1c3868e1c3868e1a3460e1c3870e1c3468e1c3868e1a3460,
  0xd9a74e1d99325cd3a30e0d183058d9a74e1d99325cd3870d9c972e54,0xe1b3668e1a3460d9a3260d183058d9b3664d99325cd99325cc972e54,0xe1b366cd1a3464d9a3264d18325cd9b3464d19305cd99325cc972e54,0xd9b3664d99325cd9a3260d183058d9b3664d99325cd99325cc972e54,
  0xe1a3664d993664e1a3664d18325cd993664c97325cd99325cc972e54,0xe1b3664e1b3664e1b3664d99325cd9b3664d99325cd99325cc972e54,0xe1b3668e1a3460d9a3260d183058d9b3464d19305cd99325cc972e54,0xe1c386ce1b3664e1c3668e1a3460e1c386ce1b3464e1b3664d99325c,
  0xe1a3463d1a3060e1a3460d183058d7a3460d183058d78f1dbc76edd3,0xe1c3868e1c3868e1a74e1e1a3460e1a74e1e1a3460d3870d9d183058,0xe1c3868e1c3468e1a3460e1a3460e1c3468d1a3060e1a3460d183058,0xe1c3869e1c3868e1c3868e1c3868e1c34e9e1c3468e1a74e1e1a3460,
  0xe1c386be1c3868e1c3869e1a74e1e1c3868e1a3460e1a74e1d3870d9,0xe1c3870e1c3868e1c3869e1c3868e1c3869e1c3468e1a74e1e1a3460,0xe1c3870e1c34e8e1c34e8e1a3460e1c3869e1a7461e1a74e1d3870d9,0xe1c3870e1c3869e1c3870e1c3868e1c3870e1c3869e1c3869e1a74e1,
  0xe1c3870e1c3870e1c3870e1c3868e1c3870e1c3869e1c3869e1a74e1,0xe1c3870e1c3468e1c3468e1a3460e1c3468d1a3060e1a3460d183058,0xe1c3868e1a3460e1c3468e1a3460e1c3868e1a3460e1a3460d183058,0xe1c3870e1c3868e1c3870e1c3868e1c3870e1c3468e1c3868e1a3460,
  0xe1c386be1c3868e1c3869e1a34e1e1c3868e1a3460e1a74e1d3870d9,0xe1c3870e1c386ae1c386ae1a3562e1c386ae1ab462e1ab562d58b15a,0xe1c3870e1c3870e1c3870e1c3868e1c3870e1c3868e1c3869e1a74e1,0xe1c3870e1c3870e1c3869e1a7868e1c3869e1a7868e1a74e1e1a3460,
  0xe1af86be1af463e1af463d78f1dbd7af463d18f05bd78f1dbc76edd3,0xe1c3870e1a3868e1a3468d183460e1c3868e1a3460e1a3460d183058,0xe1c3870e1a3868e1c3868e1a3460e1c3870e1a3868e1c3868e1a3460,0xe1c3869e1c3868e1c34e8e1a3460e1c3869e1af5e3e1a74e1d78f1db,
  0xe1c3870e1a3868e1a3868d183460e1c3868e1a3460e1a3460d183058,0xe1c3870e1c3870e1a7869e1a3868e1c3869e1a3868e1a74e1e1a3460,0xe1c3870e1c3868e1c3868e1a3460e1c386be1af5e3e1af5e3d78f1db,0xe1c3870e1c3870e1c3869e1a3868e1c3870e1c3868e1c3868e1a3460,
  0xe1c386be1c3868e1c386ae1ab562e1c386ae1ab462e1ab562d58b15a,0xe1c3870e1c386be1c386be1a35e3e1c386be1af5e3e1af5e3d78f1db,0xe1af86be1a35e3e1a35e3d1831dbd7af5e3d78f1dbd78f1dbc76edd3,0xe1c3870e1c386be1c386be1a35e3e1c386be1af463e1af5e3d78f1db,
  0xe1a74e1e1a3460e1a3460d58b15ad5a74e1d58b15ad3870d9c56ad52,0xe1a7868e1a3562e1a74e1d58b15ad3a34e1d18315ad3870d9c56ad52,0xe1ab869e1ab562e1ab562d58b15ad5ab4e2d58b15ad58b15ac56ad52,0xe1ab869e1ab562e1ab4e2d58b15ad5ab562d58b15ad58b15ac56ad52,
  0xe1ab869e1ab562e1ab562d58b15ad5ab562d58b15ad58b15ac56ad52,0xe1af868e1a3460e1a3460d183058d7af463d18f05bd78f1dbc76edd3,0xe1c3868e1a3460e1a3460e1a3460e1c3868e1a3460e1a3460d183058,0xe1c3868e1a3868e1c3868e1a3460e1a3868d183460e1a3460d183058,
  0xe1c3870e1c3468e1c3868e1a3460e1c3868e1a3460e1c3868e1a3460,0xe1c3870e1c3868e1c3868e1c3868e1c3870e1c3468e1c3868e1a3460,0xe1c3870e1c3868e1c3870e1c3868e1c3868e1a3460e1c3868e1a3460,0xe1c386be1b3664e1c3668e1a3460e1c386ae1ab562e1ab562d58b15a,
  0xe1c386be1b386ae1c386ae1a3562e1b386ad993562e1ab562d58b15a,0xe1c386be1c3868e1c386ae1a3562e1c3868e1a3460e1ab562d58b15a,0xe1c3870e1c3870e1c3870e1c3868e1c3870e1c3868e1c386ae1ab562,0xe1c3870e1c3868e1c3668e1a3460e1c386ae1ab462e1ab562d58b15a,
  0xe1c3870e1c386ce1c3870e1c3868e1c3870e1c386ae1c386ae1ab562,0xe1c3870e1c3870e1c3870e1c3868e1c3870e1b3868e1c3868e1a3460,0xe1c3870e1c3870e1c3870e1c3868e1c3870e1c386ae1c386ae1ab562,0xe1c386be1c3868e1c3868e1a3460e1c386ae1ab562e1ab562d58b15a,
  0xe1c386be1c386ae1c386ae1a3562e1c386ae1a3562e1ab562d58b15a,0xe1c386be1a3468e1c3868e1a3460e1c3868e1a3460e1af5e3d78f1db,0xe1c386be1c3868e1c3868e1a3460e1c386be1af463e1af5e3d78f1db,0xe1af868e1af463e1a3460d78f1dbd7af463d18f05bd78f1dbc76edd3,
  0xe1af5e3e1af5e3e1af5e3d78f1dbd7af5e3d78f1dbd78f1dbc76edd3,0xe1c386be1c3868e1c386be1af5e3e1c386be1af463e1af5e3d78f1db,0xe1af86be1af4e3e1af4e3d78f1dbd7af5e3d78f1dbd78f1dbc76edd3,0xe1c386be1c3869e1c386be1af5e3e1c386be1af5e3e1af5e3d78f1db,
  0xe1c3870e1c3870e1c3870e1c3868e1c3870e1c3868e1c3868e1a3460,0xe1c386be1c3868e1c3868e1a3460e1c386be1af5e3e1af5e3d78f1db,0xe1c3870e1c3870e1c3870e1a3868e1c3870e1a3868e1c3868e1a3460,0xe1c3870e1c3870e1c3870e1a3868e1c3870e1c3868e1c3868e1a3460,
  0xe1a75e3e1a3562e1a74e1d58b15ad3a34e1d18315ad3870d9c56ad52,0xe1af868e1af5e3e1a3460d78f1dbd7af5e3d78f1dbd78f1dbc76edd3,0xe1ab5e3e1ab562e1ab562d58b15ad5ab4e2d58b15ad58b15ac56ad52,0xe1af86be1af5e3e1af5e3d78f1dbd7af5e3d78f1dbd78f1dbc76edd3,
  0xe1c386be1c3868e1c3869e1ab562e1c3869e1ab462e1a74e1d58b15a,0xe1c3870e1c386ce1c3869e1a3664e1c3870e1b3868e1c3868e1a3460,0xe1c386be1b3868e1c3869e1a34e1e1b3868d993460e1a74e1d3870d9,0xe1c3870e1c386ce1c386ce1b3664e1c3870e1b3868e1c3869e1a74e1,
  0xe1a74e1e1a3460e1a3460d78f1dbd7a74e1d78f1dbd3870d9c76edd3,0xe1a75e3e1a35e3e1a74e1d78f1dbd3a34e1d1831dbd3870d9c76edd3,0xd9af5e3d99325cd9a3260d183058d7af5e3d78f1dbd78f1dbc76edd3,0xe1af668e1a3460d9a3260d183058d7af463d18f05bd78f1dbc76edd3,
  0xe1c386be1b3664e1c3668e1a3460e1c386be1af463e1af5e3d78f1db,0xe1b3664e1b3664e1a74e1d99325cd9a74e1d99325cd3870d9c972e54,0xe1b386ce1a3664e1a3664d18325cd9b3664d99325cd99325cc972e54,0xe1c386ce1b386ce1a7869e1a3664e1b3869d993664e1a74e1d99325c,
  0xe1c3870e1c3868e1c3668e1a3460e1c386be1af5e3e1af5e3d78f1db,0xe1af66be1af463d9af263d78f1dbd7af463d18f05bd78f1dbc76edd3,0xe1c386be1b3664e1c366be1af5e3e1c386be1af463e1af5e3d78f1db,0xe1c3870e1c386be1c366be1a35e3e1c386be1af463e1af5e3d78f1db,
  0xe1b366ce1b3464d9b3264d99325cd9b3464d19305cd99325cc972e54,0xe1c386ce1b3664e1c366ce1b3664e1c386ce1b3464e1b3664d99325c,0xe1c3870e1c3868e1c3868e1a3460e1c3870e1c3868e1c3868e1a3460,0xe1b386ce1b3464e1b34e4d99325ce1b3868d393460e1a74e1d3870d9,
  0xe1b3668e1b3464d9a3260d99325cd9b3464d19305cd99325cc972e54,0xe1c3869e1b3664e1c3668e1b3664e1c34e9e1b3464e1a74e1d99325c,0xe1b386ce1b3664e1b3664d99325cd9b3664d99325cd99325cc972e54,0xe1c3870e1c3868e1c3869e1b3664e1c3869e1b3468e1a74e1e1a3460,
  0xd993264d99325cc992e5cc972e54c99325cc972e54c972e54b952a4c,0xd9b3664d99325cd9b3264d99325cd9b3664d99325cd99325cc972e54,0xe1b366ce1a3664d9a3264d18325cd9b3664d99325cd99325cc972e54,0xe1b386ce1a3664e1b3664d99325ce1b386cd993664e1b3664d99325c,
  0xe1c3869e1b3664e1c34e8e1a3460e1c3869e1b3664e1a74e1d99325c,0xe1c3870e1c3868e1c3668e1a3460e1c386ce1b3664e1b3664d99325c,0xe1c386ce1b3868e1c3869e1a34e1e1b3868d993460e1a74e1d3870d9,0xe1c3870e1c386ce1c366ce1a3664e1c386ce1b3464e1b3664d99325c,
  0xe1c3869e1c3868e1c34e8e1a3460e1c3869e1c3868e1a74e1e1a3460,0xe1ab868e1ab562e1ab562d58b15ad5ab562d58b15ad58b15ac56ad52,0xe1c3870e1c3868e1c386ae1ab562e1c386ae1ab462e1ab562d58b15a,0xe1c3870e1c3868e1c3869e1a34e1e1c3868e1a3460e1a74e1d3870d9,
  0xe1c3870e1c3870e1c3870e1a3868e1c3870e1c3468e1c3868e1a3460,0xe1ab5e3e1ab562e1a7562d58b15ad5ab562d58b15ad58b15ac56ad52,0xe1c386be1c386ae1c3869e1a3562e1c386ae1ab562e1ab562d58b15a,0xe1a35e3e1a35e3e1a35e3d1831dbd7a35e3d1831dbd78f1dbc76edd3,
  0xe1af86be1a35e3e1a3463d1831dbd7af5e3d78f1dbd78f1dbc76edd3,0xe1c386be1a3868e1c3868e1a3460e1c386be1a35e3e1af5e3d78f1db,0xe1af5e3e1af5e3e1a74e1d78f1dbd7a74e1d78f1dbd3870d9c76edd3,0xe1ab5e3e1ab562e1ab4e2d58b15ad5ab562d58b15ad58b15ac56ad52,
  0xe1c3870e1c386ce1c386ce1a3664e1c3870e1b3868e1c3868e1a3460,0xe1c3870e1c3868e1c3870e1a3868e1c3868e1a3460e1c3868e1a3460,0xe1c3870e1c3870e1c3870e1c3868e1c3870e1c3868e1c3870e1c3868,0xe1c3870e1c3870e1c3870e1c3868e1c3870e1c3870e1c3870e1c3868,
  0xe1c386ce1b3664e1c3668e1a3460e1c386ce1b3664e1b3664d99325c,0xe1c386ce1b386ce1c386ce1a3664e1b386cd993664e1b3664d99325c,0xe1c386ce1c386ce1c386ce1b3664e1c386ce1b3664e1b3664d99325c,0xe1c3870e1c3868e1c3668e1a3460e1c386ce1b3464e1b3664d99325c,
  0xe1c3870e1c386ce1c3870e1c3868e1c3870e1c386ce1c386ce1b3664,0xe1c386be1c3468e1c3868e1a3460e1c3868e1a3460e1ab562d58b15a,0xe1c386be1c3868e1c3868e1ab562e1c386ae1ab462e1ab562d58b15a,0xe1c386be1c3468e1c3868e1a3460e1c3868e1a3460e1af5e3d78f1db]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def middle : Array Nat := #[
  0x300580b81602a0500700b0260480880b02003c0400401c0340600b0140240400400e0180280400600800800,0x520a8138160520a01381604c094120200460480700b04407c1082003e0780700b03a0700d81a03201804004,0x740e01c83806e0d81a8160680cc190160460480700b0620c01781605c0341680b0580ac0600b03201804004,0x9a130258380941242404708c1142203f0860cc138160841042003f07c07c1a81607a0f0108200760ac0700b,
  0xa60e0290380a20d8138160a00cc0b8160460480700b04e0c02781609c0340700b0580ac0600b03201804004,0xba1302d0380b816c2d0380b21142c03f0860cc138160ae1542b03f0aa1501381607a0f0108200760ac0700b,0xd61a4350690d019c330380ca1901c8380860cc138160c6188308380c00c01a8160be178278160760ac0700b,0x104204400690fe1f83e87c0f61e83c8780ee1d83a8740e61c8388700de154330380dc1b42b03f0d817813816,
  0xba1302d0380ba20c2d0380b21142c03f0860cc138160ae1042b03f08207c1381607a0f0108200760ac0700b,0xd61a4350840d019c330380ca1d81c8740860cc138160c6188308380c00c01a8160be178278160760ac0700b,0x104220400690fe1f83e87c0f61e83c87810e1902d0380e62183887010a104330380dc1b42b03f0d817813816,0x11c1a44686911819c2d038116190290380860cc138160b4188450381120c0138160be178278160760ac0700b,
  0x12e2204a06912c2544a0691262484887010e1902d0381201c8478700e41542d0380dc1b42b03f0d817813816,0x14c294520a31442845006913e2783508410e1902d03813a2704d86913418833038132260450380d817813816,0x186308608a31802fc5f0bd1782ec5d0b31722e05b8af16c2d45a0b31642c4580af15c2b4560ab1542a4540a7,0x1921a43506919019c638380ca1901c8380860cc138160c61886303818a0c0620160be178278160760ac0700b,
  0x104220658690fe1f83e87c0f62483c87010e1902d0380e6218650700de104638380dc1b42b03f0d817813816,0x12e2204a06912c254668841262484887010e1902d0381201c8660780e41543a8740dc1b42b03f0d817813816,0x1a6294520a51a42846886913e3403506910e1902d03813a2706786919c18863838132260450380d817813816,0x1ca390718a51c4384700bd1be3786e8d81b8278668841b63686c8d81ae1c8688841ac354478701a82602d038,
  0x12e2204a06912e3984a0691262484887010e1902d0381202184787010c1042d0380dc1b42b03f0d817813816,0x1a6294520a31a42846886913e2783508410e1902d03813a2706786919c18863838132260450380d817813816,0x1ca3ac718a51d43845f0bd1be3786e8d81d23404a0691b63a06c8e71ae218688691ac354478701a82602d038,0x1e2294780a51de2844a0691dc3404686910e1902d038128270768691d81882d038132260450380d817813816,
  0x1f63ac7d0a51f23e07b8a31ec3d47a0e71d23404a0691e6368790d81b41c8668841ac354478701a82602d038,0x1f63ac7d0a51f23e07b8a31ec3d47a0e71d23404a0691e63a0790e71b4218668691ac354478701a82602d038,0x104220400690fe1f83e87c0f62483c87010e1902d0380e62183887010a104330380dc1b42b03f0d817813816,0x11c1a4468692003fc2d0381fc1d8290381fa3f0138160b4188450381120c0138160be178278160760ac0700b,
  0x12c2044a06912c2544a0692021e8488700ee1d82d0381201c8478700e41542d0380dc1b42b03f0d817813816,0x1a6294520a51a44085006913e278350690ee1d82d03813a2704d86913418833038132260450380d817813816,0x1ca390828a51c44105f0bd1be3786e8d81b8278668841b6368818e71ae1c8500691ac354478701a82602d038,0x1a6294520a31a44086888413e278350840ee1d83a87413a2704d86913418833038132260450380d817813816,
  0x1ca3ac828a51d43845f0bd1be3786e8d81b8278668841b63a0818e720c218500691ac354478701a82602d038,0x1e2294780a52104084a06920e278468690ee1d82d038128270768691d81882d038132260450380d817813816,0x1f23907d0a51f23e07d0a52143787a0e71b82784a0691e6368848e71b41c84a0691ac354478701a82602d038,0x2324608b91622a450898a3224444520a31b82786688422043c870a521a2705006921842c768691a82602d038,
  0x2644c49811625e4b89692c2564a89492225049c9311f24a490919222422d49011f23c4748e0b32364685b8af,0x1ca3ac718a51d43845f0bd1be3d46e8e71d23404a0691b63a06c8e71ae218688691ac354478701a82602d038,0x1f23907d0a51f23e07b8a32143787a0e71b82784a0691e6368790d81b41c8668841ac354478701a82602d038,0x2324608b91826a450898a5224444520a51b82784a06922043c9a0a52662706886921842c768691a82602d038,
  0x28e518a291828850ca112c2825009f93a27c4447b8a327a4f09d93a272368898a32704dc848e726c42c4a069,0x1f63ac7d0a51f65207d0a51ec3d47a0e71d23404a0691e63a0848e71d02184a0691ac354478701a82602d038,0x2324608b91622a450898a3224444520a31b82786688422043c9a0a52662706886921842c768691a82602d038,0x28e534a291829852c9692c2825009f93a27c4447b8a327a5289d9492723a0898a52704dc848e726c42c4a069,
  0x2324608b91822a450898a5224444520a51b82784a06922043c870a521a2705006921842c768691a82602d038,0x14c294520a51442845006913e3403506910e1902d03813a2704d86913418833038132260450380d817813816,0x1ca390828a51d43845f0bd1be3786e8d81b8278668841b6368818e71ae1c8500691ac354478701a82602d038,0x12e2204a06912e3984a0692021e8a907810e1902d0381201c86607810c1042d0382a2540a794e0d817813816,
  0x1ca390718a31d43845f0bd1be3786e8d81d23404a0691b63686c8d820c218500692a854c660781a82602d038,0x1f23907d0a51f23e07d0a5214378ab0d81d23404a0692aa368790d81b41c84a0692a854c660781a82602d038,0x2b44608b9162b2560ab8a5224444520a31d23404a06922043c870a521a2705006921842c768691a82602d038,0x2c04c4981162be5789692c2564a8ae8a32b856c9311f24a490919222422d49011f23c4748e0b32364685b8af,
  0x2d0308b38a52cc5949311f2c82ecb18b31722e05b8af2c42d48e0b32c22c45b8af15c2b4560ab1542a4540a7,0x2324608b91822a560898a52245a4520a51d23404a06922043c9a0a52662706886921842c768691a82602d038,0x2644c49811825e578a112c2565acae9222b856c9311f24a490919222d42d49011f23c4748e0b32364685b8af,0x1f63ac7d0a51f65207d0a5214378ab0d81d23404a0691e6368790d81d02184a0692a854c660781a82602d038,
  0x2324608b91622a560898a5224444520a31d23404a06922043c9a0a52662706886921842c768691a82602d038,0x28e518a291629852c9692c2825009f93a2e05a47d0a52de4f0b713a2723a0898a52da5b0790d826c42c4a069,0x2ec460ba9182e85607d0a52e65a4780a51d23404a0691f443cb90a52e22704a06921842c768691a82602d038,0x3024c4c01182fe5f8be97c2f65acbd1222b856c9311f2f2490bc1222ee2d49311f23c4748e0b32364685b8af,
  0x310518c491831061cc311630a500c213a2e05a47d0a53064f0c113a2783a07b8a52da5b0790d826c42c4a069,0x1ca3ac828a51d43845f0bd1be3d46e8e71d23404a0691b63a0818e720c218500691ac354478701a82602d038,0x2324608b91822a450ab8a5224444520a51b82784a06922043c870a521a2705006921842c768691a82602d038,0x28e518c591828850c9692c2825009f93a27c4447b8a327a4f0c5149272368ab8a52704dc848e726c42c4a069,
  0x28e518a291629852c9692c31a5008b13a27c4447b8a327a4f09d93a3183a0ab8a52da5b0790d826c42c4a069,0x2ec460ba91831e4507d0a531c444780a51b82784a0691f443cb90a52e22704a06921842c768691a82602d038,0x310518c491831061cc4918322640c213a27c4447d0a53064f0c113a2783687d0a52da5b0790d826c42c4a069,0x34067ccf19d33866ccd1163326608b91627c4447b8a332e658ca91832843cab8a5326648b90a526c42c4a069,
  0x36c6d4da19d3666c8d89b035e6b8d69163586acbe97c3546a4d41a734c490d297c34868cbc1223446849311f,0x28e534a291829852c9692c2826dc9f9492e05a47d0a527a5289d9492723a0898a52704dc848e726c42c4a069,0x34067ccf19f37466ccd1183326608b91827c4447d0a532e658dc91837043c898a5326648b90a526c42c4a069,0x36c6d4da19f3666c8df9b035e6f8d69a737a6f0be97c3546a4d41a7376490d297c34868cbc1223446849311f,
  0x2324608b91822a560898a52245a4520a51d23404a06922043c870a521a2705006921842c768691a82602d038,0x28e534a291829852c9692c2826dc9f9492e05a47d0a527a5289d9493183a0ab8a52704dc848e726c42c4a069,0x310518c491831061cc491830a500c213a27c4447d0a53064f0c113a2783687d0a52da5b0790d826c42c4a069,0x34067ccf19f33866ccd1183326608b91827c4447d0a532e658ca91832843cab8a5326648b90a526c42c4a069,
  0x36c6d4da19f3666c8d89b035e6f8d69a737a6f0be97c3546a4d41a734c490d297c34868cbc1223446849311f,0x1ca3ac828a51d43845f0bd1be3786e8d81d23404a0691b63a0818e720c218500691ac354478701a82602d038,0x1f63ac7d0a51f23e07d0a51ec3d47a0e71d23404a0691e6368848e71b41c84a0691ac354478701a82602d038,0x2c04c4981162be5789692c3805ac949222b856c9311f24a490919222422d49011f23c4748e0b32364685b8af,
  0x28e518a291828852ca112c2825009f93a27c4447b8a327a4f09d93a272368898a32704dc848e726c42c4a069,0x28e534a291829852c9692c2825009f93a2e05a47d0a527a5289d9492723a0898a52704dc848e726c42c4a069,0x388534c491831061cc31163866dce11492e05a47d0a53824f0c113a2783687b8a32704dc848e726c42c4a069,0x388534c491831061cc31163866dce11492e05a47d0a5382528c11492783a07b8a52704dc848e726c42c4a069,
  0x310518c491831061cc491830a500e114927c4447d0a53824f0e29492783687d0a52704dc848e726c42c4a069,0x310534c491831061cc491830a500e114927c4447d0a5382528e29492943a07d0a52704dc848e726c42c4a069,0x310518c491831061cc311630a500e114927c4447d0a53824f0c113a2783687b8a32704dc848e726c42c4a069,0x3ac754ea19f3a6748df9b03a2740e79ca39c660c311639a730e59ca3924f0cd11639071ce294938c6487d0a5,
  0x388534c491838875cc49183866dce11492e05a47d0a5382528e29492943a07d0a52704dc848e726c42c4a069,0x3ac770ea19f3b6768d89b03a2740e79ca39c660c311639a764e59d8392528cd11839071ce294938c6487d0a5,0x2b44608b9182b2560ab8a52245a4520a51d23404a06922043c870a521a2705006921842c768691a82602d038,0x28e518c591829852c9692c2825009f93a27c4447b8a327a4f0c5149272368ab8a52704dc848e726c42c4a069,
  0x28e518a291629852c9692c2825009f93a2e05a47d0a527a4f09d93a3183a0ab8a52da5b0790d826c42c4a069,0x310518c491831061cc491830a500c213a2e05a47d0a53064f0c113a2783687d0a52da5b0790d826c42c4a069,0x3c067ccf19d3be778ee9183326608b9162e05a47d0a532e658ca91832843cab8a5326648b90a526c42c4a069,0x3c66d4da19d3c4784d89b035e6b8d691637a6f0be97c3546a4d41a734c490d297c34868cbc1223446849311f,
  0x34067ccf19f338778cd1183327908b9182e05a47d0a532e658dc91837043c898a5326648b90a526c42c4a069,0x36c6d4da19f366784df9b035e6f8d69a737a6f0be97c3546a4d41a7376490d297c34868cbc1223446849311f,0x388534c491838875cc491830a500c213a2e05a47d0a53824f0c113a2943a07d0a52da5b0790d826c42c4a069,0x34067ccf19d338778cd1183326608b9162e05a47d0a532e658dc91837043c898a5326648b90a526c42c4a069,
  0x3ac754ea19d3b6768d89b03a2740e79ca3d2790c49183d0730f39ca392528cd1183cc794c113a38c6487d0a5,0x3de67cf719f3da778c49183d8790ba9182e05a47d0a5312658f59183d443c7d0a5326648b90a526c42c4a069,0x3f46d4fc99f3f07dcfb1f53e86f8f99a737a6f0be97c3e46a4f89a73e0490be97c34868cbc1223446849311f,0x4027550119f402800ff99d3fc740fe9ca3d2790c49183f8730fd9ca398528c31183cc794c113a38c6487d0a5,
  0x28e534c591829852c9692c2826dc9f9492e05a47d0a527a528c51493183a0ab8a52704dc848e726c42c4a069,0x34067ccf19f33866cee9183326608b91827c4447d0a532e658ca91832843cab8a5326648b90a526c42c4a069,0x3ac7550219f3a6748d89b03a2740e79ca39c660c311639a731019d83924f0ee91839071ce294938c6487d0a5,0x388534c491838875cc491830a6dcc21492e05a47d0a5382528e29492943a07d0a52704dc848e726c42c4a069,
  0x3de67cf719f40c66cc491840a660ba91827c4447d0a5312658f59183d443c7d0a5326648b90a526c42c4a069,0x4027550119f4028010119f41081cfe9ca39c660c49183f8730fd9ca3984f0c49183cc794c113a38c6487d0a5,0x4027710119f4028010119f3fc740fe9ca39c660c4918414765049d83b2528c491839071ce294938c6487d0a5,0x3c067ccf19f338778ee9183327908b9182e05a47d0a532e658ca91832843cab8a5326648b90a526c42c4a069,
  0x3ac7710219f3b6768d89b03a282ce79d83d2790c491839a765019d8392528ee91839071ce294938c6487d0a5,0x34067ccf19f338778cd1183327908b9182e05a47d0a532e658ca91832843cab8a5326648b90a526c42c4a069,0x3ac770ea19f3b6768d89b03a282ce79d83d2790c491839a764e59d8418528ee91839071ce294938c6487d0a5,0x4027550119f4028010119f3fc740fe9ca39c660c49183f8730fd9ca3984f0c49183cc794c113a38c6487d0a5,
  0x4027710119f4028010119f3fc82cfe9d83d2790c4918414765049d83b2528c491839071ce294938c6487d0a5,0x28e534c591829852c9692c2825009f93a27c4447b8a327a528c51493183a0ab8a52704dc848e726c42c4a069,0x36c6d4da19d3666c8d89b035e6b9069a73586acbe97c3546a4d41a734c490d297c34868cbc1223446849311f,0x34067ccf19d33866ccd1163326608b91627c4447b8a332e658dc91837043c898a5326648b90a526c42c4a069,
  0x28e534c591829852c9692c2826dc9f9492e05a47d0a527a528c51492723a0ab8a52704dc848e726c42c4a069,0x3c067ccf19f3be778ee9183327908b9182e05a47d0a532e658ca91832843cab8a5326648b90a526c42c4a069,0x3ac7550219f3b6768d89b03a2740e79ca3d2790c49183d0730e59ca392528cd1183cc794c113a38c6487d0a5,0x3ac754ea19d3b6768d89b041c740ce9ca39c660c311639a730e59ca418528ee9183cc794c113a38c6487d0a5,
  0x43a8710da1a4328610b99d42c854cf19d39c660c311642884d0919f422658ee91842083cf591838c6487d0a5,0x4668c918a1a4608bd1722d4588ad1519d4528a0fb1f544e89912a244466a5111f5442880f89a743e878be97c,0x3ac770ea19f3b6768d89b03a282ce79d83d2790c491839a764e59d8392528cd11839071ce294938c6487d0a5,0x43a8710da1c4328610b99f42c854cf19f39c660c491842884d0919f422658ee91842083cf591838c6487d0a5,
  0x4668c918a1c4608bd1722d4588d91522446a8d0fb1f544e89912a244466a5111f5442880f89a743e878be97c,0x28e534c591829852c9692c2825009f93a2e05a47d0a527a528c51493183a0ab8a52704dc848e726c42c4a069,0x388534c491831061cc49183866dce11492e05a47d0a53824f0e29492783687d0a52704dc848e726c42c4a069,0x3c66d4da19d3c4784d89b046e6f9069a737a6f0be97c3546a4d41a734c490d297c34868cbc1223446849311f,
  0x3ac754ea19f3a6768df9b03a2740e79ca39c660c311639a730e59ca3924f0cd11639071ce294938c6487d0a5,0x3ac770ea19f3b6768d89b03a2740e79ca3d2790c491839a764e59d8392528cd11839071ce294938c6487d0a5,0x4747710119f402800ff99d47282d1c1d83d2790c4918414730fd9ca3984f0c311639071ce294938c6487d0a5,0x4747710119f402800ff99d47282d1c1d83d2790c4918414764fd9d8398528c311839071ce294938c6487d0a5,
  0x4027550119f4028010119f3fc7411c1d839c660c4918414731049d83984f0c491839071ce294938c6487d0a5,0x4027710119f4028010119f3fc7411c1d839c660c4918414765049d83b2528c491839071ce294938c6487d0a5,0x4027550119f402800ff99d3fc7411c1d839c660c4918414730fd9ca3984f0c311639071ce294938c6487d0a5,0x43a8710da1c47a8610b99f42c854cf19f39c660c491842884d1e19f476658cd11842083cf591838c6487d0a5,
  0x49e93926a1c49892d2522d49292123a4248c854ff99d48a91121a424827310b99d4808fd049d847c83cc4918,0x4747710119f4749410119f47282d1c1d83d2790c4918414765049d83b2528c491839071ce294938c6487d0a5,0x49e95526a1c4a894d1722d49292123a4248c854ff99d48a94921a514827650b99f4808fd049d847c83cc4918,0x3ac7550219f3b6768d89b03a2740e79ca39c660c311639a731019d83924f0ee91839071ce294938c6487d0a5,
  0x3ac754ea19d3b6768d89b03a2740e79ca3d2790c491839a730e59ca418528ee9183cc794c113a38c6487d0a5,0x4027550119f4028010119f3fc740fe9ca3d2790c49183f8730fd9ca3984f0c49183cc794c113a38c6487d0a5,0x4b28710da1a4b095d2b19f42c854cf19d3d2790c491842884d0919f422658ee91842083cf591838c6487d0a5,0x4b88c918a1a4b69691722d4588ad1519d46a8d0fb1f544e89912a244466a5111f5442880f89a743e878be97c,
  0x4747710119f4749410119f3fc740fe9ca3d2790c4918414730fd9ca3b2528c49183cc794c113a38c6487d0a5,0x43a8710da1a43295d0b99f42c854cf19d3d2790c491842884d1e19f476658cd11842083cf591838c6487d0a5,0x49e93926a1a4a894d1722d49292123a424c49850119f4c09112fa424827650b99f4bc974fd9ca47c83cc4918,0x4b28710da1c4b095d2b19f42c984cf19f3d2790c491842884d0919f422658ee91842083cf591838c6487d0a5,
  0x49e93931a1c4a894d1722d49292123a424c49850119f4c091121a424827650b99f4bc974fd9ca47c83cc4918,0x3ac7710219f3b6768d89b03a282ce79d83d2790c491839a765019d8418528ee91839071ce294938c6487d0a5,0x4747710119f4749410119f3fc7411c1d83d2790c4918414765049d83b2528c491839071ce294938c6487d0a5,0x4b88c93321c4b69691722d4ca8d93222446a8d0fb1f544e89912a244466a5111f5442880f89a743e878be97c,
  0x4b28710da1c43295d2b19f42c984cf19f3d2790c491842884d0919f422658ee91842083cf591838c6487d0a5,0x49e95531a1c4a894d1722d4929a123a514c49850119f48a94933a514827652b19f4808fd049d847c83cc4918,0x43a8710da1c43295d0b99f42c984cf19f3d2790c491842884d0919f422658ee91842083cf591838c6487d0a5,0x49e95526a1c4a894d1722d4929a123a514c49850119f48a94921a514d27652b19f4808fd049d847c83cc4918,
  0x49e95531a1c4a894d1722d4929a123a514c49850119f48a94933a514d27652b19f4808fd049d847c83cc4918,0x3c66d4da19d3c4784d89b046e6f9069a737a6f0be97c3546a5351a734c490d297c34868cbc1223446849311f,0x3c66d4da19d3c4784d89b035e6f8d69a737a6f0be97c3546a4d41a734c490d297c34868cbc1223446849311f,0x3f46d4fc99f3f07dcfb1f54d66b8f99a737a6f0be97c3e46a4f89a73e0490be97c34868cbc1223446849311f,
  0x4668c918a1c4608bd2522d4588d91522446a8d0fb1f544e89912a244d86a5111f5442880f89a743e878be97c,0x3ac7710219f3b6768d89b03a2740e79d839c660c491839a765019d8418528ee91839071ce294938c6487d0a5,0x43a8710da1c43295d0b99f42c984cf19f3d2790c491842884d1e19f476658cd11842083cf591838c6487d0a5,0x4668c918a1c4609692522d4588d91522446a8d0fb1f544e89912a244d86a5111f5442880f89a743e878be97c,
  0x4b88c918a1a4b69691722d4ca8d93222446a8d0fb1f544e89936a244466a5111f5442880f89a743e878be97c,0x4e68713921c4e295d0119f4e0984f719f3d2790c491840484d3799f4dc658c491842083cf591838c6487d0a5,0x4fc8c93ea1c4f89ed3d2794f08d93ba2446a8d0fb1f54ec8993aa244e86a4fb1f5442880f89a743e878be97c,0x43a8710da1c4328612b19f42c854cf19f39c660c491842884d0919f422658ee91842083cf591838c6487d0a5,
  0x49e93931a1c49892d1722d49292123a4248c854ff99d48a91133a514827312b19f4808fd049d847c83cc4918,0x49e95531a1c4a894d1722d49292123a4248c8550119f48a94933a514d27652b19f4808fd049d847c83cc4918,0x4b88c918a1c4b69691722d4ca8d93222446a8d0fb1f544e89912a244466a5111f5442880f89a743e878be97c,0x50a95541a1c50aa1141a1c5049a140a514c49850119f5009493fa514a47650119f4808fd049d847c83cc4918,
  0x3ac7710219f3b6768d89b03a2740e79ca39c660c311639a765019d8418528ee91839071ce294938c6487d0a5,0x4668c918a1a4608bd1722d4588ad322244528a0fb1f544e89912a244466a5111f5442880f89a743e878be97c,0x43a8710da1a4328610b99d42c854cf19d39c660c311642884d1e19f476658cd11842083cf591838c6487d0a5,0x4b88c918a1a4b69691722d4588d91522446a8d0fb1f544e89912a244466a5111f5442880f89a743e878be97c,
  0x4e68713921c50e8610119f50c854f719f39c660c491840484d3799f4dc658c491842083cf591838c6487d0a5,0x4fc8c93ea1c4f89ed3d2795108ad3ba2446a8d0fb1f54ec8993aa244e86a4fb1f5442880f89a743e878be97c,0x52ea594aa94526a4948a1a520a3d0da1a48c854ff99d51ca354621c51684d2b19f514a253799f47c83cc4918,0x55aab155a94554aa5542a754ca955221a546a893d279542a814fa9e53a8994e279536a693aa24532a60fb1f5,
  0x49e95526a1c4a894d1722d4929a123a514c49850119f48a94921a514827650b99f4808fd049d847c83cc4918,0x52ea594aa96526a4948a1c520a3d0da1c48c8550119f51ca354621c51684d2b19f514a253799f47c83cc4918,0x55aab155a96554aa5542a754cac15229e55eab93d279542a814fa9e53a8994e279536a693aa24532a60fb1f5,0x3ac7710219f3b6768d89b03a2740e79ca3d2790c491839a765019d8418528ee91839071ce294938c6487d0a5,
  0x4747710119f4028010119f47282d1c1d83d2790c4918414731049d83984f0c491839071ce294938c6487d0a5,0x4b88c918a1a4b69691722d4ca8d93222446a8d0fb1f544e89912a244466a5111f5442880f89a743e878be97c,0x49e93926a1c49894d2522d49292123a4248c854ff99d48a91121a424827310b99d4808fd049d847c83cc4918,0x49e95526a1c4a894d1722d49292123a424c49850119f48a94921a514827650b99f4808fd049d847c83cc4918,
  0x56a95541a1c50aa115a21a5669a1592514c49850119f50091158a42488730ff99d4808fd049d847c83cc4918,0x56a95541a1c50aa115a21a5669a1592514c49850119f50094958a51488764ff99f4808fd049d847c83cc4918,0x49e95531a1c4a894d1722d49292123a5148c8550119f48a94933a514d27652b19f4808fd049d847c83cc4918,0x50a93941a1c50aa115a21a5049215925148c8550119f50091158a42488730ff99d4808fd049d847c83cc4918,
  0x52ea594aa96570a4948a1c520a3d0da1c48c8550119f51ca355ba1c56c84d0b99f514a253799f47c83cc4918,0x594b256429658eb1962aa7588b0d612bd582a3d5a21a580afd5f2bd57891148a1a576ae93fa51572a250119f,0x56a95541a1c56ab2d41a1c5669a1592514c49850119f5009493fa514a47650119f4808fd049d847c83cc4918,0x594b416429659eb39542a7588b0d612bd582a3d5a21a580b355f2cc57894948a1c576ae93fa51572a250119f,
  0x49e95531a1c4a894d1722d4929a123a514c49850119f48a94921a514d27652b19f4808fd049d847c83cc4918,0x5aaa594aa965a8b4d6921c520b450da1c4c49850119f51ca354621c51684d2b19f514a253799f47c83cc4918,0x5b6ab16d2965b2b61542a75aeac16b29e55eab93d279542a814fa9e53a8994e279536a693aa24532a60fb1f5,0x5aaa594aa96526b4d6921c520b450da1c4c49850119f51ca354621c51684d2b19f514a253799f47c83cc4918,
  0x594b416fa9659eb39542a7588b79612cc5bab4541a1c580b356e2cc5789496921c576ae93fa51572a250119f,0x594b416fa9659eb39542a7588b79612cc5bab4541a1c580b356e2cc5c09496921c576ae93fa51572a250119f,0x388534c491831075cc31183866dce11492e05a47d0a5382528e29492943a07d0a52704dc848e726c42c4a069,0x3de67cf719f40c778c49183d8790ba9182e05a47d0a5312658f59183d443c7d0a5326648b90a526c42c4a069,
  0x4747710119f402800ff99f47282d1c1d83d2790c4918414765049d83b2528c491839071ce294938c6487d0a5,0x4027710119f402940ff99f3fc82cfe9d83d2790c4918414765049d8398528c491839071ce294938c6487d0a5,0x4747710119f4749410119f47282d1c1d83d2790c4918414764fd9d83b2528c491839071ce294938c6487d0a5,0x4747710119f4749410119f3fc82cfe9d83d2790c4918414765049d83b2528c491839071ce294938c6487d0a5,
  0x50a93941a1c50aa1141a1c5c6b8940a4248c8550119f5c291158a424887310119f4bc974fd9ca47c83cc4918,0x50a95541a1c50aa1141a1c50492140a4248c8550119f5009493fa514a47650119f4808fd049d847c83cc4918,0x50a93941a1c50aa1141a1c50492140a4248c8550119f5c291158a424887310119f4bc974fd9ca47c83cc4918,0x3ac7710219f3b6768d89b03a282ce79d83d2790c491839a764e59d8418528ee91839071ce294938c6487d0a5,
  0x49e93926a1a4a894d1722d5c89210d24248c854ff99d48a91121a424d27652b19f4bc974fd9ca47c83cc4918,0x4747710119f402940ff99f47282d1c1d83d2790c4918414765049d83b2528c491839071ce294938c6487d0a5,0x50a93941a1c50aa1141a1c5049215925148c8550119f5009113fa514887310119f4808fd049d847c83cc4918,0x50a95541a1c50aa1141a1c5049215925148c8550119f5009493fa514a47650119f4808fd049d847c83cc4918,
  0x4e68713921c50e95d0119f4e0984f719f3d2790c491840484d3799f4dc658c491842083cf591838c6487d0a5,0x56a95541a1c50aa115a21c5669a1592514c49850119f5009493fa514a47650119f4808fd049d847c83cc4918,0x49e93931a1c4a894d1722d49292123a4248c854ff99d48a91133a514827312b19f4808fd049d847c83cc4918,0x49e93926a1a4a894d1722d49292123a424c49850119f48a91121a424d27652b19f4bc974fd9ca47c83cc4918,
  0x50a93941a1c50aa1141a1c50492140a424c49850119f5c291158a424887310119f4bc974fd9ca47c83cc4918,0x5aaa594aa945a8b4d6921c520a3d0da1a4c49850119f51ca354621c51684d2b19f514a253799f47c83cc4918,0x5b6ab155a945b2b61542a754ca955221a55eab93d279542a814fa9e53a8994e279536a693aa24532a60fb1f5,0x56a95541a1c56ab2d41a1c504921592514c49850119f5009493fa514a47650119f4808fd049d847c83cc4918,
  0x55aab155a96554aa562aa754cac15229e55eab93d279542a814fa9e5ca8994e279536a693aa24532a60fb1f5,0x50a95541a1c50ab2d5a21c5049a140a514c49850119f5009493fa514887650119f4808fd049d847c83cc4918,0x5baa59752965d2b4d41a1c5d0b453921c4c49850119f506a3573a1c5cc84d0119f514a253799f47c83cc4918,0x5eaab17a2965e6bc978af05deac17729e55eab93d2795daa817629e5d68993d279536a693aa24532a60fb1f5,
  0x52ea594aa96526a496921c520a3d0da1c48c8550119f51ca354621c51684d2b19f514a253799f47c83cc4918,0x594b256fa9658eb19542a7588b0d612bd582a3d5a21a580afd6e2cc5789116921c576ae93fa51572a250119f,0x594b416fa9659eb39542a7588b0d612bd582a3d41a1c580b356e2cc5c09496921c576ae93fa51572a250119f,0x5f4b417ca965f4a157ca965f0b797bacc5bab4541a1c5a0b357b2cc59a94941a1c576ae93fa51572a250119f,
  0x49e95531a1c4a894d1722d49292123a4248c854ff99d48a94933a514d27652b19f4808fd049d847c83cc4918,0x55aab155a94554aa5542a754ca956b29e546a893d279542a814fa9e53a8994e279536a693aa24532a60fb1f5,0x52ea594aa94526a4948a1a520a3d0da1a48c854ff99d51ca355ba1c56c84d0b99f514a253799f47c83cc4918,0x5b6ab155a945b2b61542a754cac15229e55eab93d279542a814fa9e53a8994e279536a693aa24532a60fb1f5,
  0x5baa59752965f8a4941a1c5f6a3d3921c48c8550119f506a3573a1c5cc84d0119f514a253799f47c83cc4918,0x5eaab17a2965e6bc978af054ca957729e55eab93d2795daa817629e5d68993d279536a693aa24532a60fb1f5,0x60cbe58430760cc1582294588c0d4aa94582a3d5a21a604c05802965fea356921c5fcbf573a1c572a250119f,0x630c458cb07630c5d8b315628c4d8929455aa9578af0622c4187aac61ca8186af0618c2d7629e614c253d279,
  0x52ea594aa96526b4d48a1c520b450da1c4c49850119f51ca354621c51684d2b19f514a253799f47c83cc4918,0x594b416429659eb39542a7588b79612cc5bab4541a1c580b355f2cc5c09496921c576ae93fa51572a250119f,0x60cbe5842f960cc1582296588c0d4aa96582a3d41a1c604c05802965fea356921c5fcbf573a1c572a250119f,0x630c458caf9630c5d8b315628c71892ac636c6978af0622c4187aac61ca8186af0618c2d7629e614c253d279,
  0x56a95541a1c56ab2d41a1c5669a1592514c49850119f50094958a514a47650119f4808fd049d847c83cc4918,0x50a93941a1c50aa115a21a50492140a424c49850119f5c291158a42488764ff99f4bc974fd9ca47c83cc4918,0x56a95541a1c56ab2d41a1c50492140a424c49850119f50091158a424a47650119f4bc974fd9ca47c83cc4918,0x52ea594aa94526b4d48a1c520a3d0da1a4c49850119f51ca355ba1c56c84d0b99f514a253799f47c83cc4918,
  0x594b256429459eb39542a7588b0d612bd5bab4541a1c640afd8fabd57894948a1c63cc7558a42572a250119f,0x594b256fa9659eb39542a7588b0d612bd5bab4541a1c640afd5f2bd57894948a1c63cc7558a42572a250119f,0x52ea594aa96526b4d48a1c520b450da1c4c49850119f51ca355ba1c56c84d0b99f514a253799f47c83cc4918,0x55aab155a96554b6162aa754cac15229e55eab93d279542a814fa9e5ca8994e279536a693aa24532a60fb1f5,
  0x5b6ab155a945b2b61542a75aeac16b29e55eab93d279542a8190a9e53a8994e279536a693aa24532a60fb1f5,0x5b6ab155a965b2b61542a75aeac16b29e55eab93d279542a814fa9e53a8994e279536a693aa24532a60fb1f5,0x594b416429659eb39542a7588b79612cc5bab4541a1c580b355f2cc57894948a1c576ae93fa51572a250119f,0x49e95531a1c4a894d1722d49292123a424c49850119f48a94933a514d27652b19f4808fd049d847c83cc4918,
  0x56a95541a1c50aa1141a1c5669a1592514c49850119f5009113fa514887310119f4808fd049d847c83cc4918,0x5b6ab155a945b2b61542a75aeac16b29e55eab93d279542a814fa9e53a8994e279536a693aa24532a60fb1f5,0x594b256429658eb3962aa7588b0d612bd582a3d5a21a580afd5f2bd57891148a1a576ae93fa51572a250119f,0x594b416429659eb39542a7588b0d612bd5bab4541a1c580b355f2cc57894948a1c576ae93fa51572a250119f,
  0x64ab417ca965f4a1583a94648b7991acc5bab4541a1c5a0afd912bd57e9115a21a576ae93fa51572a250119f,0x64ab417ca965f4a1583a94648b7991acc5bab4541a1c5a0b35912cc57e9495a21c576ae93fa51572a250119f,0x64ab417ca9664aad57ca96648b7991acc5bab4541a1c5a0b357b2cc59a94941a1c576ae93fa51572a250119f,0x594b416fa9659eb39542a7588b79612cc5bab4541a1c580b355f2cc5c09496921c576ae93fa51572a250119f,
  0x56a95541a1c56ab2d41a1c5049a140a514c49850119f5009493fa514a47650119f4808fd049d847c83cc4918,0x5f4b257ca965f4a157ca9660ea517babd582a3d41a1c592afd912bd57e91141a1c63cc7558a42572a250119f,0x5f4b417ca965f4a157ca965f0b0d7babd582a3d41a1c5a0b357b2cc59a94941a1c576ae93fa51572a250119f,0x5f4b257ca965f4a157ca965f0b0d7babd582a3d41a1c592afd912bd57e91141a1c63cc7558a42572a250119f,
  0x594b256429459eb39542a760eb0d4a2bd582a3d5a21a580afd5f2bd5c09496921c63cc7558a42572a250119f,0x56a95541a1c50ab2d5a21c5669a1592514c49850119f5009493fa514a47650119f4808fd049d847c83cc4918,0x594b256fa9659eb39542a7588b0d612bd582a3d5a21a580afd6e2cc5789116921c576ae93fa51572a250119f,0x594b256429459eb39542a7588b0d612bd5bab4541a1c580afd5f2bd5c09496921c63cc7558a42572a250119f,
  0x5f4b257ca965f4a157ca965f0b0d7babd5bab4541a1c592afd912bd57e91141a1c63cc7558a42572a250119f,0x650be584307650c9d93296588c0d4aa945bab4541a1c604c05802965fea356921c5fcbf573a1c572a250119f,0x654c458cb07654ca58b315628c4d89294636c6978af0622c4187aac61ca8186af0618c2d7629e614c253d279,0x650be5842f9650c9d93296588cad4aa965bab4541a1c604c05802965fea356921c5fcbf573a1c572a250119f,
  0x654c45972f9654ca58b31565ac71962ac636c6978af0622c4187aac61ca8186af0618c2d7629e614c253d279,0x64ab417ca9664aad57ca965f0b0d91acc5bab4541a1c5a0b357b2cc59a94941a1c576ae93fa51572a250119f,0x60cbe5842f960ec1582296588c0d4aa96582a3d41a1c604c059829665ea3548a1c5fcbf573a1c572a250119f,0x630c458caf9630c5d83b15628c71892ac636c6978af0622c4187aac662a8186af0618c2d7629e614c253d279,
  0x5f4b417ca965f4ad583a965f0b797bacc5bab4541a1c5a0b357b2cc57e94941a1c576ae93fa51572a250119f,0x668be59aaf9668c9d7ca96648cad752965bab4541a1c5f2c0599a96664a3541a1c5fcbf573a1c572a250119f,0x678c459eaf9678ced88b3a672c719c2ac636c6978af0622c419baac66ca8178af0618c2d7629e614c253d279,0x650be5842f960cc9d93296588cad4aa965bab4541a1c604c05802965fea356921c5fcbf573a1c572a250119f,
  0x64ab417ca9664aad57ca96648b7991acc5bab4541a1c5a0b35912cc59a94941a1c576ae93fa51572a250119f,0xba1302d038684d042d0380b21142c03f0860cc138160aed002b03f67ecf81381607a0f0108200760ac0700b,0x698d2c400690fe1f83e87c694d25a40ab68ed19a28a70e6d1038870686d00330380dc1b42b03f0d817813816,0xd61a5a80af0d019c3303869ed39a68a70860cc138160c6188308380c00c01a8160be178278160760ac0700b,
  0x104220400690fe1f83e87c6a6d49a88ab10e1902d0380e62183887010a104330380dc1b42b03f0d817813816,0x12e2204a0696acd544a0691262484887010e1902d038120d10478706a8d002d0380dc1b42b03f0d817813816,0x14c295ac91f144284500696b0d5da80af10e1902d03813a2704d86913418833038132260450380d817813816,0x6d8309b591f1d43845f0bd6d4da5b40b36ced99b28af6c8d8db10b36c2d81af8af6bcd75ae0ab6b6d69a28a7,
  0x6e41a4350696e219db80380ca1901c8380860cc138160c6189b78386dc0c1b68160be178278160760ac0700b,0x104221ba0690fe1f83e87c0f62483c87010e1902d0380e6219b9870686105b80380dc1b42b03f0d817813816,0x6f6221bd0696f2de1b28af1262484887010e1902d0386eed81ae0ab6ecdd5a28a70dc1b42b03f0d817813816,0x700294520a56fe285bf06913e3403506910e1902d03813a271be8696f8189b8038132260450380d817813816,
  0x6d8309c20a5706385c10bd6d4da5b40b36ced99b28af702d8db10b36c2d81af8af1ac354478701a82602d038,0x700295ac91f6fe285bf0696b0d5da80af10e1902d03813a271be8696f8189b8038132260450380d817813816,0x1ca3adc20a51d43845f0bd712e21c38b31d23404a0691b63a1c30e770a219bf0691ac354478701a82602d038,0x7223adc80a571ee39c691f1ec3d47a0e71d23404a069718d8dc58b3714d81b28af1ac354478701a82602d038,
  0x7223adc80a571ee39c691f1ec3d47a0e71d23404a0691e63a1ca0e7726219c90691ac354478701a82602d038,0x11c1a446869732e602d03872ed382903872ce54138160b4188450381120c0138160be178278160760ac0700b,0x6acd2c4a0696acd544a069736d4848870734d382d038120d10478706a8d002d0380dc1b42b03f0d817813816,0x700294520a56fee70500696b0d5c35069734d382d03813a2704d86913418833038132260450380d817813816,
  0x6d8308828a573ce745f0bd6d4da5b40b36ced99b28af1b6e4c818e770ad10500691ac354478701a82602d038,0x700e91d191f744e85af8af740d99cf8af68ed19a28a713a2704d86913418833038132260450380d817813816,0x1ca3ac828a51d43845f0bd6d4da5b40b36ced99b28af1b63a0818e720c218500691ac354478701a82602d038,0x1e2294780a574ce704a06974ad5c46869734d382d038128270768691d81882d038132260450380d817813816,
  0x7563087d0a5756ea87d0a5752e207a0e7750d5c4a0691e6e4c848e774ed104a0691ac354478701a82602d038,0x766ec9d897c760ebdd711f75aeb1d191f6ced99b28af22043c870a521a2705006921842c768691a82602d038,0x7844c5e097c780efc9692c77cef5de12271a47dc691f776ee9dc922770d8dd711f76eed9c58b376aed1b28af,0x1ca3adc20a51d43845f0bd1be3d46e8e71d23404a0691b63a1c30e770a219bf0691ac354478701a82602d038,
  0x756309c80a571ee39c691f752e207a0e7750d5c4a069718d8dc58b3714d81b28af1ac354478701a82602d038,0x7664608b918792f21e38a578cf14520a5750d5c4a06922043de20a5786271bf06921842c768691a82602d038,0x7a04c5e7918780efde712c79af31de122796eb1c691f794ee9dc922770d8dd711f2704dc848e726c42c4a069,0x766ec9d897c760ebdd711f75aeb1d191f6ced99b28af22043de20a5786271bf06921842c768691a82602d038,
  0x28e535e791829852c9692c79af31de122796eb1c691f27a529e91497a23a1e38a52704dc848e726c42c4a069,0x7664608b9187a6f21e38a578cf14520a5750d5c4a06922043c870a521a2705006921842c768691a82602d038,0x6d8308828a51d43845f0bd6d4da5b40b36ced99b28af1b6e4c818e770ad10500691ac354478701a82602d038,0x12e2204a06912e3984a069736d49ec8ab10e1902d038120d11ec0ab10c1042d0387aef59eabd40d817813816,
  0x6d8309b591f1d43845f0bd712e21c38b31d23404a0691b6e4dee0b320c218500697b6f69ec0ab1a82602d038,0x7563087d0a5756ea87d0a5752e21ef8b31d23404a0697bce4dee8b374ed104a0697b6f69ec0ab1a82602d038,0x2b4461f017c2b2560ab8a578cf15ac91f1d23404a06922043c870a521a2705006921842c768691a82602d038,0x7a04c5e097c29852c9692c77cef5c691f796eb1c691f776ee9dc922770d8dd711f76eed9c58b376aed1b28af,
  0x756309c80a571ee39c691f752e21ef8b3750d5db28af7bcd8dc58b3714d81b28af7b6f69ec0ab7c4f85a28a7,0x7664608b9187a6561e38a52245a4520a51d23404a06922043de20a5786271bf06921842c768691a82602d038,0x7844c5e79187d252de712c7d0f30be122796eb1c691f776ee9dc9227ced8dd711f7ccf95ee8b37c8f8db28af,0x1f63ac7d0a51f65207d0a5752e21ef8b31d23404a0691e6e4dee8b31d02184a0697b6f69ec0ab1a82602d038,
  0x766461f017c7a6561e38a578cf15ac91f1d23404a06922043de20a5786271bf06921842c768691a82602d038,0x7a04c5e097c29852c9692c7dcfb5f61222e05a47d0a5776fadf51227a23a1e38a57ccf95ee8b326c42c4a069,0x7f24c5fc1187eefd9fa97c7e8fb5f99227e4f15c691f7e2ee9f81227ded8dc691f7ccf95ee8b37c8f8db28af,0x7f24c5fc1187eefd9fa97c7e8fb5f99222e05a47d0a57e2fadfd9227d63a1fd0a57ccf95ee8b326c42c4a069,
  0x7664608b9187a6f20ab8a578cf14520a5750d5c4a06922043c870a521a2705006921842c768691a82602d038,0x7a04c4c5918780efc9692c79af31de122796eb1c691f27afacc51497a2e4cab8a52704dc848e726c42c4a069,0x7a04c5e097c29852c9692c7d0f30be122796eb1c691f27afadfe1223183a0ab8a57ccf95ee8b326c42c4a069,0x2ec460ba9187fcf207d0a57faf14780a5750d5c4a0691f443cb90a52e22704a06921842c768691a82602d038,
  0x7f24c4c49187f3004c4918800ef5f99227e4f147d0a57e2fadfd9227fee4c7d0a57ccf95ee8b326c42c4a069,0x813022039f580d0160217c807009d897c796eb1c691f32e658ca91832843cab8a5326648b90a526c42c4a069,0x82e6d60b1f582b050d89b0827049fa97c7ea5f1fa97c823042079a781ceea0217c81b031f8122817029c691f,0x28e535e791829852c9692c2826dc9f9492e05a47d0a527a529e91497a23a1e38a52704dc848e726c42c4a069,
  0x81267ccf19f83d0760e1188370688b9187e4f147d0a532e65a0c91883043de38a5326648b90a526c42c4a069,0x82e6d61419f82b052139b084d094fa9a7849009fa97c823042079a7846eea0217c845085fd92284107dc691f,0x7664608b9187a6561e38a52245a4520a51d23404a06922043c870a521a2705006921842c768691a82602d038,0x28e535e791829852c9692c2826dc9f9492e05a47d0a527a529e91493183a0ab8a52704dc848e726c42c4a069,
  0x7f24c4c49187f3004c49187e8fb5f99227e4f147d0a57e2fadfd9227fee4c7d0a57ccf95ee8b326c42c4a069,0x81267ccf19f8530760e1188370688b9187e4f147d0a532e658ca91832843cab8a5326648b90a526c42c4a069,0x82e6d61419f82b050d89b084d094fa9a7849009fa97c8230b2159a7854fae0217c845085fd92284107dc691f,0x1ca3ac828a51d43845f0bd712e21c38b31d23404a0691b63a0818e720c218500691ac354478701a82602d038,
  0x1f63ac7d0a5756ea87d0a51ec3d47a0e71d23404a0691e6e4c848e774ed104a0691ac354478701a82602d038,0x7a04c5e097c29852c9692c79af31de122796eb1c691f776ee9dc922770d8dd711f76eed9c58b376aed1b28af,0x700295ac8a36fe409af88413e3403506910e1902d03813b0c2178846f90ba16874132260450380d817813816,0x1ca3adc20a51d43845f0bd1be3d46e8e71d23404a0691b6369ee0d870a1c9af8841ac354478701a82602d038,
  0x766461f01167a6451d70a32245a4520a51d23404a0692210ca188a37870c1af88421842c768691a82602d038,0x7a04c5e091678050dc68a379af31de122796eb1c691f794ee9dc922770d8dd711f2704dc848e726c42c4a069,0x866459f017c7a6451d70a378cf15ac91f1d23404a0692210ca188a37870c1af88421842c768691a82602d038,0x7a0519e091629852c9692c7dcfb5f61222e05a47d0a527a4f1fe13a7a2369d70a32704dc848e726c42c4a069,
  0x86a535fc1187eefd9fa97c3866dce11492e05a47d0a5868ee9f81227ded8dc691f2704dc848e726c42c4a069,0x86a535fc1187eefd9fa97c3866dce11492e05a47d0a53824f1fd93a7fe369c68a32704dc848e726c42c4a069,0x7f24c4c49187f3004c49187e8fb4e11497e4f147d0a5382face29497fee4c7d0a52704dc848e726c42c4a069,0x2ec460ba9182e85607d0a586c444780a51d23404a0691f443cb90a52e22704a06921842c768691a82602d038,
  0x7f2518c49187f3004c49187e8fb4e11497e4f147d0a53824f0e294986e3687d0a52704dc848e726c42c4a069,0x28e535e791829852c9692c2826dc9f9492e05a47d0a527a4f1fe13a7a2369d70a32704dc848e726c42c4a069,0x7f24c5fc1187eefd9fa97c7e8fb4e11497e4f147d0a5868ee9f81227ded8dc691f2704dc848e726c42c4a069,0x8786761d99d87445a021168370688b9187e4f147d0a532f0e61c1168310c9d70a3326648b90a526c42c4a069,
  0x8806d60b19d82b051fa91687f0961f1a7849009fa97c87b042079a781ceea0217c39071ce294938c6487d0a5,0x8786761d99d853076021168370688b9187e4f147d0a532f0e6211163710ca208a3326648b90a526c42c4a069,0x8807560b19d3b6768d89b087f0961f1a7849009fa97c39a732159ca8544f20211639071ce294938c6487d0a5,0x7a04c4c591829852c9692c79af31de122796eb1c691f27afacc51497a2e4cab8a52704dc848e726c42c4a069,
  0x7a04c5e097c29852c9692c7dcfb5f61222e05a47d0a527afadfe1223183a0ab8a57ccf95ee8b326c42c4a069,0x7f24c4c49187f3004c49187e8fb5f99222e05a47d0a57e2fadfd9227fee4c7d0a57ccf95ee8b326c42c4a069,0x3c067e1d9f53be778ee918837069f017c2e05a47d0a532e658ca91832843cab8a5326648b90a526c42c4a069,0x8806d60b1f53b6768d89b0827049fa97c849009fa97c823042079a781ceea0217c81b031f8122817029c691f,
  0x81267e1d99d85266e021163327908b9182e05a47d0a532f0e61c1168310c9d70a3326648b90a526c42c4a069,0x82e6d60b19d82a749fa91684d094fa9a7849009fa97c888676079a788645a0217c845085fd92284107dc691f,0x388534c491838875cc49187e8fb5f99222e05a47d0a5382fadfd9222943a07d0a57ccf95ee8b326c42c4a069,0x8786761d9f585266e02116837069f017c2e05a47d0a532f0e61c1168310c9d70a3326648b90a526c42c4a069,
  0x8806d60b1f53b6768d89b089111e231a73d2790c4918888676229168544f202116845085fd92238c6487d0a5,0x8a66d62919f8a3142279f589d11e269a7899069fa97c897042251a7892ee9fa97c845085fd92284107dc691f,0x8a66d62919f8a3142279f589d11e269a73d2790c49188970b22a9a78a84f1fa916845085fd92238c6487d0a5,0x81267ccf19f853074ee9188370688b9187e4f147d0a532e658ca91832843cab8a5326648b90a526c42c4a069,
  0x8806d50219f82b050d89b087f0961f1a7849009fa97c39b0b1019d8854facee91839071ce294938c6487d0a5,0x388534c491838875cc49188ae6de2b1492e05a47d0a5382528e29492943a07d0a52704dc848e726c42c4a069,0x3de67cf719f8b3074c49188b1068ba9187e4f147d0a5312658f59183d443c7d0a5326648b90a526c42c4a069,0x8a66d50119f8a716d0119f8b504a269a7899068c49188970b22a9a78a8facc4918845085fd92238c6487d0a5,
  0x3de67cf719f3da778c49188b8660ba9182e05a47d0a5312658f59183d443c7d0a5326648b90a526c42c4a069,0x8a67550119f8a716d0119f89d11e269a7899068c4918414731049d88ba4f0c491839071ce294938c6487d0a5,0x8c0518c49188c061cc49188be500e11498bc4447d0a53824f0e294986e3687d0a52704dc848e726c42c4a069,0x3c067ccf19f85266cee9183327908b9182e05a47d0a532e658ca91832843cab8a5326648b90a526c42c4a069,
  0x8807550219f8c6748d89b0890742231ca8c46623091639a731019d88544f0ee91839071ce294938c6487d0a5,0x8786761d99d85266e02116836661f01162e05a47d0a532f0e6211163710ca208a3326648b90a526c42c4a069,0x8807560b19d3b6768d89b0890742231ca3d2790c491839a732159ca3924f2331168ca7963213a38c6487d0a5,0x8a66d50119f8a716d0119f89d11e269a7899068c49188970b22a9a78a8facc4918845085fd92238c6487d0a5,
  0x8a67550119f8a716d0119f89c742269ca3d2790c4918414731049d88ba4f0c491839071ce294938c6487d0a5,0x7a04c5e79187d252de712c79af31de122796eb1c691f794ee9dc922770d8dd711f2704dc848e726c42c4a069,0x28e535e791829852c9692c7dcfb5f61222e05a47d0a527a529e91497a23a1e38a52704dc848e726c42c4a069,0x86a535fc1187eefd9fa97c3866dce11492e05a47d0a538252a339497d63a1fd0a52704dc848e726c42c4a069,
  0x28e534c591829852c9692c79af31de122796eb1c691f27a528c51493183a0ab8a52704dc848e726c42c4a069,0x82e6d60b1f582b050d89b082704a1f1a77ea5f1fa97c823042079a781ceea0217c81b031f8122817029c691f,0x8806d61419f82b052139b087f0961f1a7849009fa97c87b042079a781ceea0217c39071ce294938c6487d0a5,0x813022039f580d0160217c807009d897c796eb1c691f32e65a0c91883043de38a5326648b90a526c42c4a069,
  0x3ac7721419f3b6768d89b087f0961f1a7849009fa97c39a766341d885452a0e11839071ce294938c6487d0a5,0x28e534c591829852c9692c2826dc9f9492e05a47d0a527a528c51497a23a0ab8a52704dc848e726c42c4a069,0x81267e1d9f585277a0e118837069f017c2e05a47d0a532e65a0c91883043de38a5326648b90a526c42c4a069,0x8806d60b1f53b6768d89b089111e231a73d2790c49188230b2349a785452a0e118845085fd92238c6487d0a5,
  0x8806d50219f3b6768d89b089111e231a73d2790c49188230b2159a785452a0e118845085fd92238c6487d0a5,0x8806d60b1f53b6768d89b084d094fa9a7849009fa97c39b0b2159a7418528ee918845085fd92238c6487d0a5,0x8e31c237a798dd1b6361f58d71aa039f5849009fa97c42884d0919f422658ee91842083cf591838c6487d0a5,0x9008ca3fa798fd1f63e22d8f71ea279f589e7d6279f58f31e23ba248ed042361f58eb1d2251a78e71c9fa97c,
  0x81267ccf19f85277a0e1183327908b9182e05a47d0a532e65a0c91883043de38a5326648b90a526c42c4a069,0x3ac7721419f3b6768d89b03a282ce79d83d2790c491839a766341d885452a0e11839071ce294938c6487d0a5,0x3c067ccf19f852778ee9183327908b9182e05a47d0a532e658ca91832843cab8a5326648b90a526c42c4a069,0x3ac7710219f3b6768d89b03a282ce79d83d2790c491839a765019d8854528ee91839071ce294938c6487d0a5,
  0x81267ccf19f85277a0e1183327908b9182e05a47d0a532e658ca91832843cab8a5326648b90a526c42c4a069,0x3ac7721419f3b6768d89b03a282ce79d83d2790c491839a766341d8418528ee91839071ce294938c6487d0a5,0x8e28724321c90b2124199f905204cf19f899068c491842884d0919f422658ee91842083cf591838c6487d0a5,0x9008ca48a1c8fd1f63e22d92123d3ca2491d1aa279f58f3236462249170b2361f59152262a9a791121dfa97c,
  0x28e534c591829852c9692c7dcfb5f61222e05a47d0a527a528c51493183a0ab8a52704dc848e726c42c4a069,0x388534c49187f3004c49183866dce11492e05a47d0a5382face29497fee4c7d0a52704dc848e726c42c4a069,0x8806d60b1f53b6768d89b087f0961f1a7849009fa97c823042079a781ceea0217c81b031f8122817029c691f,0x8806d60b19d82a749fa91687f0961f1a7849009fa97c87b042079a781ceea0217c39071ce294938c6487d0a5,
  0x8807560b19d3b6768d89b089111e231a73d2790c491839a732159ca8544f20211639071ce294938c6487d0a5,0x9267722919f8a3142279f547282d1c1d83d2790c4918925042251a7892ee9fa97c39071ce294938c6487d0a5,0x9267722919f8a3142279f547282d1c1d83d2790c49184147322a9ca8a84f1fa91639071ce294938c6487d0a5,0x8a66d50119f8a716d0119f89d11d1c1d8899068c49184150b1049d88a8facc491839071ce294938c6487d0a5,
  0x8a67550119f8a716d0119f89d11d1c1d8899068c4918414731049d88ba4f0c491839071ce294938c6487d0a5,0x3ac7721419f3b6768d89b03a282ce79d83d2790c491839a732159ca8544f20211639071ce294938c6487d0a5,0x8a66d62919f8a3142279f589d11d1c1d8899068c4918925042251a7892ee9fa97c39071ce294938c6487d0a5,0x93286a4c21a92e6763619d905204cf19f899068c491842925a4a99d9290e60211642083cf591838c6487d0a5,
  0x93a8ca3fa1a8fd1f62799d93923e4da2491d1aa279f59351e23ba248ed042361f54808fd049d847c83cc4918,0x93286a4c21a90b2123619d905204cf19f899068c491842925a4f19d4770e63311642083cf591838c6487d0a5,0x93a93a3fa1a93e94e3e22d93923e4da2491d1aa279f548a912462429167323619d4808fd049d847c83cc4918,0x8806d50219f3b6768d89b087f0961f1a7849009fa97c39b0b1019d8854facee91839071ce294938c6487d0a5,
  0x8806d60b1f53b6768d89b089111e231a73d2790c491839b0b2159a7418528ee918845085fd92238c6487d0a5,0x8a66d50119f8a716d0119f89d11e269a73d2790c49188970b22a9a78a8facc4918845085fd92238c6487d0a5,0x9408724c2794b095d2b19f9052061d9f53d2790c491842884d0919f422658ee91842083cf591838c6487d0a5,0x93a8ca3fa7993e94e3e22d8f71ea279f591d1aa279f58f31e23ba248ed042361f58eb1d2251a78e71c9fa97c,
  0x3ac7710219f3b6768d89b03a282ce79d83d2790c491839a731019d88544f0ee91839071ce294938c6487d0a5,0x4747710119f4749410119f89d11e269a73d2790c49184150b22a9a73b2528c4918845085fd92238c6487d0a5,0x93286a4c27990a8623619d9052061d9f53d2790c491842925a4a99d9290e60211642083cf591838c6487d0a5,0x93a8ca3fa7993e94e3e22d94b29251a244c49850119f94486a5099d9167323619d9152262a9a747c83cc4918,
  0x9408724321c4b095d2b19f42c984cf19f3d2790c491842884d0919f422658ee91842083cf591838c6487d0a5,0x93a8ca5321c93e94e3e22d94b29251a244c49850119f8f3236462249167323619d9152262a9a747c83cc4918,0x4747710119f4749410119f89d11d1c1d83d2790c4918414765049d83b2528c491839071ce294938c6487d0a5,0x9408724321c4b095d2b19f904854cf19f3d2790c491842884d0919f422658ee91842083cf591838c6487d0a5,
  0x93a93a5321c93e94e3e22d94b29251a2494f2050119f48a91133a514827312b19f4808fd049d847c83cc4918,0x9527550119f9528010119f9507411c1d88c4660c4918414731049d88ba4f0c491839071ce294938c6487d0a5,0x9408724321c90a8612b19f42c984cf19f3d2790c491842884d0919f422658ee91842083cf591838c6487d0a5,0x93a93a5321c95892e3e22d94a92251a429568565519d48a91133a519167312b19f4808fd049d847c83cc4918,
  0x93286a4c21a90a8623619d9048561d99d3d2790c491842925a4f19d4770e63311642083cf591838c6487d0a5,0x93a93a3fa1a93e94e3e22d94a92251a424c49850119f48a912462424827325799d95c976569ca47c83cc4918,0x93a93a5321c93e94e3e22d94a92251a424c49850119f48a91133a514827312b19f4808fd049d847c83cc4918,0x82e6d61419f96076a139b084d094fa9a7849009fa97c823042079a7846eea0217c845085fd92284107dc691f,
  0x8a66d62919f8a3142279f589d11e269a73d2790c49188970b22a9a785852a58918845085fd92238c6487d0a5,0x8e28724321c9672124199f905204cf19f899068c491842884e5919f92865a0e11842083cf591838c6487d0a5,0x9008ca48a1c8fd1f65aa2d92123d3ca2491d1aa279f58f31e23ba24969042361f59152262a9a791121dfa97c,0x3c067ccf19f3be778ee9188366608b9182e05a47d0a532e658ca91832843cab8a5326648b90a526c42c4a069,
  0x8807550219f3b6768d89b089111ce79d8899068c491839a731019d83924f0ee91839071ce294938c6487d0a5,0x8e28724c21a90a8623619d42c984cf19f3d2790c491842925a4a99d9290e60211642083cf591838c6487d0a5,0x9008ca3fa1a8fc92e2799d92123d3ca2491d1aa279f594486a3ba2496c676361f59152262a9a791121dfa97c,0x9708725ba1c4e295d0119f4e0984f719f3d2790c491840484d3799f4dc658c491842083cf591838c6487d0a5,
  0x9848ca60a1c9812fe5f27997b2925e22494f206279f59771e25d224973042279f59152262a9a791121dfa97c,0x9848ca60a1c9812fe5f27997b2925e2244c49850119f977236622249867322799d9152262a9a747c83cc4918,0x8e28724321c90b2112b19f905204cf19f899068c491842884d0919f422658ee91842083cf591838c6487d0a5,0x93a8ca5321c8fd1f63e22d93923e4da2491d1aa279f548b23533a519170b12b19f4808fd049d847c83cc4918,
  0x9848ca62a1c98531a62a1c97b2925e22494f2050119f977236622249870b10119f9152262a9a747c83cc4918,0x98493a62a1c98531a62a1c97a9225e2424c49850119f5009113fa5198e7310119f4808fd049d847c83cc4918,0x8806d61419f96076a139b087f0961f1a7849009fa97c87b042079a781ceea0217c39071ce294938c6487d0a5,0x3ac7721419f3b6768d89b089111e231a73d2790c491839a766341d885452a0e11839071ce294938c6487d0a5,
  0x9267722919f8a3142279f547282d1c1d83d2790c4918414766641d885852a5891839071ce294938c6487d0a5,0x3ac7710219f3b6768d89b087f0961f1a7849009fa97c39a765019d8418528ee91839071ce294938c6487d0a5,0x9008ca3fa798fd1f63e22d8f71ea4da2489e7d6279f58f31e23ba248ed042361f58eb1d2251a78e71c9fa97c,0x93a8ca48a1c8fd1f65aa2d93923e4da2491d1aa279f59351e23ba248ed042361f54808fd049d847c83cc4918,
  0x8e31c237a798dd1b6361f58d71aa039f5849009fa97c42884e5919f92865a0e11842083cf591838c6487d0a5,0x99495648a1c93e94e3e22d93923e4da2491d1aa279f548a94a64a519167664199f4808fd049d847c83cc4918,0x8e28724c27990a95e4199f9052061d9f53d2790c491842884e5919f92865a0e11842083cf591838c6487d0a5,0x93a8ca3fa7993e94e3e22d94b29251a244c49850119f8f323665a249167664199f9152262a9a747c83cc4918,
  0x93a8ca5321c93e94e3e22d94b29251a244c49850119f8f3236462249167664199f9152262a9a747c83cc4918,0x93a8ca3fa7993e94e3e22d92123d3ca2491d1aa279f548b236462244d27652b19f9152262a9a747c83cc4918,0x9708725ba1c99b2110119f999204f719f899068c491840484d3799f4dc658c491842083cf591838c6487d0a5,0x9848ca62a1c98531a62a1c99d1ea5e22494f2050119f977236622249870b10119f9152262a9a747c83cc4918,
  0x9b53666c4d79ad3566a2799a734a37a7991d1aa279f59a334267a1c51684d2b19f514a253799f47c83cc4918,0x9d93ae754d79d33a273ce69cb3925f27997c9e65f2799c738a70ce09bf1e26a2799bd3765d2249b936e279f5,0x8e28724321c90a95e4199f42c984cf19f3d2790c491842884e5919f92865a0e11842083cf591838c6487d0a5,0x99495648a1c93e94e3e22d9da9a123a514c49850119f48a94a64a519167664199f4808fd049d847c83cc4918,
  0x9408724321c90a95d2b19f42c984cf19f3d2790c491842884d0919f422658ee91842083cf591838c6487d0a5,0x9949565321c93e94e3e22d9da9a123a514c49850119f48a94933a519167652b19f4808fd049d847c83cc4918,0x8e28724321c90a95e4199f42c984cf19f3d2790c491842884d0919f422658ee91842083cf591838c6487d0a5,0x99495648a1c93e94e3e22d9da9a123a514c49850119f48a94a64a514d27652b19f4808fd049d847c83cc4918,
  0x9b53ce7a4f39e53c67821c9df3ba4321c94f2050119f9a334267a1c51684d2b19f514a253799f47c83cc4918,0x9d93ae7fcf39d33a273ce69fd3f66bce09f934a5f2799c73ee7d4e09f32366a2799f13de622249ed3d6279f5,0x3ac7710219f3b6768d89b089111e231a73d2790c491839a765019d8418528ee91839071ce294938c6487d0a5,0x4747710119f8a716d0119f47282d1c1d83d2790c49184150b1049d88a8facc491839071ce294938c6487d0a5,
  0x93a8ca3fa7993e94e3e22d93923e4da2491d1aa279f58f31e23ba248ed042361f58eb1d2251a78e71c9fa97c,0x93a8ca3fa1a8fc92e2799d93923e4da2491d1aa279f59351e23ba248ed042361f54808fd049d847c83cc4918,0x93a93a3fa1a93e94e3e22d94b29251a244c49850119f48a912462429167323619d4808fd049d847c83cc4918,0xa0495660a1c9812fe5f279a029a1592514c49850119fa011e25d224973042279f54808fd049d847c83cc4918,
  0xa0495660a1c9812fe5f279a029a1592514c49850119f500912622429867322799d4808fd049d847c83cc4918,0x93a93a5321c93e94e3e22d94b29123a5194f2050119f48a91133a514827312b19f4808fd049d847c83cc4918,0x99495648a1c93e94e3e22d9da9a123a514c49850119f48a912462429167323619d4808fd049d847c83cc4918,0x9848ca60a1c9812fe5f27997b2915925194f2050119fa011e25d224973042279f54808fd049d847c83cc4918,
  0xa1341e84507a0c86a6a21a9df3ba4321c94f2050119f9a34168221aa0725a3619d514a253799f47c83cc4918,0xa1d3ae755079d33a25f21aa1b3f6864e09f934a5f279a1738a70ce09bf1e26a279a14ae93fa51572a250119f,0x9949565321c93e94e3e22d9da9a123a514c49850119f48a94933a514d27652b19f4808fd049d847c83cc4918,0xa1e95662a1ca1eb2e62a1ca029a1592514c49850119f5009493fa514a47650119f4808fd049d847c83cc4918,
  0xa1341e845079e53c66a21a9df3ba4321c94f2050119f9a34168821a56d25a5799d514a253799f47c83cc4918,0xa1d45a75507a2b45273ce6a1b3f6864e09f934a5f279a2744a7d5119f29126a21aa14ae93fa51572a250119f,0x3ac7710219f3b6768d89b0a3d4768e51ba354668c51739a765019d8418528ee91839071ce294938c6487d0a5,0x9949565321c93e94e3e22d93923e4da24a5b4b295d249354aa94d28a4f49a92d24a4748a90d1ba4147e8c517,
  0x9267722919fa634c295d2447282d1c1d83d2790c491892549a90d1ba5f4ba8c51739071ce294938c6487d0a5,0x9949565321c93e94e3e22da6d4d69a528a5b4b295d249354ce94d288ed4ca92d244808fd049d847c83cc4918,0x9949565321c93e94e3e22d9da9a123a514c49850119f48a912462424d27652b19f4808fd049d847c83cc4918,0xa0495660a1ca794ee9d539a029a1592514c49850119fa014aa9c528a6f49a95d244808fd049d847c83cc4918,
  0xa0495660a1ca794ee9d539a029a1592514c49850119f5009493fa514a47650119f4808fd049d847c83cc4918,0x9949565321c93e94e3e22da6d4d69a528a5b4b295d2448a94933a514d27652b19f4808fd049d847c83cc4918,0xa851c2a0d39a814fe92d24a7d4b29ed24a354668c51742884d0919f422658ee91842083cf591838c6487d0a5,0xa1e95662a1ca1eb2e62a1c97b291592514c49850119f5009493fa514a47650119f4808fd049d847c83cc4918,
  0xa93366a4547a8d516a25399a750ea0d39a5b4b295d249a334267a1c51684d2b19f514a253799f47c83cc4918,0xa1d45aa94f3a2b45273ce6a1b3f6864e09f934a9d539a17546a854fa9d4cea2539a9b5329c528a9752a95d24,0xaae93a60a1caad5569d539aa8921592519568550119fa014ce9c528aa74ca95d244808fd049d847c83cc4918,0xab53ce7a4f39e4a4aaca1cab0b464321c4c49850119f9a334267a1c51684d2b19f514a253799f47c83cc4918,
  0xa1d45aa94f3abf57a73ce6a1b57686511ab950eada1aa17546a854f9bf4cea2539a14ae93fa51572a250119f,0xab53ce7a4f3ac0b4eaca1cab0b464321c4c49850119f9a334267a1c51684d2b19f514a253799f47c83cc4918,0xa1d45aa94f3a2b45273ce6a1b57686511acb5929d539a2744ab1d62ac2912aca1ca14ae93fa51572a250119f,0x388534c49187f261dfa9163866dce11492e05a47d0a5382528e29492943a07d0a52704dc848e726c42c4a069,
  0x3de67cf719f8b266cc49183d8790ba9182e05a47d0a5312658f59183d443c7d0a5326648b90a526c42c4a069,0x4747710119f8a716e2799d47282d1c1d83d2790c4918414765049d83b2528c491839071ce294938c6487d0a5,0xad07710119f8a68022799dace82eb31d83d2790c4918414731049d88a84f0c491839071ce294938c6487d0a5,0x4747710119f4749410119f47282d1c1d83d2790c49184147322a9ca3b2528c491839071ce294938c6487d0a5,
  0x4747710119f4749410119face82eb31d83d2790c4918414765049d83b2528c491839071ce294938c6487d0a5,0x9708725ba1c4e295d0119fad2854f719f3d2790c491840484d3799f4dc658c491842083cf591838c6487d0a5,0x98493a62a1c98531a62a1c97b2925e22494f2050119f5009113fa5198e7310119f4808fd049d847c83cc4918,0x3ac7710219f3b6768d89b03a282ce79d83d2790c491839a766341d8418528ee91839071ce294938c6487d0a5,
  0x4747710119f8a68022799d47282d1c1d83d2790c4918414765049d83b2528c491839071ce294938c6487d0a5,0x9848ca62a1c98531a62a1c97b2915925194f2050119f5012353fa519870b10119f4808fd049d847c83cc4918,0x98493a62a1c98531a62a1c97b2915925194f2050119f5009113fa5198e7310119f4808fd049d847c83cc4918,0x9708725ba1c99a8610119f4e0984f719f3d2790c491840484d3799f4dc658c491842083cf591838c6487d0a5,
  0xa1e95662a1c98531a5f21aa029a1592514c49850119f5009493fa514a47650119f4808fd049d847c83cc4918,0x93a8ca5321c93e94e3e22d93923e4da2491d1aa279f548b23533a519170b12b19f4808fd049d847c83cc4918,0x93a8ca3fa7993e94e3e22d94b29251a244c49850119f48b236462244d27652b19f9152262a9a747c83cc4918,0x9848ca62a1c98531a62a1c97b2925e2244c49850119f977236622249870b10119f9152262a9a747c83cc4918,
  0xab53ce844d7ac0b4eaca1c9df3ba4c2794c49850119f9a334267a1c51684d2b19f514a253799f47c83cc4918,0xa1d3ae754d7a2b45273ce69cb3925f2799f934a5f2799c738a70ce09bf1e26a2799bd3765d2249b936e279f5,0x9949565321c93e94e3e22d9da9a123a514c49850119f48a91133a519167312b19f4808fd049d847c83cc4918,0xa1d3aea94f3a2b45273ce6adb5b2b5ce0ad4b4662a1c9c73ee7d4e09f29126a21a9f13de62224572a250119f,
  0xab53ce7a4f3ac0b4eaca1c9dea3e4321c4c49850119f9a334267a1c51684d2b19f514a253799f47c83cc4918,0xa1d45aa94f3a2b45273ce6adb5b2b5ce0add3ba62a1ca2744ab1d62ac2912aca1ca14ae93fa51572a250119f,0xaae93a62a1caaea1262a1caa8921592519568550119f5009113fa5198e7310119f4808fd049d847c83cc4918,0xa1e95662a1caaea1262a1ca029a1592514c49850119f5009493fa514a47650119f4808fd049d847c83cc4918,
  0xa1d45aa94f3a2b45273ce6adb5beb5d11ad4b4662a1ca2744ab1d62ac2912aca1ca14ae93fa51572a250119f,0x9008ca48a1cae094e5aa2d92123d3ca2491d1aa279f58f31e23ba24969042361f59152262a9a791121dfa97c,0x9848ca60a1c9812fe5f27997b2925e2244c49850119f9772366222491a766b899f9152262a9a747c83cc4918,0x9b53ce7a4f3ae73c67821c9df3ba4321c94f2050119f9a3342b921ca0684e4199f514a253799f47c83cc4918,
  0x9d93ae7fcf39d33a2bace69fd3f66bce09f934a5f2799c738a70ce0ae91e26a2799f13de622249ed3d6279f5,0xaf095662a1c984a125f21aaee9a2bb2514c49850119f5009113fa519867310119f4808fd049d847c83cc4918,0xa1e95662a1ca1eb2e62a1c97b2925e2244c49850119f501236622244a47650119f9152262a9a747c83cc4918,0xa1e95662a1ca1eb2e62a1ca029a1592514c49850119f500912622424a47650119f4808fd049d847c83cc4918,
  0xafb3cebe4f3af6b4e62a1caf4b465ba1c4c49850119f98b342bca1c5cc84d0119f514a253799f47c83cc4918,0xb0f3aec34f3b0b612c1cd7b055b2c0ce0add3ba5f279b0138abfce0afd1e25f2799f13de622249ed3d6279f5,0xb0f3aec34f3b0b612c1cd7b055b2c0ce0ad4b4662a1cb013eec4ce0b109125f21a9f13de62224572a250119f,0x9b53ce7a4f39e53c6aca1c9df3ba4321c94f2050119f9a334267a1c51684d2b19f514a253799f47c83cc4918,
  0xa1d3aea94f39d33a273ce6a1b3f6864e09f934a5f279a273eeb1d629f3236aca1ca14ae93fa51572a250119f,0xa1d45aa94f3abf57a73ce6adb5beb5d11b14a3eada1aa2744ab1d629f2912aca1ca14ae93fa51572a250119f,0xb0f3aec5cf3b0f632c5cf3b055b2c0ce0add3ba62a1cb013eec4ce0b1123662a1c9f13de62224572a250119f,0xb0f45ac5cf3b0f632c5cf3b055bec0d11ad4b4662a1cb1f44ac7562b1a91262a1ca14ae93fa51572a250119f,
  0x93a8ca48a1cae094e5aa2d93923e4da2491d1aa279f59351e23ba248ed042361f54808fd049d847c83cc4918,0x99495648a1c93e94e3e22d94b29251a244c49850119f48a94a64a519167664199f4808fd049d847c83cc4918,0xa0495660a1c9812fe5f279a029a1592514c49850119f50094ac825191a766b899f4808fd049d847c83cc4918,0x9949565321c93e94e3e22d93923e4da2491d1aa279f548a94933a514d27652b19f4808fd049d847c83cc4918,
  0x9d93ae754d79d33a273ce69cb392864e097c9e65f2799c738a70ce09bf1e26a2799bd3765d2249b936e279f5,0xa1d3ae7fcf39d33a2bace6a1b3f6864e09f934a5f279a1738a70ce09bf1e26a279a14ae93fa51572a250119f,0x9b53666c4d79ad3566a2799a734a37a7991d1aa279f59a3342b921ca0684e4199f514a253799f47c83cc4918,0xb2964e7fcf3a2b45273ce6a1b3f6864e09f934a5f279a2764ac8d629f294a7821ca14ae93fa51572a250119f,
  0x9949565321c93e94e3e22d9da9a123a514c49850119f48a94a64a514d27652b19f4808fd049d847c83cc4918,0xa1d3aea94f3a2b45273ce6adb5b2b5ce0ad4b4662a1c9c73ee7d4e09f294a7821c9f13de62224572a250119f,0xa1d3ae754d7a2b45273ce69fd3f66bce09f934a5f279a273ee7d4e0b2a94aaca1c9f13de62224572a250119f,0xafb3cebe4f3b2f3c662a1cb2d3ba5ba1c94f2050119f98b342bca1c5cc84d0119f514a253799f47c83cc4918,
  0xb0f3aec5cf3b0f632c5cf3b31392c0ce0add3ba62a1cb013eec4ce0b1123662a1c9f13de62224572a250119f,0xb4f69ad2da4b4768ad0cd7b4167e6c4d79f934a5f279b3d676ce4f3b37342aca1cb35666bca1c572a250119f,0xb716dedb5a4b6b6d2d9db2b63692c1cd7b0735ec1cd7b616bed75adb5938ad0cd7b576aabfce0b536a25f279,0xab53ce7a4f39e4b4eaca1cab0b464321c4c49850119f9a334267a1c51684d2b19f514a253799f47c83cc4918,
  0xb2964ea94f3a2b45273ce6b776eadcd62ad4b4662a1ca2764ab1d629f294aaca1ca14ae93fa51572a250119f,0x9b53ce7a4f39e4b4e7821cab0b464321c4c49850119f9a334267a1c51684d2b19f514a253799f47c83cc4918,0xb2964e7fcf3a2b45273ce6b776eadcd62ad4b4662a1ca2764ac8d62b2a94aaca1ca14ae93fa51572a250119f,0xb4f706e15c1b816fedf4f3b7b6f27a4f3add3ba62a1cb3d676ce4f3b37342aca1cb35666bca1c572a250119f,
  0xb716dee65c1b6b6d2d9db2b7172ed25adb9567ec1cd7b61726e45adb8f3eed0cd7b8d716c4ce0b8970e5f279,0x388534c4918b9b004c49183866dce11492e05a47d0a5382face29497d6e4c7d0a52704dc848e726c42c4a069,0x3ac6d50219f3b6768d89b0a3d0968e1a7b9f00ae717c39b0b1019d8854facee91839071ce294938c6487d0a5,0x3c067ccf1f53be778ee9183330688b97c2e05a47d0a532e658ca91832843cab8a5326648b90a526c42c4a069,
  0x3ac7710219f3b6768d89b03a311ce79a73d2790c491839a765019d8418528ee91839071ce294938c6487d0a5,0x4747710119fad116d0119f47282d1c1d83d2790c49184150b1049d8858facc491839071ce294938c6487d0a5,0x940872432794b095d2b19f42d204cf1f53d2790c491842884d0919f422658ee91842083cf591838c6487d0a5,0x9948ca48a7993e94e3e22da6d23e9a224bad1aaea9f58f31e2ea2248ed042e99f5ba51d2e89a7ba11cae717c,
  0x9267722919fbb1142ea9f547282d1c1d83d2790c4918925042e89a7baeeeae717c39071ce294938c6487d0a5,0x9948ca48a1cae094e5aa2da6d23e9a224bad1aaea9f59351e2ea2248ed042e99f54808fd049d847c83cc4918,0x8e28724327990a95e4199f42d204cf1f53d2790c491842884e5919f92865a0e11842083cf591838c6487d0a5,0x99495648a1c93e94e3e22d9db29123a244c49850119f48a94a64a519167664199f4808fd049d847c83cc4918,
  0xa0495660a1cbb92feeda79a029a1592514c49850119fa011e2ed224bb3042ea9f54808fd049d847c83cc4918,0xa0495660a1cbb92feeda79a029a1592514c49850119f50094ac825191a766b899f4808fd049d847c83cc4918,0x3de67cf719fbbf074c4918bbd068ba918bbaf147d0a5312658f59183d443c7d0a5326648b90a526c42c4a069,0xad06d50119fad116d0119facf11d1c1d8bc1068c49184150b1049d8858facc491839071ce294938c6487d0a5,
  0x8e28724321c90b2112b19f42d204cf19fbc1068c491842884d0919f422658ee91842083cf591838c6487d0a5,0x9948ca5321cae11f63e22da6d23e9a224bad1aaea9f548b23533a519170b12b19f4808fd049d847c83cc4918,0x8e31c2a0a798dd1b6e99f5a7d1aa9e9f5b9f00ae717c42884d0919f422658ee91842083cf591838c6487d0a5,0x9949565321c93e94e3e22da6d23e9a224bad1aaea9f548a94933a514d27652b19f4808fd049d847c83cc4918,
  0x9708725ba1cbc52110119fbc3204f719fbc1068c491840484d3799f4dc658c491842083cf591838c6487d0a5,0xaf08ca62a1caf131a62a1caef29159251bc72050119f5012353fa5191b0b10119f4808fd049d847c83cc4918,0x9b5366a44d79ad356f22799a734aa0a79bad1aaea9f59a334267a1c51684d2b19f514a253799f47c83cc4918,0x9d93ae7fcd7bd53a273ce69fd392f4ce0bd09e6eda799c738af3ce09bf1e2f2279bcd376ed224bcb36eea9f5,
  0xaf08ca60a1cbb92feeda79aef29159251bc72050119fa011e2ed224bb3042ea9f54808fd049d847c83cc4918,0x9b53ce7a4f3ae73c67821cab13ba4321cbc72050119f9a3342b921ca0684e4199f514a253799f47c83cc4918,0xb293ae7fcf3bd53a2bace6bd93f6f4ce0bd734aeda79a1738af3ce09bf1e2f2279a14ae93fa51572a250119f,0x9b5366a44d79ad356f2279bdb34aa0a79bad1aaea9f59a3342b921ca0684e4199f514a253799f47c83cc4918,
  0xb2964e7fcf3a2b45273ce6bd93f6f4ce0bd734aeda79a2764ac8d629f294a7821ca14ae93fa51572a250119f,0x9b53ce7a4f39e53c67821cab13ba4321cbc72050119f9a334267a1c51684d2b19f514a253799f47c83cc4918,0x9948ca5321c93e94e3e22da6d23e9a224bad1aaea9f548b23533a519170b12b19f4808fd049d847c83cc4918,0x4747710119f4749410119facf11eb31a73d2790c49184150b2641a73b2528c4918bdd0863392238c6487d0a5,
  0x9948ca48a7993e94e3e22d9db29123a244c49850119f48b23664a244d27652b19fbdf226641a747c83cc4918,0xaf08ca62a1caf131a62a1caef292bb2244c49850119f977236c822491b0b10119fbdf226641a747c83cc4918,0xab53ce7a4d7ac0b4eaca1cab13ba432794c49850119f9a334267a1c51684d2b19f514a253799f47c83cc4918,0xb293ae7fcd7a2b45273ce69fd3926ba79bd734aeda799c738af3ce09bf1e2f2279bcd376ed224bcb36eea9f5,
  0xaf08ca60a1cbb92feeda79aef292bb224bc7206b89f59771e2ed224bb3042ea9f5bdf226641a7be121e5897c,0xaf095662a1caf0b2ef8a1caee9a2bb2514c49850119f5009493fa5191a7650119f4808fd049d847c83cc4918,0xa1e95662a1ca1eb2e62a1caef292bb2244c49850119f501236c82244a47650119fbdf226641a747c83cc4918,0xa1e95662a1ca1eb2e62a1ca029a1592514c49850119f50094ac82514a47650119f4808fd049d847c83cc4918,
  0xbf73aec34f3bf5612fccd7bf15b2fbce0bed3baf8a79b0138aface0be91e2eda79be73dec8224be53d6b89f5,0xbf73aec34f3bf5612fccd7bf15b2fbce0ad4b4662a1cb013eefe4e09f694af8a1cbe73dec8224572a250119f,0x9b53ce7a4f39e53c6aca1cab13ba4321cbc72050119f9a334267a1c51684d2b19f514a253799f47c83cc4918,0xb293aea94f3bd53a273ce6bd93f6f4ce0bd734aeda79a273eeb1d629f3236aca1ca14ae93fa51572a250119f,
  0x9b5366a44d79ad356f2279bdb34aa0a79bad1aaea9f59a334267a1c51684d2b19f514a253799f47c83cc4918,0xb293ae7fcd7a2b45273ce69fd3f66bce0bd734aeda79a273eec8ce0b2a94aaca1cbe73dec8224572a250119f,0xafb3cebe4f3bfd3c662a1cbfb3ba5ba1cbc72050119f98b342bca1c5cc84d0119f514a253799f47c83cc4918,0xbf73aec5cf3bf7632c5cf3bff392fbce0bed3ba62a1cb013eefe4e09f723662a1cbe73dec8224572a250119f,
  0xb4f69b00da4b4768b004d7b4167ea44d7bd734aeda79b3d676ce4f3b37342aca1cb35666bca1c572a250119f,0xb716dee65a4c0b6d2d9db2b71692d24d7b4935efccd7b616bf025adb5938b004d7c076aaface0c056a2eda79,0xbf73aec5cf3bf7632c5cf3bf15b2fbce0bed3ba62a1cb013eefe4e09f723662a1cbe73dec8224572a250119f,0xb4f706e15c1b816fedf4f3c0d6f27a4f3bed3ba62a1cb3d676ce4f3b37342aca1cb35666bca1c572a250119f,
  0xb716dee65c1c0b6d2d9db2b7172ed25adc1567efccd7b6172704dadb8f3eedf4d7c11716fe4e0c0f70ef8a79,0x3ac7710219f3b6768d89b089111ce79d8899068c491839a765019d8418528ee91839071ce294938c6487d0a5,0x9949565321c93e94e3e22d94b29251a2494f2050119f48a94933a514d27652b19f4808fd049d847c83cc4918,0xa1341e844d79e4a4a6a21a9df3ba4c2794c49850119f9a34168221aa0725a3619d514a253799f47c83cc4918,
  0xa1d3ae754d7a2b45273ce6adb5b2b5ce0ad4b4662a1cc1941f05a1a9f29126a21a9f13de62224572a250119f,0xa1341e845079e4a4a6a21a9dea3e4c21a4c49850119f9a34168821a56d25a5799d514a253799f47c83cc4918,0xa1d45a75507a2b45273ce6adb5beb5d11ad4b4662a1ca2744a7d511ac291307a1ac1cc7706a42572a250119f,0x9b53ce845079e4a4a6a21aab0b464321c4c49850119f9a34168221aa0725a3619d514a253799f47c83cc4918,
  0x9d93ae755079d357a5f21a9fd3f66bce09f934a5f279c1941e70ce0c2086a6a2799f13de622249ed3d6279f5,0x9949565321c93e94e3e22d94b29123a5194f2050119f48a94933a514d27652b19f4808fd049d847c83cc4918,0x9b53ce844d79e4b4e7821c9df3ba4c2794c49850119f9a3342b921ca0684e4199f514a253799f47c83cc4918,0xa1d3ae754d7a2b45273ce6adb5b2b5ce0ad4b4662a1c9c73ef08ce09f294a7821c9f13de62224572a250119f,
  0xb2964ea94f3a2b45273ce6adb5b2b5ce0add3ba62a1ca2764ab1d62b2a94aaca1ca14ae93fa51572a250119f,0x9b53ce7a4f39e4b4e7821cab0b464321c4c49850119f9a3342b921ca0684e4199f514a253799f47c83cc4918,0xb2964e7fcf3a2b45273ce6b776eadcd62ad4b4662a1ca2764ac8d629f294a7821ca14ae93fa51572a250119f,0xb2964ea94f3a2b45273ce6b776eadcd62ad4b4662a1ca2764ab1d62b2a94aaca1ca14ae93fa51572a250119f,
  0x9949565321c93e94e3e22d94b29251a244c49850119f48a94933a514d27652b19f4808fd049d847c83cc4918,0xa1e95662a1c98531a62a1ca029a1592514c49850119f5012353fa519870b10119f4808fd049d847c83cc4918,0xa1d3ae754d7a2b45273ce6a1b3f6864e09f934a5f2799c738a70ce09bf1e26a2799bd3765d2249b936e279f5,0xa1d3ae755079d357a5f21aa1b3f6864e09f934a5f279a1738a70ce09bf1e26a279a14ae93fa51572a250119f,
  0xa1d45a75507a2b45273ce6adb5b2b5ce0ad4b4662a1ca2744a7d5119f29126a21aa14ae93fa51572a250119f,0xc2b64ec34f3b0b612c1cd7c296eb09d62ad4b4662a1cc2538abfce0afd1e25f279a14ae93fa51572a250119f,0xc2b64ec34f3b0b612c1cd7c296eb09d62ad4b4662a1cb1f44ac4d11b109125f21aa14ae93fa51572a250119f,0xa1d45aa94f3a2b45273ce6adb5b2dcd62add3ba62a1ca2744ab1d62ac2912aca1ca14ae93fa51572a250119f,
  0xc2f64ec5cf3c2f85ac5cf3c296eb09d62ad4b4662a1cb1f64ac7562b2494a62a1ca14ae93fa51572a250119f,0xb2964ea94f3a2b45273ce6a1b3f6864e0acb5929d539a17866a854fc314aaa2539a9b5329c528a9752a95d24,0xb2964ea94f3a2b45273ce6bd986af4d4facb5929d539a17546a854f9bf4cea2539a14ae93fa51572a250119f,0xb2964ea94f3a2b45273ce6b776eadcd62ad4b4662a1ca2744a7d511b2a94aaca1ca14ae93fa51572a250119f,
  0xc2b64ec34f3c3f87b0ed47c296eb09d62ad4b4662a1cc258670e54fc374aa9d539a14ae93fa51572a250119f,0xc2b64ec34f3c3f87b0ed47c296eb09d62ad4b4662a1cb1f64ac7562b2494a62a1ca14ae93fa51572a250119f,0xa93366a4547a8d516a2539bdb592a0d39a5b4b295d249a334267a1c51684d2b19f514a253799f47c83cc4918,0xb2964ea94f3a2b45273ce6bd986af4d4facb5929d539a2764ab1d62b2a94aaca1ca14ae93fa51572a250119f,
  0xa1e95662a1ca1eb2e62a1caee9a2bb2514c49850119f5009493fa514a47650119f4808fd049d847c83cc4918,0xafb3cebe4f3af6b4e62a1cc40a3e5ba1c4c49850119f98b342bca1c5cc84d0119f514a253799f47c83cc4918,0xb0f45ac5cf3b0f632c5cf3b055b2c0ce0add3ba62a1cb1f44ac7562b1a91262a1ca14ae93fa51572a250119f,0xa1e95662a1c984a125f21aa029a1592514c49850119f5009493fa514a47650119f4808fd049d847c83cc4918,
  0xa1d3aea94f3a2b45273ce6a1b3f6864e09f934a5f279a273eeb1d629f3236aca1ca14ae93fa51572a250119f,0xa1d3ae754d7a2b45273ce6adb5b2b5ce0ad4b4662a1ca273ee7d4e0b2a94aaca1c9f13de62224572a250119f,0xb0f3aec5cf3b0f632c5cf3b055b2c0ce0ad4b4662a1cb013eec4ce0b1123662a1c9f13de62224572a250119f,0xc4b707125a4c4788b10cf3b7b6f2844d7ad4b4662a1cb3d676ce4f3b37342aca1cb35666bca1c572a250119f,
  0xc516dedb5a4c4f89ad9db2b63692c1cd7b9567ec1cd7b616bed75adb5938ad0cd7b576aabfce0b536a25f279,0xb2964ea94f3a2b45273ce6b776eadcd62ad4b4662a1ca2744ab1d629f2912aca1ca14ae93fa51572a250119f,0xc4b706e15c1c4788b10cf3c0d8a67a4f3ad4b4662a1cb3d676ce4f3b37342aca1cb35666bca1c572a250119f,0xc516df17dc1c4f89ad9db2c5d8b7165adc578a6c5cf3b61726e45adb8f44ad0d07b8d716c4ce0c5566662a1c,
  0xc2f64ec5cf3c2f85ac5cf3b055b309d62ad4b4662a1cb1f64ac7562b2494a62a1ca14ae93fa51572a250119f,0xc4b706e15c1c4788b10cf3b7b8c27a4f3ad4b4662a1cb3d676ce4f3b37342aca1cb35666bca1c572a250119f,0xc518e717dc1c4f89ad9db2c5d8b7165adc716f2c5cf3c6f8db1ae34c6744b10cf3c658c6c7562c5566662a1c,0xc518e717dc1c4f89ad9db2c5d8ef1663ac578a6c5cf3c6f8db1ae34c6744b10cf3c658c6c7562c5566662a1c,
  0x9d93ae7fcf3bd5452bace69fd3f66bce09f934a5f2799c738a70ce0ae91e26a2799f13de622249ed3d6279f5,0xb0f3aec34f3b0b612c1cd7b055b2c0ce0ad4b4662a1cb013eec4ce09f694af8a1c9f13de62224572a250119f,0xb4f706e15c1c7d6fedf4f3b7b6f27a4f3add3ba62a1cb3d6771ecf3c793427821cb35666bca1c572a250119f,0xb716dee65c1b6b6d3205b2b7172ed25adb9567ec1cd7b616bed75adc7f38ad0cd7b8d716c4ce0b8970e5f279,
  0xbf764ec5cf3b0f906c1d07bf16eafbd62ad4b4662a1cb1f44ac7562b1091262a1ca14ae93fa51572a250119f,0xc2f64ec5cf3c2f85ac5cf3b055b2c0ce0ad4b4662a1cb1f3eec4ce0b2494a62a1c9f13de62224572a250119f,0xc2f64ec5cf3c2f85ac5cf3c296eb09d62ad4b4662a1cb1f44ac4d11b2494a62a1ca14ae93fa51572a250119f,0xc57707235c1c8b88ac5cf3c898a6be4f3ad4b4662a1cb1767721cf3c8534262a1cb35666bca1c572a250119f,
  0xc9d6df26dc1c9992ed8da4c958b724dadc716f2c1cd7b6f6bf245adc8f38ac1cd7b8d716c4ce0b8970e5f279,0xc9d6df26dc1c9992ed8da4c958b724dadc578a6c5cf3b6f727285adc9f44ac1d07b8d716c4ce0c5566662a1c,0xca545ac5cf3ca5906c5cf3ca35bf09d62b14a3e62a1cb1f44ac7562b1a91262a1ca14ae93fa51572a250119f,0xc4b706e15c1b8194f10cf3c0d8a67a4f3ad4b4662a1cb3d676ce4f3b37342aca1cb35666bca1c572a250119f,
  0xc518e717dc1caf95ad9db2c5d8ef1663acab8c32a507c6f8db1ae34b8f44b10cf3c658c6c7562c5566662a1c,0xc9d6df2c5c1c9d7ef2c5c1c958b724dadc716f2c5cf3b6f727285adc9f3eec5cf3b8d716c4ce0c5566662a1c,0xc9d8e72c5c1c9d7ef2c5c1c958ef24e3ac578a6c5cf3cb78db2d634cb344ac5cf3c658c6c7562c5566662a1c,0xb2964e7fcf3a2b45273ce6b776eadcd62ad4b4662a1ca2744a7d5119f29126a21aa14ae93fa51572a250119f,
  0xb0f3aec34f3b0b612c1cd7b055b309d62add3ba62a1cc2538abfce0afd1e25f279a14ae93fa51572a250119f,0xcc197f1265fcbd41ed0d07b7b6f27a4f3add3ba62a1cb3d9772e507c794166a21ab35666bca1c572a250119f,0xc516dedb65fb6b6d2c1d07cc772f315adb9567ec1cd7cc36bed75adb5938ad0cd7c658c6c7562c5566662a1c,0xcc197f1265fb816fed0d07b7b6f27a4f3add3ba62a1cb3d97732d07cc941707a1ab35666bca1c572a250119f,
  0xc518e6db65fc4f89ad9db2cc772f315adb9567ec1cd7c6f8dae463ab8f44ad0d07c658c6c7562c5566662a1c,0xca545ac34f3cd199f0ed47ca35bf09d62b14a3e62a1cc255470e54fccd4ce9d539a14ae93fa51572a250119f,0xc518e717dc1caf95ad9db2cc79bf3163acdd9b72a507cc39b335e6ab5954734d47c658c6c7562c5566662a1c,0xc518e717dc1c4f89ad9db2cc79bf3163ace39c30ed47c6f8db1ae34c6744b10cf3c658c6c7562c5566662a1c,
  0x9949565321c93e94e3e22da6d4d69a528a5b4b295d249354aa94d288ed49a92d244808fd049d847c83cc4918,0xb2964ea94f3a2b45273ce6a1b3f6864e09f934a9d539a17866a854fc314aaa2539a9b5329c528a9752a95d24,0xb2964ea94f3a2b45273ce6bd986af4d4facb5929d539a17866a854f9bf4aaa2539a14ae93fa51572a250119f,0x9b5366a45479ad516f2539bdb592a0d39a5b4b295d249a334267a1c51684d2b19f514a253799f47c83cc4918,
  0xb2964e7fcf3a2b45273ce6bd986af4d4facb5929d539a2764ac8d62b2a94aaca1ca14ae93fa51572a250119f,0xb0f3aec5cf3b0f632c5cf3b055b309d62add3ba62a1cb1f3eec7562b1123662a1ca14ae93fa51572a250119f,0xb0f45ac5cf3b0f632c5cf3b055b309d62add3ba62a1cb1f44ac7562b1a91262a1ca14ae93fa51572a250119f,0xafb3cebe4f3b2ea4a62a1caf4b465ba1c4c49850119f98b342bca1c5cc84d0119f514a253799f47c83cc4918,
  0xc2f64ec5cf3b0f632c1d07c296eb09d62ad4b4662a1cb1f64ac7562b2494a62a1ca14ae93fa51572a250119f,0xc2f64ec5cf3ca5906c5cf3c296eb09d62ad4b4662a1cb1f64ac7562b2494a62a1ca14ae93fa51572a250119f,0xb2964ea94f3a2b45273ce6adb5b2b5ce0ad4b4662a1ca2764ab1d62b2a94aaca1ca14ae93fa51572a250119f,0xb4f706e15c1b816ff10cf3b7b6f27a4f3add3ba62a1cb3d676ce4f3b37342aca1cb35666bca1c572a250119f,
  0xc516df17dc1b6b6d2d9db2cc772f315adb9567ec1cd7c6f7271ae34b8f3ef10cf3c658c6c7562c5566662a1c,0xa1d3ae7fcf3bd5452bace6a1b3f6864e09f934a5f279a1738a70ce09bf1e26a279a14ae93fa51572a250119f,0xb2964e7fcf3a2b45273ce6adb5b2b5ce0ad4b4662a1ca2764ac8d629f294a7821ca14ae93fa51572a250119f,0xc2b64ec34f3b0b612c1cd7c296eb09d62ad4b4662a1cb1f64afe5629f694af8a1ca14ae93fa51572a250119f,
  0xb2964ea94f3a2b45273ce6a1b3f6864e09f934a5f279a2764ab1d62b2a94aaca1ca14ae93fa51572a250119f,0xb716dedb5a4b6b6d2d9db2b63693315adb0735ec1cd7b616bed75adb5938ad0cd7b576aabfce0b536a25f279,0xc516dee65c1b6b6d3205b2cc772f315adb9567ec1cd7cc36bed75adb5938ad0cd7c658c6c7562c5566662a1c,0xb4f69ad2da4b4768ad0cd7b4167e6c4d79f934a5f279b3d6771ecf3c793427821cb35666bca1c572a250119f,
  0xc5196ee65c1c4f89ad9db2cc772f315adb9567ec1cd7c6f9cb04e34b8f64adf4f3c658c6c7562c5566662a1c,0xb2964ea94f3a2b45273ce6b776eadcd62ad4b4662a1ca2764ac8d62b2a94aaca1ca14ae93fa51572a250119f,0xcef69b00e76ceb9d334d47ce79c2a4547acb5929d539b3d676ce4f3b37342aca1cb35666bca1c572a250119f,0xc5196f17dc1c4f89ad9db2cc772f315adb9567f0ed47cc39f735e6acf986734d47cf79eb0e54fcf39e29d539,
  0xc4b706e15c1b8188b10cf3c0d8a67a4f3ad4b4662a1cb3d676ce4f3b37342aca1cb35666bca1c572a250119f,0xc5196f17dc1c4f89ad9db2cc79ff3f66ace39c30ed47cc39f735e6ab5986734d47c658c6c7562c5566662a1c,0xb4f69b00e76b479d300547ce79c2a4547acb5929d539b3d676ce4f3b37342aca1cb35666bca1c572a250119f,0xc5196ee65c1c4f89ad9db2cc79ff3f66ace39c30ed47c6f9cb04e34d0164b10cf3c658c6c7562c5566662a1c,
  0xc5196f17dc1c4f89ad9db2cc79ff3f66ace39c30ed47c6f9cb1ae34d0164b10cf3c658c6c7562c5566662a1c,0x9949565321c93e94e3e22d9db29123a244c49850119f48a94933a514d27652b19f4808fd049d847c83cc4918,0xa1e95662a1caf131a62a1ca029a1592514c49850119f5012353fa5191b0b10119f4808fd049d847c83cc4918,0xb293ae7fcd7a2b45273ce6bd93f6f4ce0bd734aeda799c738af3ce09bf1e2f2279bcd376ed224bcb36eea9f5,
  0xb293ae7fcf3bd5452bace6bd93f6f4ce0bd734aeda79a1738af3ce09bf1e2f2279a14ae93fa51572a250119f,0x9b53ce7a4d79e4b4e7821cab13ba432794c49850119f9a3342b921ca0684e4199f514a253799f47c83cc4918,0xb2964e7fcf3a2b45273ce6b775b2dcce0ad4b4662a1ca2764ac8d629f294a7821ca14ae93fa51572a250119f,0xc2b64ec34f3bf5612fccd7c296eb09d62ad4b4662a1cc2538aface0be91e2eda79a14ae93fa51572a250119f,
  0xc2b64ec34f3bf5612fccd7c296eb09d62ad4b4662a1cb1f64afe5629f694af8a1ca14ae93fa51572a250119f,0xb2964ea94f3a2b45273ce6bd93f6f4ce0bd734aeda79a2764ab1d62b2a94aaca1ca14ae93fa51572a250119f,0xbf73aec5cf3bf7632c5cf3bf15b309d62bed3ba62a1cb1f3eec75629f723662a1ca14ae93fa51572a250119f,0xb716dee65a4c0b6d2d9db2b716933f5adb4935efccd7b616bf025adb5938b004d7c076aaface0c056a2eda79,
  0xbf73aec34f3bf5612fccd7bf15b309d62bed3ba62a1cc2538aface0be91e2eda79a14ae93fa51572a250119f,0xb4f706e15c1c7d6fedf4f3c0d6f27a4f3bed3ba62a1cb3d6771ecf3c793427821cb35666bca1c572a250119f,0xc516dee65c1c0b6d3205b2cc772f3f5adc1567efccd7cc36bf025adb5938b004d7c658c6c7562c5566662a1c,0xb4f69b00da4b4768b004d7ce767ea44d7bd734aeda79b3d6771ecf3c793427821cb35666bca1c572a250119f,
  0xc5196ee65c1c4f89ad9db2cc772f3f5adc1567efccd7c6f9cb04e34b8f64adf4f3c658c6c7562c5566662a1c,0xb293aea94f3a2b45273ce6bd93f6f4ce0bd734aeda79a273eeb1d629f3236aca1ca14ae93fa51572a250119f,0xb2964ea94f3a2b45273ce6b775b2dcce0ad4b4662a1ca2764ab1d62b2a94aaca1ca14ae93fa51572a250119f,0xbf764ec5cf3bf785b40cf3bf16eafbd62ad4b4662a1cb1f64ac75629f694a62a1ca14ae93fa51572a250119f,
  0xb4f706e15c1b816ff10cf3c0d6f27a4f3bed3ba62a1cb3d676ce4f3b37342aca1cb35666bca1c572a250119f,0xc516df17dc1c0b6d2d9db2cc772f3f5adc1567efccd7c6f7271ae34b8f3ef10cf3c658c6c7562c5566662a1c,0xc2f64ec5cf3c2f85ac5cf3bf15b309d62ad4b4662a1cb1f64ac7562b2494a62a1ca14ae93fa51572a250119f,0xc5196f17dc1c4f89ad9db2c5d8b741dadd056f2c5cf3c6f9cb1ae34d0164b10cf3c658c6c7562c5566662a1c,
  0xc5196f17dc1c4f89ad9db2c5da1341e34c578a6c5cf3c6f9cb1ae34b8f64b10cf3c658c6c7562c5566662a1c,0xb4f706e15c1b8188adf4f3c0d8a67a4f3ad4b4662a1cb3d676ce4f3b37342aca1cb35666bca1c572a250119f,0xc5196ee65c1c4f89ad9db2c5da1341e34c578a6c5cf3c6f9cb04e34d0164b10cf3c658c6c7562c5566662a1c,0xc5196f17dc1c4f89ad9db2c5da1341e34c578a6c5cf3c6f9cb1ae34d0164b10cf3c658c6c7562c5566662a1c,
  0xcc197f125a4b8194ed0d07b7b6f2844d7ad4b4662a1cb3d9772e507c794166a21ab35666bca1c572a250119f,0xc516dedb5a4c4f89ad9db2c5d8b7165adc578a6c5cf3d0d97f42d07b8f44ad0d07b8d716c4ce0c5566662a1c,0xcc197f1265fb8194ed0d07b7b8c284507ad4b4662a1cb3d97732d07cc941707a1ab35666bca1c572a250119f,0xc518e6db65fc4f89ad9db2c5d8ef1663ac578a6c5cf3c6f8dae463ac6744b45507d13a2343d11c5566662a1c,
  0xb4f7071265fb8194ed0d07c0d8a67a4f3ad4b4662a1cb3d9772e507c794166a21ab35666bca1c572a250119f,0xb716dedb65fb6b95ac1d07b7172ed25adb9567ec1cd7d0d97ed75add1741ed0cd7b8d716c4ce0b8970e5f279,0xb2964ea94f3a2b45273ce6adb5b2dcd62add3ba62a1ca2764ab1d62b2a94aaca1ca14ae93fa51572a250119f,0xb4f706e15c1b8188adf4f3c0d8a67a4f3ad4b4662a1cb3d6771ecf3c793427821cb35666bca1c572a250119f,
  0xc5196ee65c1c4f89ad9db2c5da1341e34c578a6c5cf3c6f9cb04e34b8f64adf4f3c658c6c7562c5566662a1c,0xc2f64ec5cf3b0f632c5cf3c296eb09d62ad4b4662a1cb1f3eec7562b1123662a1ca14ae93fa51572a250119f,0xc516dedb5a4c4f89ad9db2cc772f315adb9567ec1cd7b616bed75adb5938ad0cd7b576aabfce0b536a25f279,0xc516dedb65fb6b95ac1d07cc772f315adb9567ec1cd7cc36bed75adb5938ad0cd7c658c6c7562c5566662a1c,
  0xc518e6db65fc4f89ad9db2c5d8b7165adc578a6c5cf3c6f8dae463ab8f44ad0d07c658c6c7562c5566662a1c,0xd1f96f26dc1c9992ed8da4d1da1346e34c578a6c5cf3d196bf245adc8f38ac1cd7c658c6c7562c5566662a1c,0xd1f96f26dc1c9992ed8da4d1da1346e34c578a6c5cf3cb78db2863ac9f44ac1d07c658c6c7562c5566662a1c,0xc518e717dc1c4f89ad9db2c5d8b741e34c716f2c5cf3c6f8db1ae34c6744b10cf3c658c6c7562c5566662a1c,
  0xd1f96f2c5c1d1f85f2c5c1d1da1346e34c578a6c5cf3cb79cb2d634ce564ac5cf3c658c6c7562c5566662a1c,0xc5196f17dc1c4f89ad9db2cc772f315adce39c30ed47cc39f735e6acf986734d47cf79eb0e54fcf39e29d539,0xc5196f17dc1c4f89ad9db2cc79ff3f66ace39c30ed47cc39b335e6ab5954734d47c658c6c7562c5566662a1c,0xc5196f17dc1c4f89ad9db2c5da1341e34c578a6c5cf3c6f8dae463ad0164b10cf3c658c6c7562c5566662a1c,
  0xd1f96f26dc1d29a4f49676d1da1346e34c578a6c5cf3d199f748e6ad218670ed47c658c6c7562c5566662a1c,0xd1f96f26dc1d29a4f49676d1da1346e34c578a6c5cf3cb79cb2d634ce564ac5cf3c658c6c7562c5566662a1c,0xc2f64ec5cf3c2f85ac5cf3bf16eafbd62ad4b4662a1cb1f64ac7562b2494a62a1ca14ae93fa51572a250119f,0xc57707235c1d2d6fec5cf3d2b6f2be4f3add3ba62a1cb1767721cf3c8534262a1cb35666bca1c572a250119f,
  0xc9d6df2c5c1c9d7ef2c5c1b6369324dadc716f2c5cf3b6f727285adc9f3eec5cf3b8d716c4ce0c5566662a1c,0xc57707235c1c8b88ac5cf3d2f8c2be4f3ad4b4662a1cb1767721cf3c8534262a1cb35666bca1c572a250119f,0xc9d8e72c5c1c9d7ef2c5c1c958b724dadc716f2c5cf3cb78db2d634cb344ac5cf3c658c6c7562c5566662a1c,0xc2f64ec5cf3b0f906c1d07c296eb09d62ad4b4662a1cb1f64ac7562b2494a62a1ca14ae93fa51572a250119f,
  0xd1f96f2c5c1d1f85f2c5c1c958b746e34c578a6c5cf3cb79cb2d634ce564ac5cf3c658c6c7562c5566662a1c,0xc5196f17dc1c4f89ad9db2c5d8b7165adc716f2c5cf3c6f9cb1ae34d0164b10cf3c658c6c7562c5566662a1c]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def top : Array Nat := #[
  0xac2c0a4170ac2a0a4170a02709821094120500b09023088210801f0500b0781d0701b06806020040641706017058150500b04c120440b0400f020040380d0300b028090200401c060140400c0200400,0x1304b1283a124480a41711c460ec41114350a4171104310841100230dc170fc3e088210f42d0500b0f03a0ec3a0e4380dc170d8350d017094120500b0cc320c4170c00d0bc0b0b82d0300b0680602004,0x1644b1603a1603a1603a15c4615841114350a4171543a150410a4170a4170fc3e088210f42d0500b14c3a1483a144380a4171403506017094120500b13c32138171340d0500b0b82d0300b0680602004,0x1d0651cc651c8711603a1c06f1603a1a05a0a4171b8651b46c1ac3a1883a1a869150411a05a0a41719c6519865190631883a184600ec3a114350a41717c5e1743a170320dc1716c5a138170f42d0500b,
  0x1644b1603a164771603a15c4615841114350a4171d843150411d4230a4170fc3e088210f42d0500b14c3a1483a144380a4171403506017094120500b13c32138171340d0500b0b82d0300b0680602004,0x2007f1cc651c8711603a1c06f1603a1f8601603a1f47c1b46c1ec431883a1a869150411a05a0a4171e8791603a190631883a1e05a0a417114350a41717c5e1743a170320dc1716c5a138170f42d0500b,0x2387f2346523465234652308b2286c1f8601603a224652206c1603a1603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x280972346527c9e234652749c23465264791603a26c9726865264791603a264791603a1a05a0a417260972346525895250651c0791603a1f8601603a24c92244652405e1883a23c792083a1a05a0a417,
  0x1644b1603a164771603a15c4615841114350a4171d843150411d4230a4170fc3e088210f42d0500b14c3a1483a144380a4171403506017094120500b13c32138171340d0500b0b82d0300b0680602004,0x2007f198651c8711603a2908b1986c1f8601603a1f47c28c6c288430ec3a1a869150411a05a0a4171986519865284630ec3a184600ec3a114350a41717c5e0ec3a13c320d01716c5a138170f42d0500b,0x2387f23465264791603a2308b2286c1f8601603a294791603a1a05a0a4171a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2bca92a8a92b89e198652749c23465264791603a2b49726865264791603a2b0ab2206c264791603a2a8a92a8a92a0951986529ca6198651f8601603a24c921986520c5e0ec3a23c792083a1a05a0a417,
  0x2387f23465238b2234652308b2286c1f8601603a2c47c2206c2c0431603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2e8b92a8a927c9e234652749c234652e0a6234652dcb62d4b42cc7c198652b0ab2206c264791603a26c97234652a095198651c0791603a1f8601603a24c921986520c5e0ec3a23c792083a1a05a0a417,0x31cb9318a92809723465314c430cb42e0a6234653089723465264791603a2b0ab2206c264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x334c9318a92809723465330cb318a92809723465328c92a8a926c97198652809723465264791603a318a9318a932097234652749723465264791603a26c9723465264791603a264791603a1a05a0a417,
  0x1644b1603a164771603a15c4615841114350a4171d843150411d4230a4170fc3e088210f42d0500b14c3a1483a144380a4171403506017094120500b13c32138171340d0500b0b82d0300b0680602004,0x2007f1cc651c8711603a2908b1986c1f8601603a1f47c1b46c1ec431883a1a869150411a05a0a41719c6519865190631883a184600ec3a114350a41717c5e1743a170320dc1716c5a138170f42d0500b,0x23465234652346523465340cf2286c1603a1603a224652206c1603a1603a1a869150411a05a0a41721c65218651603a1603a3383a1483a0a4170a41720c5e2083a204320a41716c5a138170f42d0500b,0x2bca9358a923465234652749c23465264791603a354a9350b434c65250652b0ab2206c264791603a2a8a92a8a9348652506534465198651603a1603a24c92244652405e1883a23c792083a1a05a0a417,
  0x2387f23465238b2234652308b2286c1f8601603a2c47c2206c2c0431603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2e8b9358a927c9e234652749c23465264791603a2dcb6350b43607c250652b0ab2206c264791603a26c972346535c791603a1c0791603a1a05a0a41724c92244652405e1883a23c792083a1a05a0a417,0x318a9318a9318a9318a9374dc30cb4234652346536ca9368b423465234652b0ab2206c264791603a304a9300a9234652346536465218651603a1603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x328c9318a9318a9318a9318a9318a92346523465328c938ca928097234652809723465264791603a328c9318a932097234652749723465264791603a388e1380a937c9225065378972f065264791603a,
  0x2387f23465238b2234652308b2286c1f8601603a2c47c2206c2c0431603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2e8b92a8a927c9e23465390c42a8b42e0a6234652dcb62d4b42cc7c198652b0ab2206c264791603a2a8a92a8a92a0951986529ca6198651f8601603a24c921986520c5e0ec3a23c792083a1a05a0a417,0x318a9318a92809723465374dc30cb423465234653089723465264791603a2b0ab2206c264791603a304a9300a9234652346536465218651603a1603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x3ace639ce6318a92a8a9330cb318a928097234653a8c938ca928097234653a4e8368b4280972346539ce639ce62a8a92a8a9394a92a8a92346523465388e12a8a92f49219865378972f065264791603a,
  0x31cb9318a931cee318a9314c430cb42e0a6234653b4b6368b43b07c234652b0ab2206c264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x3dcf639ce63d4f4318a9330cb318a928097234653ccf23c4f03bcb62a8a93a4e8368b42809723465328c9318a932097234652749723465264791603a388e12a8a92f49219865378972f065264791603a,0x31cb9318a931cee318a9314c430cb42e0a6234653b4b6368b43b07c234652b0ab2206c264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x3dcf639ce63d4f4318a9330cb318a928097234653ccf23c4f03bcb62a8a93a4e8368b4280972346539ce639ce63e0a92a8a9394a92a8a92346523465388e1380a937c9225065378972f065264791603a,
  0x1644b1603a164771603a15c4615841114350a4171d843150411d4230a4170fc3e088210f42d0500b14c3a1483a144380a4171403506017094120500b13c32138171340d0500b0b82d0300b0680602004,0x2007f1cc651c8711603a2908b1986c1f8601603a1f47c1b46c1ec431883a1a869150411a05a0a41719c6519865190631883a184600ec3a114350a41717c5e1743a170320dc1716c5a138170f42d0500b,0x2387f2346523465234652308b2286c1f8601603a224652206c1603a1603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2bca9358a927c9e234652749c23465264791603a354a9350b434c65250652b0ab2206c264791603a3e4a92a8a9258952506529ca6198651f8601603a24c92244652405e1883a23c792083a1a05a0a417,
  0x2387f23465238b2234652646f1603a1f8601603a294791603a2c0431603a1a05a0a4171a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x280972346527c9e234652749c234652e0a6234652b497268653607c25065264791603a264791603a260972346525895250651c0791603a1f8601603a24c92244652405e1883a23c792083a1a05a0a417,0x318a9318a9318a9318a92809c234652e0a62346526c97234652346523465264791603a264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x334c9318a93d4f4318a928097234652809723465328c938ca928097234652809723465264791603a3f4c9318a93f0fb3e8a927497234652e0a623465388e1380a937c9225065378972f065264791603a,
  0x2387f23465238b2234652308b2286c1f8601603a2c47c2206c2c0431603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2e8b92a8a927c9e23465390c42a8b42e0a6234652dcb62d4b42cc7c198652b0ab2206c264791603a2a8a92a8a92a0951986529ca6198651f8601603a24c921986520c5e0ec3a23c792083a1a05a0a417,0x318a9318a928097234652809c23465264791603a26c9723465264791603a264791603a1a05a0a417304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x39ce639ce6404f42a8a9328cb2a8a92809723465328c938ca926c97234652809723465264791603a39ce639ce6400fb2a8a93fcfe2a8a92e0a623465388e12a8a92f49219865378972f065264791603a,
  0x31cb9318a931cee318a92809c234652e0a62346530897234653b07c23465264791603a264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x334c9318a93d4f4318a9330cb318a9408fe318a9328c92a8a93bcb62a8a928097234652809723465328c9318a9400fb2a8a927497234652e0a623465388e12a8a92f49219865378972f065264791603a,0x428e6428e6334c9318a9334cb318a92809723465328c9318a928097234652809723465264791603a424e6420e641cfb318a9418fe300a92e0a623465414e1410a940c9223465378972f065264791603a,0x428e6428e6334c9318a9334c9318a9334c9318a9328c9318a9328c92a8a928097234652809723465428e6428e642cc9318a9330c9318a92809723465328c9318a928097234652809723465264791603a,
  0x2387f23465238b2234652308b2286c1f8601603a2c47c2206c2c0431603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2e8b9358a927c9e23465390c42a8b42e0a6234652dcb6350b43607c250652b0ab2206c264791603a3e4a92a8a9258952506529ca6198651f8601603a24c92244652405e1883a23c792083a1a05a0a417,0x318a9318a9318a9318a9374dc30cb4234652346536ca9368b423465234652b0ab2206c264791603a304a9300a9234652346536465218651603a1603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x3ace643ce6318a9318a9330cb318a92809723465438e6434f0430a93e8a93a4e8368b4280972346539ce639ce63e0a93e8a9394a92a8a92346523465388e1380a937c9225065378972f065264791603a,
  0x31cb9318a931cee318a92809c234652e0a62346530897234653b07c23465264791603a264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x334c9318a93d4f4318a9328cb2a8a928097234653a8c938ca9440b63e8a928097234652809723465328c9318a932097234652749723465264791603a388e1380a937c9225065378972f065264791603a,0x428e6428e6428e6428e6318a9318a9318a9318a9328c9318a9318a9318a928097234652809723465424e6420e6318a9318a9444a9300a92346523465414e1410a940c9223465378972f065264791603a,0x46117428e6428e6428e6334c9318a9318a9318a946117464e6334c9318a9334c9318a9280972346546117428e642cc9318a9330c9318a9280972346545915450e644ce13e8a9448c9410a92809723465,
  0x31cb9318a931cee318a9314c430cb42e0a6234653b4b6368b43b07c234652b0ab2206c264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x3dcf639ce63d4f4318a946d1a39cf0408fe318a93ccf23c4f03bcb62a8a93a4e8368b4280972346539ce639ce6400fb2a8a93fcfe2a8a92e0a623465388e12a8a92f49219865378972f065264791603a,0x428e6428e6334c9318a9334cb318a92809723465328c9318a928097234652809723465264791603a424e6420e6318a9318a9444a9300a92346523465414e1410a940c9223465378972f065264791603a,0x4791d4791d428e639ce64611f39ce6334c9318a946117464e6328c9318a9334c9318a928097234654791d4791d39ce639ce6470e639ce6318a9318a94591539ce6414e12a8a9448c9410a92809723465,
  0x31cb9318a931cee318a9314c430cb42e0a6234653b4b6368b43b07c234652b0ab2206c264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x3dcf639ce63d4f4318a946d1a39cf0408fe318a93ccf23c4f0440b63e8a93a4e8368b4280972346539ce639ce6400fb2a8a93fcfe2a8a92e0a623465388e1380a937c9225065378972f065264791603a,0x428e6428e6428e6428e6334cb318a9318a9318a9328c9318a9318a9318a928097234652809723465424e6420e641cfb318a9418fe300a92e0a623465414e1410a940c9223465378972f065264791603a,0x4791d4791d428e6428e64611f39ce6334c9318a946117464e6334c9318a9334c9318a928097234654791d4791d480e639ce6470e639ce6318a9318a945915450e644ce13e8a9448c9410a92809723465,
  0xac2c0a4170ac2a0a4170a02709821094120500b09023088210801f0500b0781d0701b06806020040641706017058150500b04c120440b0400f020040380d0300b028090200401c060140400c0200400,0x1304b1283a124480a41711c460ec41114350a4171104310841100230dc170fc3e088210f42d0500b0f03a0ec3a0e4380dc170d8350d017094120500b0cc320c4170c00d0bc0b0b82d0300b0680602004,0x1644b1603a1603a1603a15c4615841114350a4171543a150410a4170a4170fc3e088210f42d0500b14c3a1483a144380a4171403506017094120500b13c32138171340d0500b0b82d0300b0680602004,0x1d0651cc651c8711603a1c06f1603a1a05a0a4171b8651b46c1ac3a1883a1a869150411a05a0a41719c6519865190631883a184600ec3a114350a41717c5e1743a170320dc1716c5a138170f42d0500b,
  0x1644b1603a164771603a15c4615841114350a4171d843150411d4230a4170fc3e088210f42d0500b14c3a1483a144380a4171403506017094120500b13c32138171340d0500b0b82d0300b0680602004,0x2007f1cc651c8711603a1c06f1603a1f8601603a1f47c1b46c1ec431883a1a869150411a05a0a4171e8791603a190631883a1e05a0a417114350a41717c5e1743a170320dc1716c5a138170f42d0500b,0x2387f2346523465234652308b2286c1f8601603a224652206c1603a1603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x280972346527c9e234652749c23465264791603a26c9726865264791603a264791603a1a05a0a417260972346525895250651c0791603a1f8601603a24c92244652405e1883a23c792083a1a05a0a417,
  0x1644b1603a164771603a15c4615841114350a4171d843150411d4230a4170fc3e088210f42d0500b14c3a1483a144380a4171403506017094120500b13c32138171340d0500b0b82d0300b0680602004,0x2007f198651c8711603a2908b1986c1f8601603a1f47c28c6c288430ec3a1a869150411a05a0a4171986519865284630ec3a184600ec3a114350a41717c5e0ec3a13c320d01716c5a138170f42d0500b,0x2387f23465264791603a2308b2286c1f8601603a294791603a1a05a0a4171a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2bca92a8a92b89e198652749c23465264791603a2b49726865264791603a2b0ab2206c264791603a2a8a92a8a92a0951986529ca6198651f8601603a24c921986520c5e0ec3a23c792083a1a05a0a417,
  0x2387f23465238b2234652308b2286c1f8601603a2c47c2206c2c0431603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2e8b92a8a927c9e234652749c234652e0a6234652dcb62d4b42cc7c198652b0ab2206c264791603a26c97234652a095198651c0791603a1f8601603a24c921986520c5e0ec3a23c792083a1a05a0a417,0x31cb9318a92809723465314c430cb42e0a6234653089723465264791603a2b0ab2206c264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x334c9318a92809723465330cb318a92809723465328c92a8a926c97198652809723465264791603a318a9318a932097234652749723465264791603a26c9723465264791603a264791603a1a05a0a417,
  0x1644b1603a164771603a15c4615841114350a4171d843150411d4230a4170fc3e088210f42d0500b14c3a1483a144380a4171403506017094120500b13c32138171340d0500b0b82d0300b0680602004,0x2007f1cc651c8711603a2908b1986c1f8601603a1f47c1b46c1ec431883a1a869150411a05a0a41719c6519865190631883a184600ec3a114350a41717c5e1743a170320dc1716c5a138170f42d0500b,0x23465234652346523465340cf2286c1603a1603a224652206c1603a1603a1a869150411a05a0a41721c65218651603a1603a3383a1483a0a4170a41720c5e2083a204320a41716c5a138170f42d0500b,0x2bca9358a923465234652749c23465264791603a354a9350b434c65250652b0ab2206c264791603a2a8a92a8a9348652506534465198651603a1603a24c92244652405e1883a23c792083a1a05a0a417,
  0x2387f23465238b2234652308b2286c1f8601603a2c47c2206c2c0431603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2e8b9358a927c9e234652749c23465264791603a2dcb6350b43607c250652b0ab2206c264791603a26c972346535c791603a1c0791603a1a05a0a41724c92244652405e1883a23c792083a1a05a0a417,0x318a9318a9318a9318a9374dc30cb4234652346536ca9368b423465234652b0ab2206c264791603a304a9300a9234652346536465218651603a1603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x328c9318a9318a9318a9318a9318a92346523465328c938ca928097234652809723465264791603a328c9318a932097234652749723465264791603a388e1380a937c9225065378972f065264791603a,
  0x2387f23465238b2234652308b2286c1f8601603a2c47c2206c2c0431603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2e8b92a8a927c9e23465390c42a8b42e0a6234652dcb62d4b42cc7c198652b0ab2206c264791603a2a8a92a8a92a0951986529ca6198651f8601603a24c921986520c5e0ec3a23c792083a1a05a0a417,0x318a9318a92809723465374dc30cb423465234653089723465264791603a2b0ab2206c264791603a304a9300a9234652346536465218651603a1603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x3ace639ce6318a92a8a9330cb318a928097234653a8c938ca928097234653a4e8368b4280972346539ce639ce62a8a92a8a9394a92a8a92346523465388e12a8a92f49219865378972f065264791603a,
  0x31cb9318a931cee318a9314c430cb42e0a6234653b4b6368b43b07c234652b0ab2206c264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x3dcf639ce63d4f4318a9330cb318a928097234653ccf23c4f03bcb62a8a93a4e8368b42809723465328c9318a932097234652749723465264791603a388e12a8a92f49219865378972f065264791603a,0x31cb9318a931cee318a9314c430cb42e0a6234653b4b6368b43b07c234652b0ab2206c264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x3dcf639ce63d4f4318a9330cb318a928097234653ccf23c4f03bcb62a8a93a4e8368b4280972346539ce639ce63e0a92a8a9394a92a8a92346523465388e1380a937c9225065378972f065264791603a,
  0x1644b1603a164771603a15c4615841114350a4171d843150411d4230a4170fc3e088210f42d0500b14c3a1483a144380a4171403506017094120500b13c32138171340d0500b0b82d0300b0680602004,0x2007f1cc651c8711603a2908b1986c1f8601603a1f47c1b46c1ec431883a1a869150411a05a0a41719c6519865190631883a184600ec3a114350a41717c5e1743a170320dc1716c5a138170f42d0500b,0x2387f2346523465234652308b2286c1f8601603a224652206c1603a1603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2bca9358a927c9e234652749c23465264791603a354a9350b434c65250652b0ab2206c264791603a3e4a92a8a9258952506529ca6198651f8601603a24c92244652405e1883a23c792083a1a05a0a417,
  0x2387f23465238b2234652646f1603a1f8601603a294791603a2c0431603a1a05a0a4171a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x280972346527c9e234652749c234652e0a6234652b497268653607c25065264791603a264791603a260972346525895250651c0791603a1f8601603a24c92244652405e1883a23c792083a1a05a0a417,0x318a9318a9318a9318a92809c234652e0a62346526c97234652346523465264791603a264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x334c9318a93d4f4318a928097234652809723465328c938ca928097234652809723465264791603a3f4c9318a93f0fb3e8a927497234652e0a623465388e1380a937c9225065378972f065264791603a,
  0x2387f23465238b2234652308b2286c1f8601603a2c47c2206c2c0431603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2e8b92a8a927c9e23465390c42a8b42e0a6234652dcb62d4b42cc7c198652b0ab2206c264791603a2a8a92a8a92a0951986529ca6198651f8601603a24c921986520c5e0ec3a23c792083a1a05a0a417,0x318a9318a928097234652809c23465264791603a26c9723465264791603a264791603a1a05a0a417304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x39ce639ce6404f42a8a9328cb2a8a92809723465328c938ca926c97234652809723465264791603a39ce639ce6400fb2a8a93fcfe2a8a92e0a623465388e12a8a92f49219865378972f065264791603a,
  0x31cb9318a931cee318a92809c234652e0a62346530897234653b07c23465264791603a264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x334c9318a93d4f4318a9330cb318a9408fe318a9328c92a8a93bcb62a8a928097234652809723465328c9318a9400fb2a8a927497234652e0a623465388e12a8a92f49219865378972f065264791603a,0x428e6428e6334c9318a9334cb318a92809723465328c9318a928097234652809723465264791603a424e6420e641cfb318a9418fe300a92e0a623465414e1410a940c9223465378972f065264791603a,0x428e6428e6334c9318a9334c9318a9334c9318a9328c9318a9328c92a8a928097234652809723465428e6428e642cc9318a9330c9318a92809723465328c9318a928097234652809723465264791603a,
  0x2387f23465238b2234652308b2286c1f8601603a2c47c2206c2c0431603a1a869150411a05a0a41721c6521865214631603a210601483a114350a41720c5e2083a204320a41716c5a138170f42d0500b,0x2e8b9358a927c9e23465390c42a8b42e0a6234652dcb6350b43607c250652b0ab2206c264791603a3e4a92a8a9258952506529ca6198651f8601603a24c92244652405e1883a23c792083a1a05a0a417,0x318a9318a9318a9318a9374dc30cb4234652346536ca9368b423465234652b0ab2206c264791603a304a9300a9234652346536465218651603a1603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x3ace643ce6318a9318a9330cb318a92809723465438e6434f0430a93e8a93a4e8368b4280972346539ce639ce63e0a93e8a9394a92a8a92346523465388e1380a937c9225065378972f065264791603a,
  0x31cb9318a931cee318a92809c234652e0a62346530897234653b07c23465264791603a264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x334c9318a93d4f4318a9328cb2a8a928097234653a8c938ca9440b63e8a928097234652809723465328c9318a932097234652749723465264791603a388e1380a937c9225065378972f065264791603a,0x428e6428e6428e6428e6318a9318a9318a9318a9328c9318a9318a9318a928097234652809723465424e6420e6318a9318a9444a9300a92346523465414e1410a940c9223465378972f065264791603a,0x46117428e6428e6428e6334c9318a9318a9318a946117464e6334c9318a9334c9318a9280972346546117428e642cc9318a9330c9318a9280972346545915450e644ce13e8a9448c9410a92809723465,
  0x31cb9318a931cee318a9314c430cb42e0a6234653b4b6368b43b07c234652b0ab2206c264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x3dcf639ce63d4f4318a946d1a39cf0408fe318a93ccf23c4f03bcb62a8a93a4e8368b4280972346539ce639ce6400fb2a8a93fcfe2a8a92e0a623465388e12a8a92f49219865378972f065264791603a,0x428e6428e6334c9318a9334cb318a92809723465328c9318a928097234652809723465264791603a424e6420e6318a9318a9444a9300a92346523465414e1410a940c9223465378972f065264791603a,0x4791d4791d428e639ce64611f39ce6334c9318a946117464e6328c9318a9334c9318a928097234654791d4791d39ce639ce6470e639ce6318a9318a94591539ce6414e12a8a9448c9410a92809723465,
  0x31cb9318a931cee318a9314c430cb42e0a6234653b4b6368b43b07c234652b0ab2206c264791603a304a9300a92fc95234652f8a6218651f8601603a2f4922f0652ec5e1603a23c792083a1a05a0a417,0x3dcf639ce63d4f4318a946d1a39cf0408fe318a93ccf23c4f0440b63e8a93a4e8368b4280972346539ce639ce6400fb2a8a93fcfe2a8a92e0a623465388e1380a937c9225065378972f065264791603a,0x428e6428e6428e6428e6334cb318a9318a9318a9328c9318a9318a9318a928097234652809723465424e6420e641cfb318a9418fe300a92e0a623465414e1410a940c9223465378972f065264791603a,0x4791d4791d428e6428e64611f39ce6334c9318a946117464e6334c9318a9334c9318a928097234654791d4791d480e639ce6470e639ce6318a9318a945915450e644ce13e8a9448c9410a92809723465,
  0x501410a4175013f0a4174f93d4f1374ed2b0500b4e9394e1374d9350500b4d1334c93106806020044c0174bc174b92d0500b4b12b4a80b4a5280200449d264940b4912302004488064840400c0200400,0x5795d5703a56d5a0a417565585395355d490a41755955551535493952c17545504e1370f42d0500b53c3a5383a5354c52c1752949520174ed2b0500b51d46514175112650c0b5082d4940b0680602004,0x5c9711603a1603a1603a5c16f5b9535b5640a4175b16b5a9530a4170a417545504e1370f42d0500b5a43a5a03a59d660a417595644bc1758d620500b585465801757d260500b5082d4940b0680602004,0x6306562c65629891603a621876183a1a05a0a4176158460d826043a5e83a6017f5a9531a05a0a4175f8655f4655f17b5e83a5e5785383a5b5640a4175dd765d43a5d14652c175cc5a580170f42d0500b,
  0x6515d1603a651931603a649585b95355d490a417645555a953641390a417545504e1370f42d0500b63c3a5a03a6394c0a417635494bc174ed2b0500b585465801757d260500b5082d4940b0680602004,0x68da262c65685a01603a67d9e1603a6759c1603a66d9a60d82665555e83a6017f5a9531a05a0a417660791603a65d965e83a6545a0a41755d490a4175dd765d43a5d14652c175cc5a580170f42d0500b,0x6c9b12346523465234656c1af6b9826b5781603a6b1846ad821603a1603a6017f5a9531a05a0a4176a8656a4656a17b1603a69d785a03a5b5640a417699766943a691460a4175cc5a580170f42d0500b,0x719bc23465715c42346570dc270465264791603a701bf6f865264791603a264791603a1a05a0a4176f5bc234656edba6e4656e0791603a6b5781603a6ddb66d4656d1765e83a6cc796943a1a05a0a417,
  0x6515d1603a651931603a649585b95355d490a417645555a953641390a417545504e1370f42d0500b63c3a5a03a6394c0a417635494bc174ed2b0500b585465801757d260500b5082d4940b0680602004,0x68da262c65685a01603a729c95f5826759c1603a66d9a60d82665555e83a6017f5a9531a05a0a417720655f46565d965e83a71d9c5383a55d490a4175dd765d43a5d14652c175cc5a580170f42d0500b,0x6c9b123465264791603a6c1af6b9826b5781603a731cb1603a1a05a0a4176017f5a9531a05a0a4176a8656a4656a17b1603a69d785a03a5b5640a417699766943a691460a4175cc5a580170f42d0500b,0x755cf751cf715c42346570dc270465264791603a701bf6f865264791603a74dd26ad82264791603a745cf741cf6edba6e465739cd5f4656b5781603a6ddb66d4656d1765e83a6cc796943a1a05a0a417,
  0x775a223465775dc2346576dc96b9826759c1603a7699a6ad82765551603a6017f5a9531a05a0a417760656a46575d961603a7599c5a03a55d490a417699766943a691460a4175cc5a580170f42d0500b,0x7b5ec751cf7adea234657a5e82346579de623465795e478de27859a6e46574dd26ad82264791603a781bc2346577dde6e46567c791603a6759c1603a6ddb66d4656d1765e83a6cc796943a1a05a0a417,0x7f5fc7edcf7e9bc234657e5f87dde27d9cd234657d5bf23465264791603a74dd26ad82264791603a7d1cf7cdcf7c9ba234657c5cd6a4656b5781603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x83a0d7edcf7e9bc234658320b829cf7e9bc234658260881dcf8160623465815bc23465264791603a811cf80dcf809bc23465805bc80065264791603a7fdbc23465264791603a7f8791603a1a05a0a417,
  0x6515d1603a651931603a649585b95355d490a417645555a953641390a417545504e1370f42d0500b63c3a5a03a6394c0a417635494bc174ed2b0500b585465801757d260500b5082d4940b0680602004,0x68da262c65685a01603a729c95f5826759c1603a66d9a60d82665555e83a6017f5a9531a05a0a417720655f46565d965e83a71d9c5383a55d490a4175dd765d43a5d14652c175cc5a580170f42d0500b,0x23465234652346523465846106b9821603a1603a6b1846ad821603a1603a6017f5a9531a05a0a4176a8656a4651603a1603a83c3a5a03a0a4170a417699766943a691460a4175cc5a580170f42d0500b,0x755cf751cf234652346570dc270465264791603a85a1578de2850656e46574dd26ad82264791603a745cf741cf84c656e465848655f4651603a1603a6ddb66d4656d1765e83a6cc796943a1a05a0a417,
  0x775a223465775dc2346576dc96b9826759c1603a7699a6ad82765551603a6017f5a9531a05a0a417760656a46575d961603a7599c5a03a55d490a417699766943a691460a4175cc5a580170f42d0500b,0x7b5ec751cf7adea234657a5e823465264791603a795e478de27859a6e46574dd26ad82264791603a781bc2346585c791603a67c791603a1a05a0a4176ddb66d4656d1765e83a6cc796943a1a05a0a417,0x7edcf7edcf7edcf7edcf8721b7dde2234652346586a15865e2234652346574dd26ad82264791603a7d1cf7cdcf2346523465860656a4651603a1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x8a20d7edcf7edcf7edcf89dcf899cf23465234658962481dcf7e9bc234657e9bc23465264791603a88e0d7edcf809bc23465889bc23465264791603a8862087dcf879b66e465875bc7bc65264791603a,
  0x775a223465775dc2346576dc96b9826759c1603a7699a6ad82765551603a6017f5a9531a05a0a417760656a46575d961603a7599c5a03a55d490a417699766943a691460a4175cc5a580170f42d0500b,0x7b5ec751cf7adea234658b22b741e279de623465795e478de27859a6e46574dd26ad82264791603a8a9cf741cf77dde6e4658a5e65f4656759c1603a6ddb66d4656d1765e83a6cc796943a1a05a0a417,0x7edcf7edcf7e9bc234658721b7dde223465234657d5bf23465264791603a74dd26ad82264791603a7d1cf7cdcf2346523465860656a4651603a1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x8de308da307edcf7edcf8d60b899cf7e9bc234658962481dcf7e9bc234658d233865e27e9bc234658ca308c6308bdcf8b9cf8b5cf741cf23465234658862087dcf879b66e465875bc7bc65264791603a,
  0x8fdec7edcf8fe3e7edcf8f62b7dde279de6234658f1e4865e28ed9a2346574dd26ad82264791603a8e9cf7cdcf8e5de234658e1e66a4656759c1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x9324b8da3092a497edcf922477edcf7e9bc2346591a4591243909e48b9cf8d233865e27e9bc234659060d7edcf901bc234657a5bc23465264791603a8862087dcf879b66e465875bc7bc65264791603a,0x9a2697edcf9a2677edcf99a659926079de62346598e629866097e5e234659765c96e5a264791603a965cf961cf95e5623465955e6950656759c1603a94e52944659424f1603a938799343a1a05a0a417,0xa027f9fa3092a497edcf922477edcf7e9bc234659f67c9ee7a9e6789c9cf9de76986607e9bc234659d6309d2309cdcf9c9cf9c5cf9c1cf23465234659be6e9b5cf9b2529ac659a9bc94465264791603a,
  0x6515d1603a651931603a649585b95355d490a417645555a953641390a417545504e1370f42d0500b63c3a5a03a6394c0a417635494bc174ed2b0500b585465801757d260500b5082d4940b0680602004,0x68da262c65685a01603a729c95f5826759c1603a66d9a60d82665555e83a6017f5a9531a05a0a417720655f46565d965e83a71d9c5383a55d490a4175dd765d43a5d14652c175cc5a580170f42d0500b,0x6c9b12346523465234656c1af6b9826b5781603a6b1846ad821603a1603a6017f5a9531a05a0a4176a8656a4656a17b1603a69d785a03a5b5640a417699766943a691460a4175cc5a580170f42d0500b,0x755cf751cf715c42346570dc270465264791603a85a1578de2850656e46574dd26ad82264791603a745cf741cf6edba6e465739cd5f4656b5781603a6ddb66d4656d1765e83a6cc796943a1a05a0a417,
  0x775a223465775dc234652659e1603a6759c1603aa04791603a765551603a1a05a0a4171a05a0a417760656a46575d961603a7599c5a03a55d490a417699766943a691460a4175cc5a580170f42d0500b,0x7e9bc234657adea234657a5e82346579de623465a09bc6f8657859a6e465264791603a264791603a781bc2346577dde6e46567c791603a6759c1603a6ddb66d4656d1765e83a6cc796943a1a05a0a417,0x7edcf7edcf7edcf7edcf7e9c2234657d9cd234657d5bf234652346523465264791603a264791603a7d1cf7cdcf7c9ba234657c5cd6a4656b5781603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x8a20d7edcfa1a857edcf7e9bc234657e9bc234658962481dcf7e9bc234657e9bc23465264791603a88e0d7edcfa12838b9cf889bc234657d9cd234658862087dcf879b66e465875bc7bc65264791603a,
  0x775a223465775dc2346576dc96b9826759c1603a7699a6ad82765551603a6017f5a9531a05a0a417760656a46575d961603a7599c5a03a55d490a417699766943a691460a4175cc5a580170f42d0500b,0x7b5ec751cf7adea234658b22b741e279de623465795e478de27859a6e46574dd26ad82264791603a8a9cf741cf77dde6e4658a5e65f4656759c1603a6ddb66d4656d1765e83a6cc796943a1a05a0a417,0x7edcf7edcf7e9bc234657e9c223465264791603a7d5bf23465264791603a264791603a1a05a0a4177d1cf7cdcf7c9ba234657c5cd6a4656b5781603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x8de308da30a1a857edcf8d60b899cf7e9bc234658962481dcf7e9bc234657e9bc23465264791603a8ca308c630a12838b9cfa2287741cf7d9cd234658862087dcf879b66e465875bc7bc65264791603a,
  0x8fdec7edcf8fe3e7edcf7e9e82346579de623465a25bc234658ed9a23465264791603a264791603a8e9cf7cdcf8e5de234658e1e66a4656759c1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0xa3e0d7edcf92a497edcf922477edcfa3a8d7edcfa320d81dcf909e48b9cf7e9bc234657e9bc234659060d7edcfa2e8a8b9cf7a5bc2346579de6234658862087dcf879b66e465875bc7bc65264791603a,0xa6230a6230a3e0d7edcfa3e0b7edcf7e9bc23465a5e247edcf7e9bc234657e9bc23465264791603aa5a30a5630a52837edcfa4e877cdcf7d9cd23465a4a20a45cfa41b623465875bc7bc65264791603a,0xa6230a6230a3e0d7edcfa3e0d7edcfa3e0d7edcfa3e0d7edcfa7e9e7edcf7e9bc234657e9bc23465a7630a7230a6e0d7edcfa6a0d80dcf7e9bc23465a660d7edcf7e9bc23465815bc23465264791603a,
  0x775a223465775dc2346576dc96b9826759c1603a7699a6ad82765551603a6017f5a9531a05a0a417760656a46575d961603a7599c5a03a55d490a417699766943a691460a4175cc5a580170f42d0500b,0x7b5ec751cf7adea234658b22b741e279de623465795e478de27859a6e46574dd26ad82264791603a8a9cf741cf77dde6e4658a5e65f4656759c1603a6ddb66d4656d1765e83a6cc796943a1a05a0a417,0x7edcf7edcf7edcf7edcf8721b7dde2234652346586a15865e2234652346574dd26ad82264791603a7d1cf7cdcf2346523465860656a4651603a1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x8de308da307edcf7edcf8d60b899cf7e9bc23465a8aa191243a81cf8b9cf8d233865e27e9bc234658ca308c6308bdcf8b9cf8b5cf741cf23465234658862087dcf879b66e465875bc7bc65264791603a,
  0x8fdec7edcf8fe3e7edcf7e9e82346579de623465a25bc234658ed9a23465264791603a264791603a8e9cf7cdcf8e5de234658e1e66a4656759c1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0xa3e0d7edcf92a497edcf922477edcf7e9bc23465a320d81dcf909e48b9cf7e9bc234657e9bc234659060d7edcf901bc234657a5bc23465264791603a8862087dcf879b66e465875bc7bc65264791603a,0xa6230a6230a6230a62307edcf7edcf7edcf7edcfa5e247edcf7edcf7edcf7e9bc234657e9bc23465a5a30a56307edcf7edcfa8dcf7cdcf2346523465a4a20a45cfa41b623465875bc7bc65264791603a,0xabeaaa6230a6230a6230a3e0d7edcf7edcf7edcfabaadab230a3e0d7edcfa3e0d7edcf7e9bc23465aaeaaa6230a6e0d7edcfaa60d7edcf7e9bc23465aa2a7a9a30a96208b9cfa920da45cf7e9bc23465,
  0x8fdec7edcf8fe3e7edcf8f62b7dde279de6234658f1e4865e28ed9a2346574dd26ad82264791603a8e9cf7cdcf8e5de234658e1e66a4656759c1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x9324b8da3092a497edcfaceb28c643a3a8d7edcf91a4591243909e48b9cf8d233865e27e9bc23465ac6308c630a2e8a8b9cfac28d741cf79de6234658862087dcf879b66e465875bc7bc65264791603a,0xa6230a6230a3e0d7edcfa3e0b7edcf7e9bc23465a5e247edcf7e9bc234657e9bc23465264791603aa5a30a56307edcf7edcfa8dcf7cdcf2346523465a4a20a45cfa41b623465875bc7bc65264791603a,0xafab7af6b7a6230a6230af2bbaea30a3e0d7edcfabaadab230a3e0d7edcfa3e0d7edcf7e9bc23465ae6b7ae2b7ada30ad630ad2308c6307edcf7edcfaa2a7a9a30a96208b9cfa920da45cf7e9bc23465,
  0x8fdec7edcf8fe3e7edcf8f62b7dde279de6234658f1e4865e28ed9a2346574dd26ad82264791603a8e9cf7cdcf8e5de234658e1e66a4656759c1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x9324b8da3092a497edcfaceb28c643a3a8d7edcf91a4591243909e48b9cf8d233865e27e9bc23465ac6308c630a2e8a8b9cfac28d741cf79de6234658862087dcf879b66e465875bc7bc65264791603a,0xa6230a6230a6230a6230a3e0b7edcf7edcf7edcfa5e247edcf7edcf7edcf7e9bc234657e9bc23465a5a30a5630a52837edcfa4e877cdcf7d9cd23465a4a20a45cfa41b623465875bc7bc65264791603a,0xafab7af6b7a6230a6230af2bbaea30a3e0d7edcfabaadab230a3e0d7edcfa3e0d7edcf7e9bc23465ae6b7ae2b7ada30ad630ad2308c6307edcf7edcfaa2a7a9a30a96208b9cfa920da45cf7e9bc23465,
  0x6515d1603a651931603a649585b95355d490a417645555a953641390a417545504e1370f42d0500b63c3a5a03a6394c0a417635494bc174ed2b0500b585465801757d260500b5082d4940b0680602004,0x68da262c65685a01603a729c95f5826759c1603a66d9a60d82665555e83a6017f5a9531a05a0a417720655f46565d965e83a71d9c5383a55d490a4175dd765d43a5d14652c175cc5a580170f42d0500b,0x6c9b12346523465234656c1af6b9826b5781603a6b1846ad821603a1603a6017f5a9531a05a0a4176a8656a4656a17b1603a69d785a03a5b5640a417699766943a691460a4175cc5a580170f42d0500b,0x755cf751cf715c42346570dc270465264791603a85a1578de2850656e46574dd26ad82264791603a745cf741cf6edba6e465739cd5f4656b5781603a6ddb66d4656d1765e83a6cc796943a1a05a0a417,
  0x775a223465775dc2346576dc96b9826759c1603a7699a6ad82765551603a6017f5a9531a05a0a417760656a46575d961603a7599c5a03a55d490a417699766943a691460a4175cc5a580170f42d0500b,0x7b5ec751cf7adea234657a5e82346579de623465795e478de27859a6e46574dd26ad82264791603a781bc2346577dde6e46567c791603a6759c1603a6ddb66d4656d1765e83a6cc796943a1a05a0a417,0x7f5fc7edcf7edcf7edcf7e5f87dde27d9cd2346586a15865e2234652346574dd26ad82264791603a7d1cf7cdcf7c9ba234657c5cd6a4656b5781603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x8a20d7edcfa1a857edcf8d60b899cf7e9bc234658962481dcf7e9bc234657e9bc23465264791603a88e0d7edcfa12838b9cf889bc234657d9cd234658862087dcf879b66e465875bc7bc65264791603a,
  0x775a223465775dc2346576dc96b9826759c1603a7699a6ad82765551603a6017f5a9531a05a0a417760656a46575d961603a7599c5a03a55d490a417699766943a691460a4175cc5a580170f42d0500b,0x7b5ec751cf7adea234658b22b741e279de623465a09bc6f865264791603a74dd26ad82264791603a781bc2346585c791603a8a5e65f4656759c1603a7b8791603a1a05a0a4176cc796943a1a05a0a417,0x7f5fc7edcf7e9bc234657e5f87dde27d9cd234657d5bf23465264791603a74dd26ad82264791603a7d1cf7cdcf7c9ba234657c5cd6a4656b5781603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x8a20d7edcf7e9bc234658d60b899cf7e9bc234658962481dcf7e9bc234658d233865e27e9bc2346588e0d7edcf809bc23465a2287741cf7d9cd23465a41bc23465264791603a875bc7bc65264791603a,
  0x8fdec7edcf8fe3e7edcf8f62b7dde279de6234658f1e4865e28ed9a2346574dd26ad82264791603a8e9cf7cdcf8e5de234658e1e66a4656759c1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0xa3e0d7edcf92a497edcf922477edcfa3a8d7edcfa320d81dcf7e9bc234658d233865e27e9bc234657edcf7edcf901bc234657a5bc2346579de623465a41bc23465264791603a875bc7bc65264791603a,0xb12c3a6230a3e0d7edcfb0ac1b0243afe877edcfa5e247edcf7e9bc234658d233865e27e9bc23465a5a30a5630a52837edcfa4e877cdcf7d9cd23465a4a20a45cfa41b623465875bc7bc65264791603a,0xb1eaaa6230a3e0d7edcfb1abbb1630a3e0d7edcfa3e0d7edcf7e9bc23465a7e0d7edcf7e9bc23465a7630a7230a6e0d7edcfa6a0d80dcf7e9bc23465a660d7edcf7e9bc23465815bc23465264791603a,
  0x775a223465775dc2346576dc96b9826759c1603a7699a6ad82765551603a6017f5a9531a05a0a417760656a46575d961603a7599c5a03a55d490a417699766943a691460a4175cc5a580170f42d0500b,0x7b5ec751cf7adea234658b22b741e279de623465795e478de27859a6e46574dd26ad82264791603a8a9cf741cf77dde6e4658a5e65f4656759c1603a6ddb66d4656d1765e83a6cc796943a1a05a0a417,0x7edcf7edcf7edcf7edcf8721b7dde2234652346586a15865e2234652346574dd26ad82264791603a7d1cf7cdcf2346523465860656a4651603a1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x8de308da307edcf7edcf8d60b899cf7e9bc23465a8aa191243a81cf8b9cf8d233865e27e9bc234658ca308c6308bdcf8b9cf8b5cf741cf23465234658862087dcf879b66e465875bc7bc65264791603a,
  0x8fdec7edcf8fe3e7edcf8f62b7dde279de6234658f1e4865e28ed9a2346574dd26ad82264791603a8e9cf7cdcf8e5de234658e1e66a4656759c1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0xa7e0d7edcfb32cb7edcfb2a4780dcf7e9bc23465b269e81dcf8160623465815bc23465264791603a811cf80dcf901bc23465b21bc80065264791603a7fdbc23465264791603a7f8791603a1a05a0a417,0xa6230a6230a6230a6230b42cfb02437edcf7edcfb3aa1b36437edcf7edcf8d233865e27e9bc23465a5a30a56307edcf7edcfa8dcf7cdcf2346523465a4a20a45cfa41b623465875bc7bc65264791603a,0xa6230a6230a6230a6230b4630b16307edcf7edcfa6230ab2307edcf7edcfa7e0d7edcf7e9bc23465a7630a7230a6e0d7edcf7edcf80dcf7e9bc23465a660d7edcf7e9bc23465815bc23465264791603a,
  0x8fdec7edcf8fe3e7edcf8f62b7dde279de6234658f1e4865e28ed9a2346574dd26ad82264791603a8e9cf7cdcf8e5de234658e1e66a4656759c1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x9324b8da3092a497edcfaceb28c643a3a8d7edcfa320d81dcf7e9bc234658d233865e27e9bc234659060d7edcf901bc23465ac28d741cf79de623465a41bc23465264791603a875bc7bc65264791603a,0xa6230a6230a3e0d7edcfb42cfb02437edcf7edcfa5e247edcf7e9bc234658d233865e27e9bc23465a5a30a56307edcf7edcfa8dcf7cdcf2346523465a4a20a45cfa41b623465875bc7bc65264791603a,0xabeaaa6230a3e0d7edcfaf2bbaea30a3e0d7edcfabaadab230a3e0d7edcfb52d3b3643a3e0d7edcfa6230a62307edcf7edcfad2308c6307edcf7edcfb4a0d7edcf7e9bc23465a920da45cf7e9bc23465,
  0xb724ba6230b72dba6230b6ab2b0243a3a8d7edcfb6645b3643b61e47edcf8d233865e27e9bc23465b5e30a5630b5a8a7edcfb568d7cdcf79de623465a4a20a45cfa41b623465875bc7bc65264791603a,0xb92aaa6230b8ee2a6230b86e0a7230a3e0d7edcfb7edeab230a7e9e7edcfa7e0d7edcf7e9bc23465a7630a7230b760d7edcfb2a0d80dcf7e9bc23465a660d7edcf7e9bc23465815bc23465264791603a,0xbd27fa6230bd2f3a6230bcaf1bc27aa3a8d7edcfbbe7cbba7abb6787edcf9de76986607e9bc23465bb230bae30baae97edcfba28d961cf79de623465b9e6eb99cfb9652234659a9bc94465264791603a,0xbfeaaa6230bfafda6230bf2e0a6230a3e0d7edcfbeeaabea30a3e0d7edcfbe6f8bba7aa3e0d7edcfa6230a6230b760d7edcfbde309d2307edcf7edcfbda0d7edcf7e9bc23465bd60db99cf7e9bc23465,
  0x775a223465775dc2346576dc96b9826759c1603a7699a6ad82765551603a6017f5a9531a05a0a417760656a46575d961603a7599c5a03a55d490a417699766943a691460a4175cc5a580170f42d0500b,0x7b5ec751cf7adea234658b22b741e279de623465795e478de27859a6e46574dd26ad82264791603a8a9cf741cf77dde6e4658a5e65f4656759c1603a6ddb66d4656d1765e83a6cc796943a1a05a0a417,0x7f5fc7edcf7edcf7edcf7e5f87dde27d9cd2346586a15865e2234652346574dd26ad82264791603a7d1cf7cdcf7c9ba234657c5cd6a4656b5781603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x8de308da30a1a857edcf8d60b899cf7e9bc23465a8aa191243a81cf8b9cf8d233865e27e9bc234658ca308c630a12838b9cfa2287741cf7d9cd234658862087dcf879b66e465875bc7bc65264791603a,
  0x8fdec7edcf8fe3e7edcf7e9e82346579de623465a25bc234658ed9a23465264791603a264791603a8e9cf7cdcf8e5de234658e1e66a4656759c1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0xa3e0d7edcf92a497edcf922477edcfa3a8d7edcfa320d81dcf909e48b9cf7e9bc234657e9bc234659060d7edcfa2e8a8b9cf7a5bc2346579de6234658862087dcf879b66e465875bc7bc65264791603a,0xa6230a6230a6230a6230a3e0b7edcfafe877edcfa5e247edcf7edcf7edcf7e9bc234657e9bc23465a5a30a5630a52837edcfa4e877cdcf7d9cd23465a4a20a45cfa41b623465875bc7bc65264791603a,0xabeaaa6230c0f02a6230a3e0d7edcfa3e0d7edcfabaadab230a3e0d7edcfa3e0d7edcf7e9bc23465aaeaaa6230c0700ad630aa60d7edcfafe877edcfaa2a7a9a30a96208b9cfa920da45cf7e9bc23465,
  0x8fdec7edcf8fe3e7edcf8f62b7dde279de6234658f1e4865e28ed9a2346574dd26ad82264791603a8e9cf7cdcf8e5de234658e1e66a4656759c1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x9324b8da3092a497edcfaceb28c643a3a8d7edcfa320d81dcf7e9bc234658d233865e27e9bc234659060d7edcf901bc23465ac28d741cf79de623465a41bc23465264791603a875bc7bc65264791603a,0xa6230a6230a3e0d7edcfa3e0b7edcf7e9bc23465a5e247edcf7e9bc234657e9bc23465264791603aa5a30a5630a52837edcfa4e877cdcf7d9cd23465a4a20a45cfa41b623465875bc7bc65264791603a,0xabeaaa6230a3e0d7edcfaf2bbaea30a3e0d7edcfa6230ab2307edcf7edcfa3e0d7edcf7e9bc23465aaeaaa6230a6e0d7edcfc17048c630afe877edcfb4a0d7edcf7e9bc23465a920da45cf7e9bc23465,
  0xb724ba6230b72dba6230a3e477edcfa3a8d7edcfc1a0d7edcfb61e47edcf7e9bc234657e9bc23465b5e30a5630b5a8a7edcfb568d7cdcf79de623465a4a20a45cfa41b623465875bc7bc65264791603a,0xbfeaaa6230bfafda6230bf2e0a6230c2307a6230a3e0d7edcfa3e0d7edcfa3e0d7edcfa3e0d7edcfa6230a6230b760d7edcf9220d7edcfa3a8d7edcfb4a0d7edcf7e9bc23465a920da45cf7e9bc23465,0xc42b7c42b7bfeaaa6230bfebba6230a3e0d7edcfc3eada6230a3e0d7edcfa3e0d7edcf7e9bc23465c3ab7c36b7c3300a6230c2f04a5630afe877edcfc2aa7c2630b4a207edcfa920da45cf7e9bc23465,0xc42b7c42b7bfeaaa6230bfeaaa6230bfeaaa6230bfeaaa6230a3e0d7edcfa3e0d7edcfa3e0d7edcfc56b7c52b7c4eaaa6230c4aaaa7230a3e0d7edcfc46aaa6230a3e0d7edcfa7e0d7edcf7e9bc23465,
  0x8fdec7edcf8fe3e7edcf8f62b7dde279de6234658f1e4865e28ed9a2346574dd26ad82264791603a8e9cf7cdcf8e5de234658e1e66a4656759c1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x9324b8da3092a497edcfaceb28c643a3a8d7edcf91a4591243909e48b9cf8d233865e27e9bc23465ac6308c630a2e8a8b9cfac28d741cf79de6234658862087dcf879b66e465875bc7bc65264791603a,0xa6230a6230a6230a6230b42cfb02437edcf7edcfb3aa1b36437edcf7edcf8d233865e27e9bc23465a5a30a56307edcf7edcfa8dcf7cdcf2346523465a4a20a45cfa41b623465875bc7bc65264791603a,0xafab7af6b7a6230a6230af2bbaea30a3e0d7edcfc6b19c6317c5a30ad630b52d3b3643a3e0d7edcfae6b7ae2b7ada30ad630ad2308c6307edcf7edcfaa2a7a9a30a96208b9cfa920da45cf7e9bc23465,
  0xb724ba6230b72dba6230a3e477edcfa3a8d7edcfc1a0d7edcfb61e47edcf7e9bc234657e9bc23465b5e30a5630b5a8a7edcfb568d7cdcf79de623465a4a20a45cfa41b623465875bc7bc65264791603a,0xb92aaa6230b8ee2a6230b86e0a7230a3e0d7edcfb7edeab230a7e9e7edcfa7e0d7edcf7e9bc23465a7630a7230b760d7edcfb2a0d80dcf7e9bc23465a660d7edcf7e9bc23465815bc23465264791603a,0xc42b7c42b7c42b7c42b7a6230a6230a6230a6230c3eada6230a6230a6230a3e0d7edcfa3e0d7edcfc3ab7c36b7a6230a6230c6e30a56307edcf7edcfc2aa7c2630b4a207edcfa920da45cf7e9bc23465,0xc42b7c42b7c42b7c42b7bfeaaa6230a6230a6230c42b7c72b7a6230a6230b92aaa6230a3e0d7edcfc56b7c52b7c4eaaa6230a6230a7230a3e0d7edcfc46aaa6230a3e0d7edcfa7e0d7edcf7e9bc23465,
  0x8fdec7edcf8fe3e7edcf8f62b7dde279de6234658f1e4865e28ed9a2346574dd26ad82264791603a8e9cf7cdcf8e5de234658e1e66a4656759c1603a7c1b67bc657b9761603a6cc796943a1a05a0a417,0x9324b8da3092a497edcfaceb28c643a3a8d7edcf91a4591243909e48b9cf8d233865e27e9bc23465ac6308c630a2e8a8b9cfac28d741cf79de6234658862087dcf879b66e465875bc7bc65264791603a,0xa6230a6230a6230a6230b42cfb02437edcf7edcfb3aa1b36437edcf7edcf8d233865e27e9bc23465a5a30a5630a52837edcfa4e877cdcf7d9cd23465a4a20a45cfa41b623465875bc7bc65264791603a,0xafab7af6b7a6230a6230af2bbaea30a3e0d7edcfc6b19c6317c5a30ad630b52d3b3643a3e0d7edcfae6b7ae2b7ada30ad630c17048c630afe877edcfaa2a7a9a30a96208b9cfa920da45cf7e9bc23465,
  0xb724ba6230b72dba6230b6ab2b0243a3a8d7edcfb6645b3643b61e47edcf8d233865e27e9bc23465b5e30a5630b5a8a7edcfb568d7cdcf79de623465a4a20a45cfa41b623465875bc7bc65264791603a,0xbfeaaa6230bfafda6230bf2e0a6230c2307a6230c76aaab230a3e0d7edcfa3e0d7edcfa3e0d7edcfa6230a6230b760d7edcf9220d7edcfa3a8d7edcfb4a0d7edcf7e9bc23465a920da45cf7e9bc23465,0xc42b7c42b7c42b7c42b7bfebba6230a6230a6230c3eada6230a6230a6230a3e0d7edcfa3e0d7edcfc3ab7c36b7c3300a6230c2f04a5630afe877edcfc2aa7c2630b4a207edcfa920da45cf7e9bc23465,0xc42b7c42b7c42b7c42b7bfeaaa6230bfeaaa6230c42b7c72b7a6230a6230b92aaa6230a3e0d7edcfc56b7c52b7c4eaaa6230c4aaaa7230a3e0d7edcfc46aaa6230a3e0d7edcfa7e0d7edcf7e9bc23465]
/-- Return a proposed upper value and a layout index for a 22- or 23-site window. -/
def hint (word family : Nat) : Nat :=
  let upper := (top[128*family + (word >>> 16)]?.getD 0 >>> (10*((word >>> 10)%64))) % 1024
  let lower := (middle[upper]?.getD 0 >>> (11*((word >>> 5)%32))) % 2048
  (bottom[lower]?.getD 0 >>> (7*(word%32))) % 128

open FourTermInterval FourTermInterval.Capped FourTermInterval.GroupedMask
open Erdos142Interval90.ImplicitTwelve

def nearLayout (i : Nat) : List Nat :=
  if i=0 then [11,11] else if i=1 then [12,10] else if i=2 then [10,12] else [5,12,5]

def farLayout (i : Nat) : List Nat :=
  if i=0 then [11,12] else if i=1 then [12,11] else if i=2 then [5,12,6] else
  if i=3 then [6,12,5] else [8,8,7]

private theorem near_shape (i : Nat) : layout 22 (nearLayout i) = true := by
  unfold nearLayout
  split
  · decide
  · split
    · decide
    · split <;> decide

private theorem far_shape (i : Nat) : layout 23 (farLayout i) = true := by
  unfold farLayout
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split <;> decide

def nearHint (board : Nat) : Nat := hint ((board >>> 45) % 2^22) 0
def farHint (board : Nat) : Nat := hint ((board >>> 67) % 2^23) 1

def nearLimit (board label : Nat) : Nat := min 13 (cost DirectTwelve.cap board 45 (nearLayout (label%8)))
def farLimit (board label : Nat) : Nat := min 14 (cost DirectTwelve.cap board 67 (farLayout (label%8)))

/-- The first comparison chooses whether to attempt closing. The second checks the chosen layouts. -/
def packs (board : Nat) : Bool :=
  let a := nearHint board
  let b := farHint board
  decide (a/8+b/8 ≤ 18) && decide (nearLimit board a + farLimit board b ≤ 18)

private theorem one_layout {s : Nat → Bool} {board : Nat} (free : Free s 90) (support : Supports s board)
    (start width cap : Nat) (inside : start+width ≤ 90) (uniform : count s start width ≤ cap)
    (cuts : List Nat) (shape : layout width cuts = true) :
    count s start width ≤ min cap (cost DirectTwelve.cap board start cuts) := by
  simp only [layout,Bool.and_eq_true,decide_eq_true_eq] at shape
  have small (w : Nat) (mem : w ∈ cuts) : w ≤ 12 :=
    of_decide_eq_true (List.all_eq_true.mp shape.2 w mem)
  have localBound := partition_upper (word := board) DirectTwelve.upper free cuts start small
    (by rw [shape.1]; exact inside) (fun i _ hi chosen => support i (by omega) chosen)
  rw [shape.1] at localBound
  exact Nat.le_min.mpr ⟨uniform,localBound⟩

theorem packed {s : Nat → Bool} {board : Nat} (free : Free s 90) (support : Supports s board)
    (yes : packs board = true) : count s 45 45 ≤ 18 := by
  change (decide (nearHint board / 8 + farHint board / 8 ≤ 18) && decide
    (nearLimit board (nearHint board) + farLimit board (farHint board) ≤ 18)) = true at yes
  have accepted := of_decide_eq_true (Bool.and_eq_true.mp yes).2
  have left : count s 45 22 ≤ nearLimit board (nearHint board) :=
    one_layout free support 45 22 13 (by decide) (bound_sound ForwardCap44.all free 45 22 (by decide))
      _ (near_shape _)
  have right : count s 67 23 ≤ farLimit board (farHint board) :=
    one_layout free support 67 23 14 (by decide) (bound_sound ForwardCap44.all free 67 23 (by decide))
      _ (far_shape _)
  have split := count_append s 45 22 23
  change count s 45 45 = count s 45 22 + count s 67 23 at split
  omega


end Erdos142Interval90.SelectedTwelve

namespace Erdos142Interval90.IncrementalSelected
open FourTermInterval Erdos142Interval90.PhysicalDecision Erdos142Interval90.ImplicitTwelve

/-- Occupied sites indexed from the right boundary, and the two compressed parity planes. -/
structure History where
  word : Nat
  even : Nat
  odd : Nat

def plane (h : History) (p : Nat) : Nat := if p = 0 then h.even else h.odd

def Valid (h : History) (s : Nat → Bool) : Prop :=
  (∀ r, h.word.testBit r = true → r < 90 ∧ s (89-r) = true) ∧
  (∀ p, p < 2 → ∀ m, (plane h p).testBit m = true →
    2*m+p < 90 ∧ s (89-(2*m+p)) = true)

def empty : History := ⟨0,0,0⟩

theorem valid_empty (s : Nat → Bool) : Valid empty s := by
  constructor
  · intro r hit
    simp [empty] at hit
  · intro p _ m hit
    by_cases e : p = 0 <;> simp [plane,empty,e] at hit

def insert (h : History) (j : Nat) : History :=
  let r := 89-j
  let physical := h.word ||| 2^r
  if r%2 = 0 then ⟨physical,h.even ||| 2^(r/2),h.odd⟩
  else ⟨physical,h.even,h.odd ||| 2^(r/2)⟩

theorem insert_word (h : History) (j : Nat) :
    (insert h j).word = h.word ||| 2^(89-j) := by
  by_cases e : (89-j)%2 = 0 <;> simp [insert,e]

theorem insert_plane (h : History) (j p : Nat) (small : p < 2) :
    plane (insert h j) p = if (89-j)%2 = p then plane h p ||| 2^((89-j)/2) else plane h p := by
  have only : p=0 ∨ p=1 := by omega
  rcases only with rfl | rfl
  · by_cases e : (89-j)%2 = 0 <;> simp [insert,plane,e]
  · by_cases e : (89-j)%2 = 0
    · have other : (89-j)%2 ≠ 1 := by omega
      simp [insert,plane,e,other]
    · have same : (89-j)%2 = 1 := by omega
      simp [insert,plane,e,same]

theorem valid_insert {s : Nat → Bool} {h : History} (valid : Valid h s)
    {j : Nat} (room : j < 90) (chosen : s j = true) : Valid (insert h j) s := by
  constructor
  · intro r hit
    simp only [insert_word,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
    rcases hit with old | same
    · exact valid.1 r old
    · subst r
      exact ⟨by omega,by simpa only [show 89-(89-j)=j by omega] using chosen⟩
  · intro p small m hit
    rw [insert_plane h j p small] at hit
    by_cases matches : (89-j)%2 = p
    · simp only [if_pos matches,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
      rcases hit with old | same
      · exact valid.2 p small m old
      · subst m
        exact ⟨by omega,by simpa only [show 89-(2*((89-j)/2)+p)=j by omega] using chosen⟩
    · rw [if_neg matches] at hit
      exact valid.2 p small m hit

def fromWord (word : Nat) : Nat → History
  | 0 => empty
  | n+1 => let old := fromWord word n; if word.testBit n then insert old n else old

theorem fromWord_valid {s : Nat → Bool} {word : Nat} (held : Known s word) (n : Nat) :
    Valid (fromWord word n) s := by
  induction n with
  | zero => exact valid_empty s
  | succ n ih =>
    cases hit : word.testBit n with
    | false => simpa [fromWord,hit] using ih
    | true =>
      simpa [fromWord,hit] using valid_insert ih (held n hit).1 (held n hit).2

/-- For each positive d, mark j+d if the history contains both j-d and j-2d. -/
def ahead (h : History) (j : Nat) : Nat :=
  let r := 89-j
  ((h.word >>> (r+1)) &&& (plane h (r%2) >>> (r/2+1))) <<< (j+1)

theorem ahead_clear {s : Nat → Bool} (free : Free s 90) {h : History} (history : Valid h s)
    {j i : Nat} (within : j < 90) (now : s j = true) (room : i < 90) (selected : s i = true) :
    (ahead h j).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [ahead,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_and,
    Nat.testBit_shiftRight] at hit
  obtain ⟨after,first,second⟩ := hit
  obtain ⟨beforeOne,one⟩ := history.1 _ first
  obtain ⟨beforeTwo,two⟩ := history.2 ((89-j)%2) (by omega) _ second
  have move (u v : Nat) (eq : u = v) (mem : s u = true) : s v = true := eq ▸ mem
  exact free (j-2*(i-j)) (i-j) (by omega) (by omega)
    (move _ _ (by omega) two) (move _ _ (by omega) one)
    (move _ _ (by omega) now) (move _ _ (by omega) selected)

def check : Nat → Nat → Nat → History → Bool
  | 0, _, board, _ => SelectedTwelve.packs board
  | fuel+1, on, board, h =>
    let j := pivot on board
    let next := on ||| 2^j
    let blocked := ahead h j
    SelectedTwelve.packs board || (decide (j < 90) && check fuel on (board ^^^ 2^j) h &&
      check fuel next (board ^^^ (board &&& blocked)) (insert h j))

theorem checked {s : Nat → Bool} (free : Free s 90) (fuel on board : Nat) (h : History)
    (held : Known s on) (support : Supports s board) (hist : Valid h s)
    (ok : check fuel on board h = true) : count s 45 45 ≤ 18 := by
  induction fuel generalizing on board h with
  | zero => exact SelectedTwelve.packed free support ok
  | succ n ih =>
    let j := pivot on board
    change (SelectedTwelve.packs board || (decide (j < 90) && check n on (board ^^^ 2^j) h &&
      check n (on ||| 2^j) (board ^^^ (board &&& ahead h j)) (insert h j))) = true at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with leaf | ⟨⟨inside,no⟩,yes⟩
    · exact SelectedTwelve.packed free support leaf
    · cases chosen : s j with
      | false =>
        apply ih on (board ^^^ 2^j) h held _ hist no
        intro i hi hit
        have different : j ≠ i := by
          intro same
          subst i
          exact Bool.noConfusion (hit.symm.trans chosen)
        rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne different,support i hi hit] <;> decide
      | true =>
        have extended : Known s (on ||| 2^j) := by
          intro i hit
          simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
          rcases hit with old | same
          · exact held i old
          · subst i
            exact ⟨inside,chosen⟩
        apply ih _ _ (insert h j) extended _ (valid_insert hist inside chosen) yes
        intro i hi hit
        simp only [Nat.testBit_xor,Nat.testBit_and,support i hi hit,ahead_clear free hist inside chosen hi hit] <;> decide

def good (word : Nat) : Bool := check 45 word (permitted word) (fromWord word 45)

theorem good_sound {s : Nat → Bool} {word : Nat} (free : Free s 90) (held : Known s word)
    (ok : good word = true) : count s 45 45 ≤ 18 :=
  checked free 45 word (permitted word) (fromWord word 45) held
    (ImplicitTwelve.supported free held) (fromWord_valid held 45) ok

end Erdos142Interval90.IncrementalSelected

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

namespace Erdos142Interval90.TailDictionary
open Erdos142Interval90.RankedTails Erdos142Interval90.TruthColumns

structure Entry where
  truth : Nat
  members : Pool
  covers : ∀ w, truth.testBit w = true → Occurs members w

def emptyEntry : Entry where
  truth := 0
  members := RankedTails.empty
  covers := by intro w h; simp at h

def zeroEntry : Entry where
  truth := 1
  members := single 0
  covers := by
    intro w h
    change (2^0 : Nat).testBit w = true at h
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at h
    subst w
    exact ⟨0,by decide,rfl⟩

def combine (n : Nat) (a b : Entry) : Entry where
  truth := TruthColumns.append a.truth (b.truth % 2^(2^n)) (2^n)
  members := RankedTails.append a.members (raise n b.members)
  covers := by
    intro w hit
    rw [TruthColumns.append_get] at hit
    by_cases low : w < 2^n
    · rw [if_pos low] at hit
      exact occurs_left _ (a.covers w hit)
    · rw [if_neg low] at hit
      simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hit
      have included := occurs_right a.members (occurs_raise n (b.covers (w-2^n) hit.2))
      have original : (w-2^n) ||| 2^n = w := by
        rw [Nat.or_two_pow_eq_add_of_lt hit.1]
        omega
      simpa only [original] using included

def unpack (n : Nat) : Nat → Nat → Array Entry → Array Entry
  | 0, _, bank => bank
  | count+1, codes, bank =>
    let low := bank[codes % 65536]?.getD emptyEntry
    let high := bank[(codes >>> 16) % 65536]?.getD emptyEntry
    unpack n count (codes >>> 32) (bank.push (combine n low high))

def compile (pages : List (Nat × Nat × Nat)) : Array Entry :=
  pages.foldl (fun bank page => unpack page.1 page.2.1 page.2.2 bank) #[emptyEntry,zeroEntry]

end Erdos142Interval90.TailDictionary

namespace Erdos142Interval90.TailDictionary
open Erdos142Interval90.RankedTails Erdos142Interval90.TruthColumns
open FourTermInterval FourTermInterval.Extrema

private def pages : List (Nat × Nat × Nat) := [
  (0,1,0x10000),
  (1,3,0x100000001000200020000),
  (2,10,0x10004000100020001000000010005000500030005000000020003000400030002000000030000),
  (3,36,0x100040001000f0001000c00010005000c0008000e0008000f000b0001000e00010002000e000000010000000f0008000d0007000c000b0002000800040008000e00070001000d000d000a000d00000005000a000a000000050003000a000600040003000200030002000000020007000c000a00090006000300060005000000070000000800060003000000070006),
  (4,64,0xf0008002d00120001002b00020019002b0027002b0023002c0023002b0000000e002700190013001a0000002a0013002000000019000000040008000e000700280012000200270026001c0025001000030012001b001100240012000d000a00230012000c0008001f00120002000300050014000b001c0003001c00050008000500030005001b00080006000b001200220020000300060014000000140011001f001e000a001e000d0007000a001000020000001d0000001d001c001b0012001800130007000000190011001800100003001100170012000b000600070006000a000600030000001300000016000000150000001400120006000000110000),
  (4,64,0x1000f0031002e000500170001000c000d00080001000d000c000a00300017000100000005000a0017001e000d0000002000120020001e000500000014001e000a00000001003100010022002c002f0001000e002c0028002c002e0033001a002b0019002c00270033002f0032002f003300280032002e000400280033001b000f00280001000400010030000f002f003100280001000500290000000500280033001d002b001b002b001a0004001b0004001d0030001b0030001a0029001a003200280001000200010029000e000800310017002b001d002200210004002f000e0023000c0017003000140002000700040003002a0012000d00200020001c),
  (4,18,0x20023002900200030000000310021002200280022002e002300130030002800290023002900190022002300200013000100330029001b0029001400010032002200170001002c),
  (5,64,0x640063006200450007006100600038005f003400050058005c003c0057005e005d0038005c005b005a003e00590000005700460056000000140000004b003800510038005500000053003b005200360008003d0051003500500034004f003e0021001200140012004d0038003a00350020001c004d0000000a0006004a0034004c0000004b0000004a0000001e000000020003000700120047003a0049003e0007003d004800000012000000470046001a00110043003800420038001a004100400039003f0034003d000000030000003c0039003b0000003a0000003700000010003400350000001300000007000600110000003400000010000000060000),
  (5,64,0x5007e007d005b00730063007c00450008006100040008002b0023000e006400730051007b006800220028007a00720029002300790063007700510070006a0022002f0075006100050008000d006400750068001b001200030006000700000017001200210076007500670017001c000a0074000e0028000e0008000e0073002e001200280012002e00720071006c00700066002b001d006d0063001b00110008001200190066001d0000000200070019001200640000002300120064003d006b006700190013005e00380047000000660038006900380027001c001a0012002300680008000600660039001c0000000500030029001d004f006300140011),
  (5,64,0x4001b000f00080033001d0004007e0080005b009d005b009c005e00940063009c0063002b009b000300110089005b002f001c0008007400310028009600630095004400010092008e0058009100940004007700930072008e008a0030008a008d004100920086008f003e0077005e0091008b009000610030001b008e00030079003e0086003e00530000007f003e008d0011007a006100870045008c00360033001b0033008a008900410088005e0073003d00040058005800410077003a0053004c005400060003003a003a0034008700460085004c001a005e0069003400840011006600000053000600830063000f00280081006c0030001d007f0063),
  (5,64,0x65004e00b0008000b2003e00b100a40092005a008e00aa000c00ad00ad003b0031001700a50051000c00080077004e000d000800a80051000d002f00a30035008e00af000c005c007a00a9005700a4007d00a7009f005a00ae00aa000d00ad005a003b006400510078004e004e000000ad00a300aa0000000a00a300ab00aa002100a9000d000a00a800a30021001e0049003b006b00610047004e0007001c00420035008400a7002100a600a50000000a000000a3000000a2008300010004003000280001008200a1006d00330028000400030002004700a1009a008e00800071006f0031002f000c00a000320028003300940071009b002c006d009f0064),
  (5,64,0xb9008600a200ac00b6009800b0005a000100300091008f0001008e009100ac009100b800a20098000c008000b90099008800440032008300b9008a00b000ad0092008a00b000aa000500a500920053003000790030001400b900b8003000b700050000002e007600b0009e00a2009e00b3008300b60099000f009800b3007300a2007f000c000a0031007f0001000e008e00730092007300a100980001000f000100ae00a1004f00290020000d00a8003100b50017001e00b400830001000d0002000800ae00a800ae00ad00b4009a00820078004700510022004f00a8000000200067000f007300ae0073000d002800ad0051009f0073009f0065000e0098),
  (5,64,0x31009e0001002c002c0028002c0023002c0027002b0000002700000004001d002b0028009b0063009b00bf000f00800001002b0020001200290019002c002f000e0027006d00bf000c00280005001d000a00120008001c00b900be00a1008f000d002300220023009f00bb000d002700200013006400bf0007006700010002000e002300bb00ba002b001900020000001900000082005400bc003e00bc00ba0043003900bb003e000e000700070013004900ba002300130047004500420039000100b400b6008300b3009e00b6009e00b9009400b4006d00010033000100810029008d00b9009e0032002f000f00a000b0007300b30065009200770091008a),
  (5,64,0x82005300bc004c0052004c0071008b009b005e0002001d0047005e00660034005e003400b900970001000500b3005a0001002900820000000100910032009e000100b3000100a20001009f0082007300820064000100a100b6008f0001002200920065000d000700a200c10001000c000100b00082005a0082004900220020009f00490049000000b400980082006500470042006400420042000000b900c10085003e00c000a7009200940091008300b90083000100b600b600970071006d0001007100b9008f00a2008f00b600be000100b9007100bc009b006600bc000000920054000100320081009b000f002f0071006e009f006d00b40099000e009a),
  (5,64,0xd00000029000000200000000d0020004f006700050014000a001e00b000b500b0007f000c007f009100b7008e00b7008d0000008e007900a5004d00c3004d00a200b500010031000d007f000c0017000500b7000a00a900ab007700b0005c008e0077005c000000a5003a00ae005a00a8003d00ad003d000d001700ae007f00c200a900a800a9007d00a6005c00a600ad00a90082004700b600c100b300540071008300b400bb00b3008f002b001b00020019001900110071008f007100bb00b4008f009f00540071009900910079008e00a50057004d000e002f00b9008b009f0083007100940094005e008200940086004c009f008f0082007700820086),
  (5,41,0x8200bc0047006600ab0000000a001c00010000008e000000a8003b00ab00a50005001b000100ab0082009b00a100830081006d00a100c400ae004900ae000000ae006400a80042009f007800780000008100c400b4006e00b400bd008100bb00ab0064000c002f0081008b00b4006f00c5006a007100bd00a100bb008d00bf00220027004f00bf0062000000ab0049008d00ba004f00ba0071008600ab00790081008d),
  (6,64,0x10300d700440102010100ce010000ff00fe00f60054003b004100390058003c00f900f60003003c003d003500f800ce004e003500f700f600f400ce005400f300f200e500f100f000ef00ce00ed00000008000600ec00eb004e00ea00d400c800e90038001c000000e7000000e6000000e3000000cf00c800e2000000e100e000df00d800ca00cb00dd00d7003600dc00db000000da00d8001b00120011003800d900c70045003800440038001100c700c900ce003400cc00d600d500d400ce003d003800d300ce00d200d100c600cc00cf00ce00110039000600000036000000c9000000cd00cc00ca00000012000000c900c80034000000c7000000c60000),
  (6,64,0x1300eb01120113012a00f60129003900120039012701170126010500280125012400db012301020122011f00190063012100fd006f0063006e00630120011f011e00fd0007001200640063011800fd00230012010c00db00f100f5006c005b011200fd0019005b011c00d500670038006a0038011b00fd001100d5011a0119011800d80023010e011400c9010d0102011600d8001200c7011500d80114011301120111006a0110010f00d800db00ce010d00d500cb00ce0013000000cb00cc010c00d1006700390013010b00cb0000010a00ce00040008001b0063010900e70065005101080107001d001200460038001b00ed010600f600110000010400d8),
  (6,64,0x15d0125001d0063001b0125015c015b015a00fd0077005e015900fd01580157015600fd015400fa01530152007e005b015100fd0054003e00860150014f014e0003001100d90000006100380028010e01300113012500c700440110001c003800d6014c014b00e5003a0034004c000000d20000007400390012010b000e0008008200800148014600020080004700ff006600f600640051011500fd0078005101470146014500fc001b0144014200fd014100f5000e0140013f0130013e013d013c00fd013a00f60139013800780137013601130135010701340038012d00f6013200ff013100f60007012f012e00f0012c00390064003c012b00f60007003c),
  (6,64,0x186014a018401240171016a0071009e0122014a017c01800183014a01820181001b0180000e0028002b015d017c017f0073006300080012001b00d9009a0063013f017e006e017d012400fd017c015b011a01300047005e001900d9011c014e009a005b0023017a017900fd017800d1001200d500330083003300280033017701670146016700ed009900630098006300970176017500fd017401730172014601710156017000fd016e016d009200800169014600730051016800fd01670011002f0063002f0012002800ed0100000000530163015300cf004100000080003c016000f60008003c015f01130004001b00770063015d00d9015e00fa008b0063),
  (6,64,0x1b200e501a700f0019b003901af01a101ae010500aa01ad01a800d001ab019d004e00f001aa00cc00aa003e00ad006301a900fd00ac003e01a800fa01a700f500a400dc01a6003b00aa00f3019a000001a5010201a400e001a300d801a200c700a300d701a000d80008012f012f00ea019f003500cf000000ca019d019e0000000600c6019b00d500e300ce019a00e500a3003800a40000019900d1019800ce01970146003200830177014601940173019301460002019101900156009f0080018f0146000e018e018d017e018c0146018b00fc00280144000f0028009200940033015d018a01240189017f007100830188014a01870176015d014a00820094),
  (6,64,0x1e4010c01e3017601e201e1009f01e001d1013701de01cb01df010701bb01c901dd01c401dc014601db013001da013d01d901440017012501d800db009f007301d601d501d4011f000d014001cf017601d3011f01a400ca000a010c019900c601d2011f011a013701d101d0011200ea012701ac010c00f001cf0180012b00fd00a8006301ce00fd0020010e01cd010201b40181019900db001e00c700b3007301cc013d01c701ac01c601050065013d01c500f000b0005a00ac01c301c200fa00b001c101c000f301bf013d01b300fd01bd00ed000f0133013301bc01bb00e70065013701ba00ea01b901b801b70012000800e700e701b601b400ff01b300f6),
  (6,64,0x20b014a020a01810028018000b6008300b301e60208013d01ff020701e5014a009102050204016b0203014a02010167000f007300320028000f01bb017700ed01ff017301fe016401f3015601ee016d00b3008001fc0146000f018e0195013801fb00ff01fa017e01f9011301f401ad01f80176008e009401f6014a01f4016b01f3016a008e01f201f1017f0005001b01f000d900aa003b00a50163000f014001400137018a0125000800510008010c01ee015b01c0016400a5005e00790150004d014e01ed0157004d000000a0005b0028017a01ec00d500b4008301d2014a01e8014a01e70143000101de01d6014001dd01e601dc014a01e50146000c0184),
  (6,64,0xf700e2017900db023000c6022f0164022c0229022a00130023022902290000022702160226022500e1011700bd0224002b002302230218006e00bf012001170222021a00190218022100cb010f00cb006a021d015c018000be003e0191011d00d200db010c00c6001b005b011b00db00d200c6010a00000220021f00bd021e010d021d021b021a012e021600230114021800cb02170111006a010b012e0000001300cb021502140001000f00ae008300010196020e021100b00083000c00080005019101e201e00210014a0184013d020e01f701d6019200ab009401d4014a0029015d020d017f01ff01f501e40124001400d900b4009e002c020c01870180),
  (6,64,0xb3008f00710250017c024f00020019022302210047006600bc024e011c014c0192017e0242021800270013024d01640032018a02390177002b0083024b014602410124020f0177020f0233003301ea020b0124024a011d024401920249017e0247011f024602280245014401de024301e20225002c02420241011700b4006d021b0124002c00280184011d002b002802400124002b009e00270012023f00db01830124023e011d01e2023d0186011f002c013f01870234013e022800230218018d023c006e023b023a018100970063020f013b0239022d01080238002b022c02370229023601170235021a006e0234016e014400be01c30147012d02320231),
  (6,64,0xc002800a2008f01e4011d0269026800ae026701cf023401d602250266021801da022801cd021d0263011f000e011a026201d0007802610007012e01d9018000ac025d021501970244025a02150259024c0197025801eb003201ea024c018a02150210002c002300b402100257014a0001003301e2018a0255021101de018a0239018a02550212020f018a020f01490033021200010032009f008300010239025501880082009b002b022300b40256009a00bf025501f701e20192017401f501e6014a025101970214014a0251020600b902050001002b00040028023902230252016b02390242002b0242025101f70211014a01960185019101240191017b),
  (6,64,0x27c017e0269027a02770211026a018a027b0185000100b300010194020e01880279022300ab009b00ab0278020d024f01de01e002440242000e021b027701f70269025400b6009e0032020c027601800097017d0244018a024c014900b6021402700214026a0184027301e0027501c80215024802700197026e0192027401ea0031018a01bd0124024402430001009f01dd01d7000101e20270021001dd0248000d021b02730272009f027102700212002201920269021301bf014301de012702440225009f018600a2026f026901c1026e022c01de01e1026d01370244022d000e026c026a012701a4011700ae0265000f0008009f0064012700ca00780260),
  (6,64,0x2b008a0019005e006c005e009b005e006600340183028b001b015b01c8011f0236011f000100040092007700330094028202810094017f015a027d0094006300920053008a005b00040058005e00380077003a001d005e0151027d00b301c10028006300280012007200380076003900120038019601280287011f02850284028300e50282011f0033001b001b005e008b005e0094005e01200281028000e0011e027d00da027e005e014e0053004c0086004c01580181016300e5001b00410011003400460034005e0034011b027d0011014c00be025d012700e002740214000102510274026f02740197027402540277020602580197024c025a02580259),
  (6,64,0x2910163028700df00770156015600cf008e0086009100860079004c02910289029000e5026a012801bd0125028f00e0000100b6019402070032009e025102110174025b020f021102510213028e014a003301f700b300830244025900b40259018a014a000100b900b9008300b9009400b902110211028b00b9008a00920058009201f2008a0041000f008000920083020f015d00920086020502890207014a01f202890032019200010092009b00630082007700b9009e0033008a028e028b027301e600830063002c0083006d0063009e005b000e008000230063006800380028005b0275028d025501d7002b009400710094020f028c015d028b01cc0143),
  (6,64,0xb4029c0023001300010244019602430196029a020f02430071009b020f029a0239022501200298009b024f0251021200b90086019601490191011e001d00110183011e011b00c90275029700b402960294021c0293023c01de01e601dd0214026902140001025802150212024c02140258021300320212017402070258021402770205025801e90091008a01ff01f201ff020501ff025b000101740201015d000f018400a2008300a1008300a2009e026901d7021501d701de01c8027501e6017402870258028d00920207020701560292028900010275026901e60031002800b0027a00b301e000b00080007f006300b5005b00a9003801ff02850269028d),
  (6,64,0x1402a301b9000602a9003500dd019d02a801b600d300cc01980000027b02a701ae02a400ac02a50030001701f001a20014001e001401a201ee02a300ad00a900ac00a901a5019801ed02a201a7019800a4019800b700a6001400a600a90000026901e9027501e00001000e026a0243024c024300010082019600e1008202a0027b015d026a014900010273026e0242026901b0027502720274021200a202540001024c00010215027302140275021402510214025102050001020f0196018a0196015d00010255024c025902750254029e016b025801d70001007101de0149002b001b027301d7027302480215029d027502130001002c0071018802580254),
  (6,64,0x27501c4000102010277029201ff02b8003001f0020f0214027702be02bc02a1000102b4020f019700a201e5000101ff01ff0291000100b00174020901e6013d020f016700320177020901c9020101f000910292020101bd027702bb008e007901f102b601ff02ba01ee02b901f302b7007902b6009100b5007f00a901960209003002b501cb01b8012601ac026902a6003101bd01e302a5020f01d702b302a401bf02a1001701a202b102a202b001980001000c027b01e4019601cb027b01a402af01b8003001bd01ae01a30116019d01ff02ae00b000ad01bf01a9008e005c02ad01c90005005c00ad00a3015900f000aa00a3010901c901ed02ac02ab01b6),
  (6,64,0x1026a0001027401de0184026a01e402730186025801ea027001dc026e02c2026a02b2020102b202b202bf000101d6019601b901d602c500b6008f019601bb0184010c01e401990244022c01e2026c002c022c013e02600001026e01d602c200a101dc000100220279026600a1004f01cf02c1027902c20029026602c402c302c2000000c402c101cd0000027702b5000c0017027b02b201e402bf003000b50017001e02c002bf02bf0000027402bd0030015d00010269024c017702750209027401e5000100910269026f027501cb027402a6026901f6026901d301c801ac01de01bb01de01b900b001f600aa01a900b0008f00b0007f00a2007f01de0209),
  (6,64,0x2d1021e000e0007013902cf0136010b02ce02cd0229003902cc021d0007000001140000000700420112010b02c30039001300390275026f027501e90196019100010081008102c6027502950258029d008e029102b4018a024c012801740214017402050251028c026902bd003002bb027501d7024c01d7009200730001008e008e00a5000400770077005100b6026f017401d7017402c8025101d7020102a70091007901ff02be003000b70079004d001402b900b6025401de01280258021200b60259000101dd000100ae00ae01d4000100a20001027002b402b2000102790001020e0258026f020e02c60001027700010030027b02c00001003100310017),
  (6,64,0x2150256024c0233018c012d02420124000100b402d90234025101eb002b019302d80224002c006d022c02cd000e02d6002302cd0033018a022601bb0237012d0239022c010600e20244013f0177012d024401390249023b0135023801e201bb022c012d013f0114012d00e202ce012d01390013026c00e7022900e2018d023b02ce022902d50231012a00e20239024302230124015d01240019001202230125022100db011e00db002c019202420125021800db021800c7002b006d02390193020f01ca02d40107023702cd02d3023402d2021d017401c4009f004900bd00ba00020064001900bf006f00bf00780042006a003902c402cd001902cd009f0267),
  (6,64,0xae00a8022602de002901dc019402a0020e025002550250002b0019015d011e0188024f007100bc0250024e00820047009b0066002b009b001900660122024f0121014c000e0064002700bf002300bf020f012801740213025802e30215029c0167012d00b400bb025101ea02410218021502960033009e0270029c01dd026502700296024402e202440193002c019301d6021b02730271024c013b026e0177026e013f01bd012d0022024201e20140026e018a0266012400a100bb00a1029c02e1022401dd026702b4017702df026401e202d601d1026101e202de024c01ca026c02dd02dc026002db025f026901c402da021e00c4022402c300cb02440177),
  (6,64,0x8e005800b70041000e007300ae0080004f0063008e005300170012005c003c00a6003902e7000000df0000003a00cf00a5004c008200580058000000020058006600380047003a0013003800190041000400030053000000030000003a0000001b001101ed017b02c40221000d011a02660229000a001202c5021a0002001b00190221000300120221000002c4012d023f00cb012e00db0019022900190013000d0008000a0006020d015b01f0001101ed0000000701bc01da00ff01ce00d80112003501cd00d501a20000000600350199000000470000006c0063003a0038000700060047003c011200d800030006000100ab01e2021b000100a1017401cb),
  (6,64,0x200218011a012f0266012502c300db00ae004900c400ba02ec0000011200000002000802c4022900e9000002c300e202c3000002eb000002400117022100c7000200070001000d019100d2000100290081008d002902c4008d02b900a5019a009100b7000100050005000000a500000003003a00300014000102e5027902c4020d02b9000500140022026602ea02c5026c0000012e025f02ea02c202c500000029002000c40067000a001e01ed02bf0014000001ff02e901f3019a01f0000000a5004d001e00000005000a01ed0199000301b8003a003500a3000000220023027b00e100e100000047011201ed011e00e102980066014c00d200c90030001b),
  (6,44,0x22200000001000002260222008d024e0002000002c500e702c300c700290000008d000000b7000000ab02ec02c40000002002c300200013001400110007005100a8003c00ab00000029008d021b012e0226026c000102260240022102a00112008100bc0081025002c6024e0019000000190011011e00c9000100020082000000bc000000020047006c0066006600000112014c01d6011a02c5012e01e2000701d601bb0266012d01db011401d800e2),
  (7,64,0x32d032c032b032a005a003e005100fd032902f700fc00f6032802f100fb00fa00f500ce03270326032503070051030503240323032202f100f50320031f031e031d031c0012003800ed00e4031b031300de00cb031a0319031803170315000002f30310000600e803140313003b00e5003500ce02f802f60039000000d0000002f8031202f8000000350311030f030e00de030d030c0000030b030a03080307030602ff030402f10303030200d7000003010000030002ff003e02f802fe02fd02f7000002fc02fa00d002ef02fb0000003902fa02f900000038000000cc000002f702f602f5000002f4000000c7000002f302f202f1000002f0000002ef0000),
  (7,64,0x3840331014303830382032303810380037f037e01280117010500d8037b037a013300ec03760375000801300374034c0373034100ed00e203720313011d00db03710370036f036e0051036d00ea00c8036b0312036a0310012803690368034a036703660365031c036003520028035d035c035b035a0340011d0359035802fd0357035603550038035400ce00630038035300ce0352000003500302034d034c034b034100e0030d0349030a034500c8010e00c903420341001200c9003800ce03400000033f0000033e02fd00c602ef033d00ce033c00c8033b0000003800c8033903380337032a033603040334033303320331033002f10105032f032e0000),
  (7,64,0x166016503bb037d00530164003a00fd03ba031e03b9031c004100f6016100e403b80313015500fa015200ce03b703b603b50319005103b403b303b203b103aa008603a103a902fe03a003b003ae03aa03ac035e00630305039c000003ab03aa03a903a803a703a6039602ff015503a503a402fd03a303a2039c032303a0031e039f031c039e02fe00d900fa039d031c004c02f8039400000393030a039b039a0399031c0398031703490343014d00e50396031c004c0395039402fd039302f6039202fd03910323039002f200380311000f00280073014a038f035a01490124014300fd038e038d038c0363038b038a00730361038903880387035203850326),
  (7,64,0x400037e0167012d03c4037d0185012403ff03fe03fd037c007303fc03fa03b603f90377003303f803f703e203f603f503f403c503f1037e03ef03ee018503ed03ec03a803eb03ea03e9036203df038803e703a203e6035e03e4038003e3037e001b03e103e0036603dd037a015d013003db037e001b03da03d9035b03d8034c03d7034103a703a800d900db017b03590330030a03d6038803d503470063036d03d3032303d2034303d003af03cf03ce03cd032a008303cc03cb039c03ca03c903c803c70077014a03c603c5016f014603c4032a016c016b016a00fd03c303c203c103c0001b00630167016203bf037d0086003e005e003803bd039c03bc0377),
  (7,64,0x14400f6043e043d043c043b01bb01be043a042f043904380437037d04360435043303780432043101b501650430042f041c042e042d040c01b100e4042c03120128011f01b0042b042a04180429042800080051012500fd0336032200e000d8010c00f000c700ce01ac042704260425018000fd008f04240423042204210409018100fd00fb0420041f0407041e0310005b00fd005b003800d100ce00d500ce041c041b041a040c04190418010c00d00417040c01a10000041600000414041303180411040f0000040e02fb019d0000019c00e5040d040c003e040b040a04070409000004080407003300280094006301960195040304020004019204010380),
  (7,64,0x155042001520407047c0310047b03c0047a039a0479031c006303b400b3019700b3008300b30478045f0477045f036001eb014601ea014601e90476047503c00474047304720471046f046e046d043b046b046a01de019504660465045c04640463044f0177012d0462042f04610460045f0387009e014a009e006300830361045c012f045b044f0127045904580457037b0453019201300450044f00280130044e044d044c00c9044b00ce044a0422012500db011d044904480310000f007301bb014604470336044603c501ca010701bb01c900ed00f601c80445044404150443044201c40146044104210440043f008001460080006300ff00f6007303cc),
  (7,64,0x177014600b3044704ab03cb04aa04a90174019704a804a70206014604a604a5044704a40196020204a3047004a103cb04a00467049f037d01740200049e0470048d049d049c043b01fd0162049b042f049a0499049804970496037d007304950436049400330083015d014a0092044104910423048d0493018a014a049203c5002800630184013d0073033601f7014a0491049001f5014a015b00fd016c048f048e0422047f043f03cb03c0048d043d048c043b048b0423019101ad048a043b005304890480040a0488042804870486048503c5048304510051032201ef01640482043b0086048104800422047f042e047e040c047d0422014d00fa014c040c),
  (7,64,0x225036904cd030d04e303b004e2033804e103aa04e0030404de00cb04dd035e04dc02ff021a04db04da032c04d903aa002803e103e1035904d802f704d704d604d502ef033404d304d4030700120315031504d104d2000000c604d104cf031e04ce031c04cd034a021800fa0219030d04cc000004c6030a04cb039a04ca031c04c8031704c7000004c6034302160000003e039504c504bc00b60214047804770213014a0212014a04c2047304c10471000404bf04be046e020f019204ba0471003304b904b804b704b6046404b5044f04b40490015d0124018504b304b2046004b1047704b003de04af037e008303fc04ad03c004ac03dc0032008301de0209),
  (7,64,0x4fd04940524039c04ff03dc00bf0305033d000003ab03c500860523024c018a052203f5051c04f0051b03ce0149051a051904ed024402430248011f02480516051504150514037d0244051305120369051103f5050103c5050f0360003203e503e5050e050d035a014903ed050c0359050b050a050903630028050805080507050504d3050203800501037e0500034a04ff036604fd037a04ce0341002803da04fc03a804f904f804f703ce04f6032a022504f504f404db04f303c90233012d04f2032a04f103b004ef04ee011d04ed04ec04d1022d0107022c016204ea037d022b021c022800d804e9037804e8037704e703130228032f04e6000004e504e4),
  (7,64,0x25c00fa02510197053b0406025b014a055904990558040400010549053903f8054705570546053c055604bc002c04a1055503bd0554055305520551055004bc020f054f053103ed0549054e054d03f2050d051e054b0506054a03f005470518054604bc054503e2054403f505430517006d03cc0542039c054104bc00330540053f053e020f0177053b03c7020f018a053a05360539053805370532002b03f8052b03e1052d05360535053204e20334053403f0002303bd052403150533053203b303ed05310530052f035903d0050603bd04ed052d04eb052c03c5052b03e20223016b052a03c500bc03a1052902fe052803b00527031c05020526052503c5),
  (7,64,0x5890473058804710587045a0586046e0584046a024c019205830471003204b904c304b70582046405810490018a0124058004220244013b01e20209022c014601e2057f057e04f5057d04a9057c04a501e20202057a0470057704680576046701860445026b016201e205750568057405730493000e00730242014a0571033602250117021b013d021800fd021b0570056f04420032056e056e04b3056d0421014904b3056c044900280124002803bd04fb0304056a043d0569043b0568045a021b01ad0567043b0265042b05660418026404280565040c056304860561043504f404150560045102600427025f0425025e0164055f043b008f0481055e042e),
  (7,64,0x152031105b9031e05b8034a012500fa05b605b50251025305b204700001003202390214000104c40539056e05a805ad024402140556053c002c002801e201e6000e057202510214055205ab05ac04a7020f05ab05aa04b304a1051a05a8057b05a704a7053904c00226027a05a604a70082044105a5042305a4049305a3043b058905a205a1053c05840578055503cb05a004bb0064033602510254059f04a700b9059e04a6049d01ef016b059d04a4059c0526059b03c500830495059a049402580197024c05570598051a0597055305890595058804a70273059305920564024c0177058f0470058e058d058b045f0032018a00b600830032050d04780360),
  (7,64,0x47b039c05f605d205f505e705f205eb054803ee05ef03a805ee05ed009405ec05eb05ea05e805c605e505e3033905df05e405c9030805db028a05e205e105e003c305df0092008605de05c205dd05db016c028903c303af05dc05cb032705db007705ca05da05bc03a30333016a05d805d704eb0028003e05d505d40288021c057205d6031a05d405d505d202f302f100af003e03b705d4005a016400a7000005d302f103b7039c03b505d202f802f103910000036a000005d105d0028605cf03a005ce05cc05cb05c905bc05c7030903e005c6027f05c505c40317008605c303e203a805c2039305c103a6015505c005bf05be005e05bd05bc02f105ba02f2),
  (7,64,0x5a905fc00b3055b059d03cb062005d606150619061f053c061e053e061c061b061a05f00617051705490614055205e303d005df00b906130612061100b90083061005df025102050033008f05cc05fd00b9008f04a105d60092008f060f05fd00920254060e04eb008a006300b8003e060d05d4049a03cb060c05d60552060b060a053200b90609053a060803f605f0009405ca053f0607016c0606053a04eb03b303e2015d016b03b103c506050526036703dc00b3021401e9014a05a903f3060405f3038e0603009205f2060205eb060103af060005cb025b05ff05fe04bc028d011f046b0517028d051603ff05fb05fa05d403ff03df05f905f8037105f7),
  (7,64,0x55204c00196027a064704a7047405a20557053c064604bb0639059605b704a7063905940275059305a90644064306330596047100010092000f0083060405e4063f053c0174063e063d0564063c063b0604062904a6063a00920094009206130639057b063804a7000f005a063706330636049304c404a2057205fd063505780572048400b3008f06340633043e049d00c1003e06320631024c01d701740630062f045a048d062e0004007705e405da019101560287062d062c062b00b9062a04c0049006290628016c0627047f0626008a005e015b027d0625045a018401ad0624043b0623041500b604ab0604047800920214062104bc061005fd05a90478),
  (7,64,0x29b016b066c066b0239066a052d0608053905e3066805c9066604df054405f002990665066405e006630532003303b303f803ed066205c20661053001850660001b065f017b065d065b04eb051205e70242016b022b065a008f052300fb03a505b605960615065705b60656062204c506550618065404bc00b6055b065204a406510616062204ab06480650064f053c05b6064e00b900940251061f064d04a4000100b305520645064805ad054904ab04a105fd06040645064805b3064c063305a904ab05a90405049a05fd00b305af063505ae000100b6020f021400010604061504c00648064b01960207009205e40251064a0649049001f7028b0648057b),
  (7,64,0x680054f0686054c05b6061d067d04c5067806190685055b00b404ab050f03cb05b604c50615068405b60683061506140001020f05b606810251026f0547068200010552067d06810547061d002b05cc0680067f020f067e067d066f053906190239026f0537053c0071052e066c067c054305ae051106160533053c00b9067b03f7053e016c067a054903d0061505e3020f060a021501d702150679059d05fd066c0513067805f205490551067703ed061505f300330676067405e70672053e067103d004e205df023906670670061100320028060105df020f015d03d003340185065e002c0083002c008f055505fd02150295066e0536055505d6066d05d4),
  (7,64,0x69e02f7069d031c069c03a602a103a5069b02fd069a030a069903a20698030700a9030506970323040902f101980320068505b70001063906850679068c063f062206450685059606850642068c059406550596062206570655065606960490066c069205a8065006710645068c05ad067104ab069404a200b6008f0001024c000104c2066c069305a8064b069105e40226020702260690068f063b02580214054905ab06150629020f068e068d04b3003305cc061305c9068c057b066c064201e2027a068b04a70273068a057e056402580254068804a700b6059e0687049d029f016b029b048f061504ab062204050258064f067d064f067104a1067d061f),
  (7,64,0x17a011300630113011000c806c203d106c103c706b904fb06bf06be06bd03ce06a3032a01d3044506bc06bb06a503c906ba03c700b0005a00ad013d06b904d806b803c502ae01c906a0032a01f601ad01a900f006b706b606b5033806b0032a00ad033606b406b306b20304069b031c06b006af06ae033101a90442069b06a901b901b80177016201b001a101ac019d0439049706ad06ac06ab0000005a00f3005100f000ff01b601ad00d000f000cc03b706aa00510435032406a9031406a800f0042506a705d002a6065a06a6034a06a503b006a4033806a303aa069e030406a2030906a1035e02a4032f06970000069a032c06a003aa007f03a1069f03a8),
  (7,64,0xb001e6000c002801f6014a026a018401f6013d00b0020900b0008302ae014600b0007300ad006301a900fd06ba06b606ce03ce01f604a906b806b301de019201e6014a01de012701c801ac01e0017e06cc06bb000f01400073013d01400130013d00fd01c401c90184010c013d00f0008001c9018e0138007301370137011300f000ce049606aa013d0442031d06a902b4051306cb05e706ca03f506c903c502a6051606c7041500310028007f014a0017001202a500fd02b203ed06c603a806c5036600b5014a00b5006302a300fd007f006300a900fd00a90038019800ce06c403a206ae035e02a1038306c30323017600fd017d0113006300fd010200ce),
  (7,64,0x6ee06dc01e604a9044606b306ed055706ec053c01e5014a009102140292014a0201054f06eb053e06ea03f500a2021402b5014a06e8061b06ce03f002bd047606e703c00211014a0259017e003301920094014a017f00fd020c017e0083017e06e606e506d903c706e4055306e3053d008e01e606e2053c01ff020906d803c701ff027a0291013d06e106e006b906df020f025306de040606dd040403c80406009201c10077013d017301c901f201ad015600f0049a06dc0073057803c106b306db053206da053606d9053206bd03f006d8053206d7053e06d603c506d5060706d403aa02b8067a06d303a806d203b0047c031c06d1061b06d003c00001000f),
  (7,64,0x102750269019702690209027401970269063f06f906df027501e0059306f706fa056400a2008301de01400214014a01de057501e00137003201920083014a026a019706e1044706f9053c026a01cb026a020901bd01460269059306f806f706f404a900b0044702b5014602a300f60474057906f6040606f506cd02b401d70269068a06cb045a06f40493000c007301bd014a06b9033602a7011f01e4013d01a200fd06f3044200a206f206f1049006f0042106c9043b02be014a02bd048f06c6042206a5043f069d040c007f03cc02a200fd06800557000101de009201e6019601920207014a01740209019601840207013d00b302090275025a00b301e0),
  (7,64,0x71a0404071906bb027a01ad0718066b026e05130717036907160536071503d107140532071304fb071203c5071104df071003f0070f03aa02c204f5070e04db070d03c9070c031c070b0532003103f8070a03ed06f004d8070905300708035906a4050607070338001703bd070604ed070504d302bf04ed070404d100010258027402140274064f070304a404c2059500b902140702058d0258025900b6025902b401970701063f06e1063f047406ef0700040605a906ff063905b006ee040600b30695044706df0201021406e305ad02b4021406fe053c026a01e606fd065606ec04a70277021402bb014a027706fc06eb049006da04a506d6043b06f004a4),
  (7,64,0x738051a025502140215025907370682073607350734053c07180682071806e9073306820732054f06ed067f073103ed0730054c072f051a06e60557072e071f072d06e5026a072c072b071e027301c8066c0557072a06f7027502090729040601de018401e6013d0001068607180513071805570728053c00a1008301dc014a026e0692072704f502b4054f072603ed0031018a001701240725050602b2051a072404ed024401920210014a0256017e023400fd07230722071806e5071403c701d6057f0721057007160553026a01bb070b03c701e4010c06e4053606c1033701e4071e071d04d501e201cb02440253071c0406027301b0018601ac071b06cd),
  (7,64,0x73605b7073305b706ed05ab073305b507300557067d05b7054705b7066c064f068c06950589065805b605b7000106550615065605b605b3025106fc0622064f0655067c073f053c00b605af04ab04a4073e05ae072e072c072d064f068c0593063906ff0655055a0275063f063f06df0718069202150214027301e0024c05ab026e01970723057f073d063f058906fb058906ef0001047407180693073d05ad072804a7026e0214073c0447026e024301d601e60266014a073b04a9073005ab073a056d06fe04a702b4018a02b405ab072604b306e404a5003104a106f004fb02b201240736064f027002140739064f06ed054f06e6054c072d06e902b40557),
  (7,64,0x275025900b301e600b30073072d0752027707550754053e009100940079005e075305f002b805ff0001061506c20614074f061306c2075006a405df01ff063e06da061106e10614074f066206d105df01ff01f206e10750074f05e306b705df008e05e4074e05c906b7074c069905db0291063b0639066f0032008f027501b0074b053604c40405057203c100b301c100800051049a03c103b7032406e6074a0277074906da0608073205e3074605c9074705cd06ea05f002c705e206d205e00091060906f1053e074605c20745060702b8060606d205ce074405cb007905ca074305bc074205c602b705d8047c0317074104eb074005e7018a016b0288065a),
  (7,64,0x6e30650000105a904c404ab0639069504c4044700010648072d064206e3064b074f05e4027b0207075a063b073a065606fd06290277064a0754049006da063a0091061302bb028b0686064201de027a075904a70275068a0758056405b6064f0655064f01740214017401e60733064f07330683072d06820733061d0277061f073006140733061f06fd06140001017401ff01e6055204ab05b6073505490405060404ab0648066f0650053c009200730174027a05a9044706ed06820733068106ed061d073307570277075605b6066f020f026f060a053c0686067c0522061602690214026901e6000100b9008e009406fd05e301ff065002750214027501c8),
  (7,64,0x762000003d00338008f03a10547064f067d0735068505af066c065306150683025107610685064f027501e606e6054f000100330201060a06850752065506830760053e071506140736061f073a06140001019606c20339027b075f0685073506940447067104050275027a0001068007360681075e0613071806690737061d02790667075d06110730054f06fd066206e6067f0201067e003005cc02c0065e0685066f066c07520244026f0215075c00b6067b0619053e029b067a065506530001062205a9063f063905af000105b6073306560733064e02770211068005b70686064f04740658063905930639063f065506420701064f0031008307010593),
  (7,64,0x69404e207a0079f009f050f04f704f603cd079d0589079c02440242051105250584079901e2013907970796000e013f05630795022c0229049f07940225021804ff04ca038f0793076d0792079107900064078f078d078c04e804e7031b0310024c0513050b07880787078603ac0785030602f607840380078307820399030a0781033b06940780071f03c7057104e0077e077d04f7077c0248077b04f3077a077903c7009f00bb0778077707760775006407740773077207700039076f076e022c02c9022b022404e304ca076d076c0561076b04e807690228076804da033b02cb02ca0049021e0767076602c90000021900cb04c6033b0765076200420764),
  (7,64,0x7cb07a4000107aa05a904c5058b050f0215055600010589058907ca068c07c900010244047407c7058907c60244022c07bc07c507c4056705a9045f00b6047807c207c106240460058b05710273072a057d07b5058b07c007bf07be068c07bd01e202e007bc0470057307bb058907ba058407b907b70468057607b6018607b5056f07b4027302d707b30470056a07b202d002c907b107b000b606f204c407af0589079a009f07ae07ad07ac071a04ea054e078a07a1078903ae0785066c077f051d03c700b4050f055407a905a9053d07a803c207a7077c071a07a4006d077407a3076c07a20769054c053207a103f00601061b0001002c0694055504c40521),
  (7,64,0x9f04470001066c0686055706850556068607bc066c068b06220478068607c206860590068605ab0759058d068507d000010273066c05b4068c07cf066c07d8021502d0058b04470622056d003204a104ab04fb06860700066c071c0686054e054c07890685077f066c0682066c06e90549054c066c05a10686051d066c079e051d07d60700079b0549050d024c054f0549050b00320540066c04fa079e03c7024405a107d403c7022507d3024402e3024402d00215029c066e07a6067103d1050f04fb003203f8072004d807d10338065504c50549059906860518059907ab048503660001058b068c072a05a9064f058907b8009f057105a905b1068c07cd),
  (7,64,0x10685054904a10671055505b6061f0680060a0655055b067d054606220614067807e1067107a5058b07a507a507db0680061d0001053904c4050b053907e803d00308063904c5025801d7068c07ae04a105d504c4050d04a103bd0555066d05d502f306550752061505f202510755062206840552067600b905f203f607e70001067804c4061406910668053907e102550546067007e600010071069107e502550250052d07e405a90614069107e10082066807e307e207e107e002e407df066407de068c07d2002c00bb069407a5055507db009f029600bb00ba07dd07db07db07620686074a0251074907da05cd07d90607065505b1068507cc05490557),
  (7,64,0x71607a90701053d073c07d501dd0265071607a6073c078000ae057107ee04e007ec077c01d407b5070d077a01de01cb02730265058907cd009f026702650264006407b9026007b40274075c073003d100a2052e02bd067a06150613066c05b7066c0679065505b7065505b30258026f025806fc068605990686054f055703f5067106140001054700010239067d07e90239053700010215068507d706780613066c0669065506820549054f061506620686067f0001067d07aa07a5000106910639064f000105a80655067905a807eb067d07ea0001068c063905b70001009f05490645069407dd000100b405a90645068c07ce00b400bb0622065600010671),
  (7,64,0x65505af06860759073905b7072d05b706e605ab072d05b5073a04ab06e6051d0718053d072d053d073907d701d607f1066c05b10739073507f004ab073a0720073a03d1068605b1063905b1073a064f072d067904740595073d072a047405b1047406fb070105ad027406fc00a204ab047406f606d9078906e6053d07390556070106e00739077f066c07cc009f07c906e6068206e606e9073a0682071805a1026a017700ae006d0718079e06d907d60273025601de0177000101e201e2013f01de01bb01e2021b000f01bb01bb012d009f02710271023b06f604370274067901bd012406bd078906a30785072e053d073c050f072e07ef0718077f01dd072a),
  (7,64,0x1b0012010900ec07f903750003013000d2034c00cf0341001100e2017b00db001102f800d900c905270341001100c9003400ce03bb032a03b802f100110038001100e403300313004c000000340000039e07f7039d02ff039202fa0008001207f6034007f500f6003c00380051003800e000cb00060000000600c900c60000003500c800120000003900ce07f30307003b00000035000003300000072d0656068605b7063905ad0686067906860653073003d004c40572072d068306ed060a025806790736054600010194073607e907f20668075e07e102e507eb075d07e606fd061306e60748073a0683072d07570655066f06860752024c026f0258075c),
  (7,64,0x80c031c04e00352035d0809001200db04cb034c04c800c80013000008080331023100e200130038022900e403400310021a030d08070307077202f100cb0302001202f802f802ef034002f600cb0000034002f20191012f0003080500d204570804044f001b0130005e044d014e00ce017b044901730146016d00f6010901be0803042f0802042f0488042e00cf040c00d900fd015700fd014c00ce0488041b0011040a00d200d0004c040b00340407047c000008000370012f00c903870035012f000000ca000000ea000007fd00ce00e700f600e701b604890409003c00f600e7019807fc0312031a07fb07fa0312000600350322000000c600cc003e0000),
  (7,64,0x81805be003a05bd081702f1031a05d202f30000081605be033002f203930000002b00280223014a000204bf00190811002300120007031a048b04b30815044905a4043d00190423022201ad0814043b0066040a00420322057103870813012f0569044f012e045705610453022d0238026c01c9022900f6026c01be0812042f07670431021b0459081000cb0007005107730322021a00cb012e00f000cb00ce012e02f400280811081104490457000008100418012e00d007b0040c0264000007670413025f0000080f050e05440380052c037e080e036602e6012d052b080d052a03aa001903e100130315039e0359052f04d6039202ef0528031e022100fa),
  (7,64,0x2800120185011e03340000002300630023003e066d05d2034002f102990832052805ce07e805cb07e205bc080e05c608310317001b039e017b08300004005a082f0633082e0633082d063100920829007705da082b082a00080063082906280058005e0008003b082806310827063108260000028508250003003a05da081700d200cf00df082408230411008608220628047c0155040b00410034014c00c8082105fb060d05db001b003e081605d40003003e082005d40041003800110000038e07f8081f05ed07f5081e007705ec081d05ea03710353036f081c081b0034005e003405ea0000081a05cb07f305db0053004c08190393015500e503270333),
  (7,64,0x83e03a8080203a602b703a5047c030a000c0008000a0012005c01c9005c006302ac00f600ad005100a30038012700ca0008012f010c00c6003c01b6003c00eb005100ea02a70369001e000002bf0359083d030a00a600fd00a60038010b00c8083c0338083b032a06a1033101a3042700ad003b00a300f006b202f702ac01b601a900d0019800cc00a30322083806a901980425003500cc02f806a800350411001e030e02a4030d0838000006a2030700a902f8083802fd019802ef000e005a08370633076d04840226083605a4062e0002007707e305da02220156022208350834062b0033048b01850833002b03b30019065f066805eb001b0011080705db),
  (7,64,0x84804e402c203690847030d070d03b0084603380845030402c3035e001703e108440359084304d607fa02ef06a204d3001e0315083d04d10196014001f0014a075a049306d7049002ba014a02b900fd02b8048f06d3042206d2043f047c040c0140012f013700ea01e4014601a401b801e401c901a200f601d3042b06a6041806f30428000a005106b20322001e00d8019900f0007f0424069f0422069e040902a10420069b0407069a03100004014001910130015600fd0191010c0079014a02b600fd02c003ed08420366005e00fd084103c700a5013d084003c502e901c906d4032a029101ad019a00f0005300f3003a00f0016300d000cf00cc083f03aa),
  (7,64,0x47c02f6084205be004d05bd047c02f102790214085005ad073404a7073205ab0201018a020105ab073104b300ae007301e201400271013701d601b901d602090266014601d6057507170574073b04930712043b000d007307ee033602c2011702c5013d02c300fd01ce04420031056e070a04b302b204b30708044902bf00db073705570030018a023901920188014a084f0532075d0536084e03c5084d03ed073105300802035901e20127084c03f5004f006302c100fd001e00db013f0130023b0113021d00ce084b07f3071003ce070f032a02c50570084702f401e400e7019900c6083b0000019904d5026c01b8026501a10260019d084a06ac08490000),
  (7,64,0x4200390229000007670762008100940030001b085d0339084605df02ea0690027b0191083c07f301ed085c076d03c10279066a075d0608085b05e3085a05c9085905f0085805e0003003b302c006600014065f000c00830017006301ff0630075a062e00050077074e05da01ed01560857062b0091062a0746062802b8062706d2062602b9027d00920083008e0073085605df00580051008e007700a5005e00b7005e004d0034085505e3083c05df083c074c06a205db02e7062d008e0053074e05c2005c005102910163085405cb00a505da085305bc019a062b031a0324003c003502c705cf085105cb084205c6004d05c5007905c30743039302b705c0),
  (7,64,0x8810880000e004900710668087c07e80866078807e8087f03080330038f050803bd0315066d03400676087e03e0087d087c07e107e807e0008200bc087b087a02ee024e0528080c087907e00047087807f9087707e0000002ed087608310000002300ba076d07db066d076200ba000001e207f1021a080a0064077305890875058608740872087108130870043a086f086e07b0086c086b0417031005710773086a0869056a0868026c01ce076d0765056108670767000000bf0039000e0023076d066d0866080b085e080700e700e208080000000700130007011407f608630861031007880000085f0000030302f6085e077508080039004900ba07670340),
  (7,64,0x772000000d20000085007eb0001002b00ab009b085b07e806a40308000f00080572031a06ea07e7085b07e10001008207f207e502e50278075d07e407f207e100ab07e3088907e2088807e002ec0883085807de02c5088702730271073c0571073b07b50001000e01d6021b084c0525000c01bb000d002301e4012d00ae006400a800bf071004f606a3079d000e011a011a011401bb00e7021b012e000800e7006402610261010b0437031401a200db06a10785085d07800710077c00ae004907ee077701d40264070d04ca00a8077500a8077302c1003901ce07b40049000000420867000108850239022302990884069107e3019407eb068f088306910882),
  (7,64,0x24f00fd088f03aa085803b0080204d6021b00ca088e036600670038011400c902c3033101990000001e02f808570428083e042202b70420019900f6019901b601a3000000a90000083804070003012f00d200c900cf00ce00d200c6004d00fd0802032a019a00d0000a000600a30035001e030d00a30000019800000007003b088d0631076707fb0222000007f908170019039e07e205ea017b00c9087f05be087702f10003003b088c063100530853003a0817088a0353000600380853047c083d00000817000007f905f707f50038003a003400190012022100fd0011044907730035056500ce08620312012e000000110809080e034c080c02ff03920000),
  (7,64,0x70000009b0878086600120896087f07f60000087e0000033002f6089607e0087f0000021b088700420000081300000895086307fc03100894000007730000000600e2008d005e0014001101ed00d207670324085805ce089305cb089205bc0014039e000a0063001e003802e708250857041b08530817007908220743047c02b7040b00580063089105db00a5003a00a5000008530393019a0000004d000002c4014a08900493084e043b084d04b302c0012402c004b30802044900a80051011a012f026100ea02c5000602c501c902c300f602c50459084700cb01ce0428070c040c001708110844044902bf044907fa0000085903f50014012402230130),
  (7,46,0x88907f9026100000222089a004707f907f900000112086700660000012e04c7022100c90877000007f207e30890088300ab00470893087f06a2033000080006031a02f80842087d089907e1089307e000ab00000889087a02ec00000858080c0271026107ee0773000d000702c5012e088e04ca000a00e7019900e200a8004202c3000000e700000314000002c3003900a8000001ce00000226089802990221008207e307e307f902a00883083408670889089208970000),
  (8,64,0x346000008ef08e9034400000343000008ee08ed08ec08eb08ea08e900db08e808e708a708e508e408e30000033a089b08e208e108e008ca033508df08de08dd08dc08db08da08a108d808d708d608ca08d308d208d002f108cf08ce08cd08a7032108bc08cc08a708cb08ca00ee08c908c808c708c608af08c508c008c408a7031608c308c2000008c108c008bf08be08bd08a700e408bc08bb08a308b9000008b800000310000008b608b508b408a108b308b20305000008b108a100d8000008b0000008af000008ae000008ac08ab08aa08a108a808a708a5000008a4000000ce000008a3000002f8000008a208a100cb08a0089f089c089e089c089d0000),
  (8,64,0x9380937093609350934089d09330932093108a1039708c30930089c092f092e092d092c092b089d00fa092a02ef00000928089c092700000926092509240916092309220920091f091e091d091c090e0386091b091a08d40919091809170916013b0107012d037d09150914037c03750913090e037903780377031309120911091008d7090f090e012d08d5090d090c090b08d209090000090808be090708a3036c09060905000009040903090209010363036203610348090008f2035f0309035e02ff08ff08fe08fd08f208fc08fb08f908f808f708f608f508e9035108a908f40000034f034e08f308f20117034a00db031c08f108b508f008a103470341),
  (8,64,0x99b099a017709670999099809970964099509110994091d03fb09930992090c09910990098f098e03d103af03f003aa098b098a03e80986098508ad03e5035c09840983002803e2012403c5098209490981093a03de037e03610353098008f203be039c03dc031c097f097e097d097c097b097a012409790978092e0977093e0976089d097408ed097308f603d409720971089c03d10970096f096e096d096c096b090109650964008f09610960095f095e095d03be095c095b08c7095a09590958095709560955016209540953095209510950094e08c0094d08ce094a09490948093a03ad08df094608b209450944093f093e03a102fe093b093a003e0939),
  (8,64,0x9ee09a509ed09b809ec08a309eb09ea09e909e801cb09e709e609e509e409e309e2090109e009d809df09b109dd09dc09db0962014608d509da08bc09d909d809d709d609d509d409d308ca043409d209d108c709d009cf09ce09cd09cc09cb09c909c809c709b109c609c50336041509c4090101ac09c309c209c109c008db09bf08a109bd09bc09bb09b109b909b809b708a309b509b30945093c00fd09b409b30000041d041809b209b101a109b009af09ae09ad09ac09ab09320412000009aa08a1041009a909a8089c09a7000009a609a509a409a309a208a300fa09a1089f0000003200830177040609a0099f040503cb0404037d099e099d099c0969),
  (8,64,0xa330a320a310a1e044104230a2f0a2e005a0a2d0a2c0a2b0a2a0a290a280a1e0a270a260336039c09d309010484095c0a2509320a2409440a230a220a210a200a1f0a1e016b0a1d0a1c0a1b0a1a0a190a1800000a160a150a14093c0a1209e10a110a100a0f091601970a0e0a0d09da0a0c0a0b0a0a0a0901bb04700a080a07046c04020a060916046904680467037d0a050a040a030a020a010a0009ff09b10073014a045f045609fe098d01c8011f013d00fd09fc09be09fb0987014a09ba09be09b3045e045d09fa09f90127045a010c043b09f809c809f709b10455037e0454034809f608f2045204150451031c09f509f409f309f209f109f0012409ef),
  (8,64,0xa8808ad0a870a8604d30a850a84089b04d0034a0a830a82021c0a810a800a7b0a7f0a7e0a7d08e40a7c0a7b04c900000a7a08e403440a790a7808e40a77000009a60a150a7608ab00fa08e800b3008301e6014a02140a720a7109be04c404c30a700a6f000f04c0018404a70a6e0a3e0a6d0a2e04bd04bc045f03df0a06098d04a203cb04bb03c50a6c0a6b0a6a0a690a680a67018a0a660a650a220a640a320a630a1e0a610a600a5f098704ae0a5e0a5d0a1500b30a5c0a5b0a5a0a590a580a570a3b0a530a2e0a510a5004a20a4f0a4e0a4d0a4c0a4b0a4a0a490a480a470a450a440a4309620a4208ca0a3f0a3e0a3d0a2e00730a3a0a3909c50a38096c),
  (8,64,0xac80ac70ac60ac5050d05100ac40ab80ac30ac20ac1098d0ac00abf0abd09880abc0abb05060aba050405030ab90ab80a9a0ab70ab60a8204fe03480ab50ab409f50a600ab308fe01240ab209ee0a1503d103c704fb03c504fa0ab10ab00aaf0aae0aad0aac0a820028012404d803c50923090b0aa909010338032a03bd04ed0304031c04f00aa80aa70aa604eb03c5022e0aa50aa40aa30aa20aa10497037d0494031c03790aa00a9f0a9e0a9d0a9c0165037d016400fd031e031c016208d509cc090c0319031303b40323031700000a9a0a990a980a820a970a9603bd04db0a950a8204df0a940a930a920a910a790a9008e40a8e0a8d0a8c090108fc0a8a),
  (8,64,0xb0a0b09054c0b050b040a8f054905480b030b020af30b010b000ae4047803df0aff0ab80afe0afd0a6c0afc0afb098c018a0afa0a650ad50af709970af6098e020004060254014a025309670a480998049503c00af30af20af10ae403d00aef0aee0a960aed0aec098b0ae8052e03e20ae50ae4008f0ae30ae20ae10ae00adf0ade0add0adc0adb03cc039c0ada0a8203be0ad90ad80a7b0ad70ad60a230ad50ad40942016b09790a1c092e0032018a050d04bc0ad309230ad20a3b0520051f050d051e0360037e051d0ad10ad00aaa0acf0ace051804bc0acd0acc0517037e0acb0aca019504020192014a0380037e01770a0e0a010ac903fc0388037a0341),
  (8,64,0xb4c0b4b0b4a0b490b480ac5056d04a70b470a070083014604a1051a01770aab057b04a70b460b4505790406057803c504690b440b430aa30b420aca02000470049d043b0b410a000b400b3f0b3e0b2c0b3d0b3c057204f50b3b0ac501270b3a0b390b380b370aad0b360a820b350b340b330a070b320b310b2f0ae60b2e09010124090b056b045a0b2d0b2c01b00b2b0b2a0b290b280b270b260b250b240adb056204150b230a8204520b220b210a7b0b200a9c0b1f08e40b1e0b1d0b1c09bc0b1b09b1016b09ef0b1a09a5024c055d024c0214024c0b190af90b180af70b17055c0402055b0477055a0b160b150ac90b140b130b120b110b0f0b0e0b0d0ac5),
  (8,64,0x5af04a405ae03c50b910b900b8f0b82000f0b8c0b8b0b3c0b8a0b0e0b860b8505a904c00b830b8200b30b810b800b7f0b7e0b7d0b7c0b7b0b7a0b79044703cb0b780ac504a20b770b760adb0b750afd0b740b730b720a360b710a2e026f0a660b700a220b6e0b6d0b6c0a300b6b090100b6019705490599047804bc024c0b620b6a0a0d0b690b680b670a3b047405960b660b65059404bc0b640b63024c0591059004710b620b610b600a0704c4058c0b5f0b100b5d0a710b5c0b060b5b098d018a09230474058a0b5a0b590b400b580b570b2c058504560b560ab80b550b540b530b520b5109f9018a0b500b4f0b1d0b320b4e00b301970447053c01de0b4d),
  (8,64,0x5f105cd05f003aa0bd409880bd309870bd208f205e909860bd108ad05e604150bd00bcf0bce09e805e309700ba90bcd0bcc09e30bcb09010bc909250bc809e80bc609220bc40bc30bc209620bc108ca05d90bc00b9e08d40bbf09180bbe09e8008f0a3a0bbd0bbc0bbb09140bba0bb90bb80bb70bb60bb50bb408d7003e09b50bb30bb20bb00baf03970bae0bad00000bab09030baa09010ba9094705ca04150ba8090105c80ba70ba608b20ba508db0ba408a10ba30ba20ba109010b9f08fb092b08a10b9e08ad0b9d093c0b9c08a105bb08a90b9b00000b9a08a70b990901021c0b980b970932034409a90b960b87025805b405b304a70b950b9405b00406),
  (8,64,0xbf60a30028b09ba0c2509b309d90a0701b00c240c230c2204520c21062204ab040505fd0c200a580c1a0bdf0c190a1004050c180c170bde06150614061d0532061d0c130c120a8f061804bc0c11098d061603c506150c100c0f0c0e0c0d0a580c0c0a3b0c090b1700b60a410c080c070c06099f04050a4f0c050bbc0c040c030c0209690c010968008f0c000bff0bfe0bfc0bb50bf909900bf8098e0bf709470bf6096c0bf4098a0baa093a0bf3098e008f0bf20bf10bf00bef0a260bee09320bea0be90be80a100be7091605e30be60be50bc70be40a0b05fc05fb0be1091605d605d40be009e30bdc0bdb03be0bda0bd90bb205f303f205f204560bd7098d),
  (8,64,0xc700b8705a90c6f0c3d0c6e0c650c6d0c6c0a550c060c6b0c690c680c670a520c6609e80c630c620c610b870c600a3c0c5f0a580c5e0c5d0c450a2e02110a720c5c09be0c5b0b8700b30c5a0c590c580c570c560c3b0a3b0c550a2605a904780c520be305a904ab04a205fd0c510c48064005640c4d0c4c0c4b0c4a00920a5c0c300a3a0c490c480c470a3b0c460c410c450a070c4409dd0c430a52009409fc0c2609b50c420c410c400c3f0c3e0a070c3d0c3c0c3b09e80c3a0bbc0c390c380c3709d80c360c350c330c320c310a070c300a3c05e405640c2f0a3b028709ca0c2e09c50c2d09e30c2c09010c2b0c2a0c290a070c280b4e0c2709b10c2609be),
  (8,64,0x33018a0662053c0ca409230bf80a3b05e305df05cc051a05c903c505cc0ca30ca20ace066f053c00b60ca10ca00c9f0c9e0acc0c9d0ac504050b770c9c0c9b008f05fd008f09fc0c360bde0c9a09220c980ac70c970ac50c960af005cc04f50c950ac506670c940c930a960c920aad0c910a820c8f0c8e0c8d0a3b0c8b0abf0be50a8f0c8a0ae6065e0aba0c890aa6065c05e70c880ac502950c870c860adb0c850ab70659041505e60b220b1e0b6d0c840ba2016b0ab20b1a0a150c8308fb063904c50c520a750658053c0c7e0c7d0c7c0a7306530c7b0c7a0b6d00010c650c4d0a5c0c630c790c780c770c760b8700b90b5d0c7509fc0c740c730c720c71),
  (8,64,0x689056406400ce70ce60ce50ce40c2a0ce30a07026f0b500ce20b1d0ce10b4e065504c506220c790cdf0cb30cde0c730cca0cdc0cdb0b8d06800cd90cd80c90062204780cd50b100cd40cd30cce0af70ccd0c1500b604ab0258021400b60c0b0c060c1c0ccc0b170cca0b130cc90b110cc80af00cc70b0e0cc50b09062206190cc40b1100b60cc30cc20cc10cc00b010cbf0b7904ab03cb0cbe0ac50cbd0adb0b740cbc0cbb0cba026f0afa0b700ad50cb9098a061503f30552059905f204bc05520cb80cb70ca50cb60b68055b04bc0cb40b630552058c0cb10b100cae0b070cad0b06060a0b05067304560613053c05520caa0c960ca90ca80b490ca70ac5),
  (8,64,0xd2a08a70d280d270d260d190d250d2403cc04150d230d19035f0d220d2102ff0d200d1f0d1e00000d1c0d1b0d1a0d190d170d160d1500000d1302ff0d120d110d100000035102fa030200000d0f00000d0d0d0c0d0b0b8d063906410d070b10000100b60604064f00010b930c4d0ca10cfa0d020d010b8d061505b70c760c5300b900830552055700330ca6063905b70c720d000cff0b650695053c05a90cfe0cfd0c9f00b606450cfc0c4f0cfa0cf90cf80b650c4d0b8e05e506920cf70b8d01960acd0cf60b3c0cf50b490cf40ac50cca0cf20cf10c530cf00cef0c750a710cee0b840ced0a3b015d0923063906420cec0b6502750ceb0cea0ce90ce80b58),
  (8,64,0xd830d8201bb0d810d800d7f0d7d09dc0d7c0d320d7b0d7a04670d790d780d770d760d750d740d730083014a0083011f0d660d6d06c805cd0d720d710d700d6f0d6e0d6d0d6c0d6b0d6a0d190d680d670d660d650d640d6303e80d620d6102ff0d600d5f023d011f09f50d5e024305e7017e00fd023c00d80d5d0d5b09f509be09f30d5c08ee0d5b0d5a09b30d5908eb0d5808a30d570d560d550d4a06c00d540d530d520d510d500d4f0d190d4d0d4c0d4b0d4a0d470d460d440d430d420d410d400d3f06b10d3e0d3d02f10d3c0d3b02aa0d3a0d390a4d0d380d370d3609d404340d3509c00d3409d00a440d330d3201be0d310d300d2f0d2d0d2c04310d2b),
  (8,64,0xde90de80de70d9c014a0de60d6700ce024c05b10de50c15055a04060cfb0a560de40de30de20de101de0de00ddf0dde0ddc09e10ddb0d8406ef0dda0dd90dd80dd70dd606e905320dd20dd10dd00da406e90dcd0dcc0d1d0dcb0dca0a6c0dc9018a053c0259014a0dc80d5e0a6c0a370dc70dc6097f0dc50dc409be0dc30d5c0dc20dc10dc00d730dba0db90db60db50db40a4d0a4c0db30db20db102020db00daf0dae0dac0dab0da90da40da70d240da10da00d9f0d9e0d9b0d9a0d990d980d970d960d940d930d920d4c0d910d9006cf0d8f0d8e0d480d8d0d8c0d8b0d8a01de01cb0d890d88025a01460d870d82046906cd09e40d860a0509e10d850d84),
  (8,64,0xe350a2e0e340a710e330e0b0e1a0e320e310e250e2f0e2e0e2c0e2b0e2a0e290e270e220e240df60e1f0e1e0e1d0e1c0c650e190c720d9a0d940d9802750e180e170e000e160e15027501970e140d8a063906fb06ef04060c510e1300b3021400b301d70d920dd5027501d70e040e120e110dce0e110d6f02140dec0dce0d6701de01d70e100e0f01de06420e0e0c3201e0014a0272011f0e0d0d5e0b550a710e0c0e0b0c720e0a0e090e0802750e070e060e050e040e030e020d730e010db702090d490e000dff0dfe0dfd04690dfc0dfa0df90df80ded0df70df6044705640df50d7301c80df40df30df20d510d710df10d190df00def0dee0ded0deb0dea),
  (8,64,0xd700e75054c0e740e730e72024c01d70e710e700ac80cac029d011f0e6f0e6e018a0cab0b4f0b6d0ac00bd50622053d04ab053c04740e6d0e6c0e6b0e6a0e690e680e50000f01840720053c0d970e650e640d730572071e071f0e630e620e6102750e600e5f0e5e0e5d0e5c04690e5b0e5a0aa30b420e5901c1013d02020d810b410ac90e580d7f057806b30e560e550e540e500e530e5204a104f50e510e5006690e4f0e4e0e4d0e4c0e4b0e4a0e490e470e460e450d730d6c0e430e410d1d0e400e3f05060e3e0e3d0e3c02580e3a0e3a0dce0e390e380de40b8901de05b70e370b87027502140e140e0f0cfb0b890cfb0e36024c0c800af70b730b860c5d),
  (8,64,0x10de40e1a0eba0eb50eb90eb80e7d04c4072c01de0e67063905b106390eb70eb60e5e069506df0eb50eb40eb30eb20c720eb104c406920eb00e7d01de0eaf0eae0ead0e6a0e790eac0e500b140eab0eaa0ea90ea70ea60ea50ded0ea40e8d0ea30d73018a0ea20e800ea10e9f0e7d0e800e9e06860e9d0e9c0e480e9b0e9a0cfb0e990e980e70024c0cd00af70cbc0b0a0c140e960e950e930e520dd20e8f000101de003202140de40d970e8c0e2504740e8b0e8a0e660e890e880de40e870e860b8d0b640e85024c019701de01e601de0e840b620e830e820e8101e0013d0e800e7f0e7e0e7d003202430e7c0e7b0e7a0e790b930e760d700dd50e780e77),
  (8,64,0xeed0d240eec0d710eeb0d190eea0ee90ee80d730ee60d6b0ee50d190ee40d1d0ee30d9c0ee20d1905e90d620ee102ff0ee00d5f0edf00000ede0a3b02950edd0edc0a260edb090305e60c210d0d0eda0e1a0eb10e800ed80ed70e220d0d0ed50e1a0ed40d0d0ed30ed20b8d0ed10b790e3b0ed00ecf0ece0ecd0b8702580c800ccc0b730ecc0c5d0eca0ec90ec80ec70ec60a3b00b602140e3b0e170eb50ec50ec40e250d0d0ec302580197027501e606390ec20ec10e830ec00ebf0001024c0c720ea00eb50ebe0c650e3a0e110dd5024c0ea80de40ebd0eb50d080ebc0e700cfb0cf30cfb0a740b550e0f024c0d040ad30ce50ebb0d030001025805a9064f),
  (8,64,0xb30f2f0f2e0dde0f2b0dd60f2a0da80f280dd10ef10da40f270c150f260f250f240c560f230a260f200d940f1f0d9806040f050f1e0f070f1d0e1500b600830f1a0d8a05a904470a1209dd04a20ef500b9021400b901d70f140dd505b607480f160e120f140dce0f140d6f0f130d6d061d0dcd0f120d1d0f110dca075105640f100f0f0f0e0e0806040f0d0ef00f0c0f0b0e030f0a0d730c4d0d9a0f080e080f060d960f040f030f020db70f010d4a074d0f000ee40eff0efe0d8c0efd0c4a00b309eb0efc0c6e0efb0d880efa0a3b0ef90c3c04a20ef80c390c680ef70d84005a0ef604840ef40ef20d750ef10d730ef00da8061305640eef0d7305f10eee),
  (8,64,0xf650e2202510e3a0f640dce0d0d0ed00e1a0f630d0d0f620f570c770f610c560e1a0f1c000105a90d0d0f600f5f0c77063906790c630f5d00010c720c4d0f5c0f550f5b0f5a0e250c630e3000920d920f140d680f590f580f570c4a05a90f560f550f540f530ea90c4d0e26060406790f520e2501740dfb0f510df60f0b0e120f500d730f100f4f0f4e0ea90f4d0f4c0f4b0ded0f4a0e1b02110dec0f490d670c420c5302750f480f470f460f450c3206400f440f420c770c650a120e1a0f1905a90f2d05b6068205b60f3d0f3c0e480f3b0e380e340e0f0653053c0f100f3a0f390e250f370f360c650f350f340c150f330c6e0c650f320e1a0de30f310f30),
  (8,64,0x10b910f100f890cfa0eb90f880e7d0615064f0f860d970f2b0e2505e5072c05e50f850f840e880655064f0c650cfe0e1a0e870f830b8d05af053c05a90f820f810c9f00b30f180cfc0cb30f800e810f7f0e7f0f7e0e7d0f100e94055206920f7d0e7d06800f7c0f7b0e520f7a0e790f790e500cca0f780f770e250f750e770f1e0e480f740e8d060a0e740f730e72065507520f720b8d02580f710f700b790f6f0cac075b056407510ce70ce60ec90f6e0f6d026f0cab0ce20b6d0f6c0bd50e1a0cf30639064f0e3b0cf30e3b0a7406550f420f6b0ec90f550ec40f200e110f550e310f590c6f0f6a0c6a0d0d0f690f680c4a0f550ed90f370e260f670f66),
  (8,64,0xfb009e80fa909220faf08d90fae09620fad08ca0771091b0fac08d40fa409180fab09e802d009e70faa0a4d0fa909140fa809010fa709d40fa608ca076a09d20fa508c70fa408db0fa308a10fa20a440fa108d70fa008ca02c908d50f9f090c0f9e08d20f9d08a10f9c08c00f9b08ce076309060f9a00000a7708a70f990947035f0ba70f980ba20f670e9f00010e800f670f3d0f7f0e8c0e3b0ebd0f670ea10f670e940f7f0e9e0ecf0cdd0e3b0f970f960b110ecf0ed30f950b8d0f940b790e3b0f430ecf0f9302580cd00ccc0cbc0f920c140f100f870cfa0ec50f910b8d0f200ea00f7f0ebe0f200e3a0f8e0e7606800e9d0f8d0e9a025801d700010622),
  (8,64,0x3b0031c016403c5052303a8016b03a800fa031c03a502fd030a00000fdd0bed0fdc0be30fd40bec0fda0fd90fd80a100fb70916079e0ad10fd70fd60fb40a0b0fd50be30244013b022c079b0fd40be20fd30a3b079a07960fd20916071c079804ea07940fd10fd00fcf09250fce0916022c0aab0fcd0fcc0fcb09220fca09010fc80fc70fc6091d0fa6090e078e0fc50fc40fc30fc20bd8050b078a04780456066904df078907850ac30bd60fc10fc00fbf0fbe0fbd098d02430369012403660380078204f504db0366030a09f50fbc01240abf09ee0fbb08f30fba04ed0aa608f0089c0fb90fb80fb709e8077f0fb60fb5096e0fb409e30fb309010fb10925),
  (8,64,0x5a1053c067104a1071c079b024407af02440214079c04bc024401770242014a052503c50ff20fd00ff10a10071c0ff00fef0fcc054906190557053c054903d0054c0789054f053e0fed0fec003203f8018a03f503f803e203f503c5051807ab04a103bd03f50366019207ab054003ee018a03ed03ed03a80366031c0fbd0fbc051a0ace09020fbb07aa0c100feb0fea0fe90a580fe80a3b029c014a077f0fe60fe50aaa00b4008302d0040600bb006307a603c507a50a4f0fe40a4d0fe3096c02d704060296014a076e03c502d0014602c9037d022400fd04ca031c0fe20a440fc60962076a09930fe1090c053603c50fdf0947067a03a8008f03e2016b03c5),
  (8,64,0x101a0ac905ad04a706fc049004a5043b00b304c0027a04a70493043b025404a7059e0490026f0490016b043b048f0422043f040c1019101810170be310160c7310150c5401e207bc10140c53058907af10130be3058907c8071b079b1012101110100a09100f100e100d0a0705a90641100c0a75100b0a730a0a0c4e01de06930184058d07c307ab057f04f5071e03660b55100a018a0cef0b4f100910080c4a10070c4810060a3b10050c4110040a070fd80a5210030c411002100110000a070fff0dfd0ffe09e807b80ffd0ffc0a4d0ffb09e30ffa09010ff90ff80ff709d80ff60a000ff509b109e90a3b0ff40c2a096d0a300001003202440700002c0083),
  (8,64,0xfe80ac5002c018a07d5053c0fd40923102c0a3b078003c70555051a04e003c510300ace07d2053c0215102f102e0e5e102d0acc102c0ac507cd0406079903c507cc0b440fe40aa30fb40aca0fb30a8202d00a0e0ff60ac9076c037d078f03c0076b031c102b0af0102a0ac506690c9410290c8e10280a3b10270a8f0f590c790001054901de075904c404c0059504a70474059904c404a1072c03f5024c07c206860657024c05ab018a058d05ab0490058d043b1024102305570b680ad2102210210c7910200c7707d004a7027305b407cf04a7058b0c6f101e0e2e101d0a58021505b407ce04a702d0047007be043b101b0e2b0ff10a520fd209e807cc0b16),
  (8,64,0x104a0b610eb50cf910490b8d0b140cf210480c530ebb0cef10470b8410460a3b00010686066c04c5066c07af068504c507ae04bc066c1045104410390686054f06860cd90cd91042024c059906860684024c054f0244018a07d7053c10411031021505b1021502140215019707ae04a4054903f80735053c05490caa103f0af0054f03ed00b60619026f053c0254053c067b053e026f053e067104c510120ad3103d0c770671052106710599050f04bc066c103c103b103a10320b6802440b62100f103907ae04770799037e0b140cb010380a7510370caf10360fee0b55102310350bd6018a0caf0b4f102207aa053d050f053c066c10340feb103310320b49),
  (8,64,0x106b0a0b106a090110690c4a00b40a5c10680c6e102d0be210670c3c10660bbc0fb10c681065092500bb09fc10640bde10630bb507dc0bda10620bb210600bd80c0f0fe005f1105f0bf90f6d0bf40bd500010655068505b7068505b10685064f07ae053c0685105d105c0e830b910cdc068605ab05b504a7027505b7105a0cd3025805b70655065602580656026f04a707aa04c51059105810570c77066c05961012105610550c530b14102510540a750cfb10530e800d0510520c4e024c10510ad31050058b064f10150d0210200b8d07aa05b7104f0c5306710557068c05b7104e104d104c0b65068c05b107c9053c068c104b101e0e5e10070b6310060ac5),
  (8,64,0x10970c77109610420686059910950a75054904a1055703f500010f6a107a0c10107a0c7910940c770255021407e9053c0678109310920ca507aa0c6f10910c6e00b404ab00bb05fd10900c6807a50c18108f0bde061506190681053c108e0fe00756053e060803c5108d108c107a101810780be305390cb8108b108a10760c730671050d10870be3055505d510160c480fdc092405551084108310820552054e0615064110800a7506800669060a0789107f0c48107d0fee107c0a73107b0fec069204f5107a107910780c4a06780c1010770c0e10760c4810750a3b10740bed10730c4a10720bec10710a3b106f0bca106e0a52106d09e807e10be6106c0bc7),
  (8,64,0x53905570668053c10b60b6810a00cfe10b50cb510b40b8d07aa04ab07aa0cfe10910c9f10160b6300b40b5d109d0cb3102d0bec07a505fd0f7f0cb20cc90b8d0f10104010b30b8d068010b20cca10b010af0c770cc50caf0cb70c9010a90f42067d05b710ad0f4210210c6f00b4064510190c6a109a101f10870c4a07aa0c7910ac0cb3064805b705b60656064e04a710ab10aa10a910a810a70c77107a10a410a60c53107a101f10a510a410a310a2104c0c5310210f5810130c4a10a10c6e10a0109f109e0c41109d0c4f0f550f5e0c610c530c4b0c770f10109c0c5e0d030c0d0ec710190c79109b1085109a101806711099109810860680054c0f100c79),
  (8,64,0x10ca0dab07b60d7910c90d7710c80d7510c70da804ab056406c80eee10c60ee910c50d6b10a90f9110ad10c110a50d0e068c064f10210cfe10a50d0c10a00d0a0f550d0e0c630f910f1010c10f7f10510cca105b10c40c770d0d0d0e00010ecf0e1a10c30d0d0d08063910c20e3b10c10ecf109c10c00c5302580d0410bf0ce510be0d03109b1099109a0f420f7f0cd90f7f10580e8010bd0ecf0c7f06861058105810bb067d064f107a109305b6064f0f6710400680054f06220cfe0258064f06550683025806830761053e067804c5108d0cb810b910580cca10430cca102500010b14107a10ba10b90d0210940b8d0678064f10b80ad310b70c7706780614),
  (8,64,0x10f50da800010e1a0fdd0f2210ec0f2110f30e250fdd10f210f10d9805890e8b10f010ef10db0e1510120f1c10ec0f1b10ee0d8a058906f510070e13101210ed10ec0f1910eb0d8a01e210ea10e90e810fd110e710e60d8410e50d82071b10e40ffb0dd80e800f1700b601d70686066910e30e120b930dcf0e780f150d7010e210e110e0024c0513019201240b550b4f09f509ee101910df10de0e08068c10dd10dc0dc110db0e0310da0d7310a30d9a10d80e0810d70d9610d60d7310d50d4e10d40db710d30d4a07ed0d8f10d20d4810d10d8c10d00d19027310cf102e0e2e10ce0d8810cd0dfd07b80dfc0ffb0d860ff90e2b10cc0d8402e00d8110cb0d7f),
  (8,64,0x110a0e480d0d0ec40ecf0ec4047405b704740557024c075906860656075904a710a50ec410a51109109a110810a50f69068c0ec210a00f2210a50e31104e0f1c000104740589070010a50f600c720e3a0d0d11060c650dcf0de40cf30eb50f5e11050c5301de018a047406920cfb0ad310210f5d10a50f5b11040e2510210e3010a51103068c11020d0d0f5411010ea905a906790e090e250f6a0f4f11000f4c10ff0e1b066c064f066c07000001027501e201e6104e0f19058910fe10070ebf0686064f0686054c068606830e9d10fd024c0557024c018a109a10fc10fb0e25068c10fa10f90e6610f80e2e027301e6027302090265013d10f70e2907b80dda),
  (8,64,0xecf0f420ecf0ecb111a0c77109a0ec41059104510a50f5f00010e3b0cfb11190e800d0411190c5310a50e9f00010d0d10a5110e10a50ec3068c063f0d0d11180f590e9f0f6a11170e80111611150ea90b140ed611140e250e800e9d0e800e8c0ecf0e9410590ec400b402141059111310150ec51012104510ec0f900256014a00010cfb0b930e3a0e800f8f0b930ea8024c10bc0ad310bb10370f8a00010eb5109a111210150eb910fb0e7d07aa064f10ec0d9711100e250694072c110f0e8810b5110e104e0e87068c0eb710f80e5e10070e8502730e84104a0e8310ce0e8107c906df110d0e7d0f6a0e9405490692110c0e7d06860f7c0b140f78110b0e25),
  (8,64,0x63911300f7f0e9d0f670ec40686055710ad0ec4107a0f8710190c6f000100b3058b0f2d0f6710f605b606830ecf0f62112f0c5610740f22108d112e10a90e3110b50f1c000104c40fdd09260694112d0f6711060f8e0ea80f200dcf112b10fd06860692112a0c4800010f59107a0f3a10a90f5b11290e25107a0f5d11280f2111270e25107a0f0910ab0e3011260e0806910f0511250f0711240e1511230d73109a10aa10a00c6f104e0f1b10b40c7710190f58058b0f5610a00c6a009f0f1807dd0ef50f670f170f1010f60615067911220e2505b611210f1011200f280f15111e0c770258111d111c0c56111b0bd807510f440d0d0e9f0d0d0f91065505b7),
  (8,64,0x115a095d115911581157095711561155012d0954115409521153095003ad0333035d0038001202fe115209350397000011511150114f114e00db092a003e114b114a11491148114700e8031300e500ce02f6000000e40000114308d71142090e11400000113f08be113508a30238003800e20313113e08af036e000003160000113d0000113c08be00e208bc113b08a3113a0000003800ce113908eb08bc000000cb000000c80000113702f100380000113608be08b908a7113500001134000010a50f4205b605b70d0d0f4210a90ec410a510aa0f5511170c630ec40f5511060f1011170f6711330f650ea90f1011070d0d10c10e1a11320d0d0f5e11310c53),
  (8,64,0x1151117f01240a1d09780a1b117e0a19117b117a095a11791178117709530312005108c90489040a11730a1e003b11721171040c092f0a1b1170116f116e000000fa040709fa0a0200e7042f0801037509f6090e04340378043103130912116d116c0d7a090d09cb005100fd03870348116b08f201ac00d800f000ce000607ff116a09f000ca041800c6040c116909ac00ea034107fe0000116808e90410000002fb000008ee116700db09a109c6116609c408ca01b808c911650000116409cd00f608bc09b209cd11621161116008c009aa08a707fb08c308c1115f115e09c103220000115d08a1019d0000115c0000115b09a3113b000008b9089c00280063),
  (8,64,0x2fb08e411a9000011a711a611a10adf11a50add0997115311a102f80334119411a000000977119d119c0add003e02fe119b119a035a037e0363038a05080507035203410b3a0aa100ec0375013000fd034c0341036d00ce0508080a11990ab408ff11981139000011960ab4118e0a7e119508e404f81194119302f1001200db02f7031c090b113b030702f1031504d102f1000004ee000000ee119111900a9e0f9e0a77118f000003110000118e0a79118d0a9203150000118c08e4118b0000118a118908e7089b118808e400cb0a79118708e4118608e4007300630806044e11850a670008042311840a2911830a1e038703530484039c097f118211811180),
  (8,64,0x11d70baf11d60000113d0baf114808b511d508b205bd0000027e000011d40000114808ab11d308a11147000011d011cf000811ce11cd0aec0a6411cb11ca0b7b005a11c911c811c7048911c604280a1b04840ad911c50ad604730471046a037e019504650464044f038f051011c40ab811c311c211b90b2711c10b2511c00ab400730146033603c501b911bf11be11bd0421043b006300f6012d1192043d043b11bc11bb0438037d0435031c04340aa011ba0a9e0165042f042e040c11b911b811b70b38031a04db11b60a8200ca11b511b411b311b20a7911b111b009ed11af00db113b041b0b2501a111ae11ad11ac11ab0a7711aa0a7b041108e404100a79),
  (8,64,0x48405d40c3012040c2f09e800770a3a11fc08c9120309d812021140005e09b511f408bc120112000c3a0bb911600bb70bb611ff0bb311fe11fd09c8117309b111fc09c505da041511fb090100df09c311fa09c111f908db11f808a111f709bc11f609b111f509b8116e08a311f409b3027d09b411f3000005e303af0bc6096411f011ef11ee11ed003e11ec11eb114c0ba309490b9d09440b9f093e11e911e811e7091d11e6090e05f805f705d202f111e4000005ed036205ec034805c8030905c602ff11e308f811e208f611e108e911e011df05d908df11d508dd11de08d711dd08ca11dc08d211da02f111d908ce11d808a7003408bc003e08c911390bb7),
  (8,64,0x12261217062904a700940063001b121a122b122a12290c9b008f063312280b3f12270b2c12260b3c081a04f512250ac500e10b3a12240b3812230aad12220a8212210b3412200b31011e090b0ca40997121f0af20c970ae4121e0aec0c8b0ae805f306030676051e05eb037e06760510121d0ab8121c0abb05cc0aef1211121b001b012405c203c51219090b05cb05db065f04ed05bc031c065f1218008f121712160c9b12151214003e05d412130a9912120a8212110a96065f04db12100a8206650a94120f0a92120e08e4120d0a8d120c0a8a11eb0a86065d0a85120b120a0c0412090bff120812070a3e0c310a2e1206096c0c280a320c270a1e082c05fb),
  (8,64,0x12690da012680d9e097f0a341181126712611260125f125e01be01b6125d125c125802fd1257000012560d4c12550d900e650d46125312521251123d12500d6301b901b8124f0d37013800f6043406ac091209dc124e0d3200e70d31124d0d2f124b0000124a123512490d27006300fd006300d80d6e0d6512480d6312470d1612460000124400ce0d6400ce011900d8011300ce0111000008ee09b31243000012421241083a0839124002f1123f1230123e123d123c0d3f123a12391238123701b600001236000002e8115e09ad09a707fb08b911361235019800001233000012311230122f02ff122e122d09a20000122c00000092008305e4053c00040b8c),
  (8,64,0x12aa12a9072212a812a712a612a512a40008010c0e6512a2031a04d5033712a112a0129002aa129f129e129d0434129c0b20129b00f300f0043506a91299129812970e4912960e4d12950e4904df00cb129402ff04db0000032c00001293129212471290128e128d04d3000004d10000128c0dc9128a0e1c128612851284128301e101460e0d0d820073011f12510d6d01d5011f12820d5e013700fd01d000d812810d5b0df712800df50d4a01cb127f127e127d01c9123b0dff0000127c127b127a0de812790df212780d1901ac1277127600ce123f0d1f1275127412730de8127212711270000000fd00ce099e117d126f0db1126e126d01bb0db0126c0dae),
  (8,64,0x12f012ef074d12ee12e012ed12ec0d5012eb0d4c12ea0d4a12e80d4612e705db12e60d4112e50d3f0852083912d902f112e40d3b005a09c6048412e3003b12e212e10d2712e00d2405c80d2212df02ff12de0d1f12dd0d1b12dc0d1912db0d1612da000012d902ff12d80d1112d7000005bb02fa02f2000012d512d412d112d0000f024312cf0e7b12ce0e7012cd0e6e01de12cc12cb12ca01bb12a312c912c812c712c612c50ead12c40e50012712c312c212c112a50e4b12c00e4912bf12be12bd12bc012412bb12ba0e9512b812b712b512b4126912b10028014a12b00e5c019501460140013d013700f012af0e500028011712ae12ad0d6e12ac12ab0e6e),
  (8,64,0x33024313170e7b13160e7505e51315130c131413130e690004018413120e65081a071e081a131113100e6100b30b3d04a2130f130e0e55130d0e50130c0e52130b0e5006670e4f130a0e4d06650e4b13090e4913080e4613070e4313060e3f065e0e3e065d0e3c0f530e220f4d0e1e0f4b0e1c0c4d13050f520e0800920df713011304007712e912f2124413030df913020ded13010df613000d7302870df412ff0df212ec0d7112fe0d1912fd0def12fc0ded12fb0dea12fa0de8028b0de612f900ce0f060db9005a12f50ee60da00ee50d9e0f1f125312f40d4c12f30d900083006304a203c109dd11400094014a0094011f12f20d670f130d6512f10d63),
  (8,64,0x1240359035902fd0780097000ba003807dc095c132c094402ca037d021e00fd0766031c02c900f600cb00ce033b000000e5031c039502fd00fa02fd132b0925132a0916132813270fae091d0fad090e08650aa813261134022c0238022907940fcb091407920790078e086404e7031013250fc7132408d70fa0090e0229119213190fc311b508d2131b00000f9b08be0862132207880786078502f613211320131f00000117030d00db030a034c033b08ee0fba00db0a8a08ea08e404d1089b131e08e1077108df131d08dd131c08d7131b08ca131a02f1131a08ce003908bc02c908c9131908c70f9e08af131808c0076308c308ea00000f7e0e950f750e8f),
  (8,64,0x460040c02e0047007bb043b07dd0a4f133c096c02d7047007b2043b02c9042f07b0040c005a042301ad043b0428040c0164043b04810422016b042200fa040c04200407133b0a09026c07c5133a0a07087307960ffe0916071b0798084a07940fd1133913380a020fcd1337133609b101270574010c0460086d0782057004db04d5030a09f5133501240b3109ee1334133309e8133209d8133109d8133009d611ab09b1132f09d4132e08ca07b609d2132d08c710c908db11a908a10fa209cf0f9f09cb118708a3002c002800230063055503bd01390796013f014a0795037e022c012d021800fd03d00334002803e103e102fe03bd03150130078203da035b),
  (8,64,0x134308a100bb0a3a13420bbc13410bb913400bb7131c0bb500ba09b5133f0bb20f9c0baf00390bae04c4056e05ab04b3024407c707c604710571053c133e0b4907c004a707bd04a710020b4510000b2c07ba040607b903c507b80b440ffc0aa30ffb0aca0ffa0a820242012403f803e103ed0359055504bc04e2079f0555051e04e0037e078f0388076b0341079e0ab10fb50aaf10300aad00230124077703c50fcb090b0775032a052404ed0772031c133d0aa602d00aa50faa0aa30fa90aa10fa80a82076a0aa00fa50a9e0fa40a9c0fa308e40762031307640323000f056e04bf0423046e043b057203bd019207c104b904b7018a04b30124046004b30422),
  (8,64,0x7e105df07e8051a07e203c5135f0ace00b40ca110680c9f07a50b7710660c9b07db05d410ab0c7907ea04a7009f064500bb0633060404c0064b04a7064a0490063a043b135e0c4a135d0c48135c0a3b135b0c41135a0a0713590c3f10a10c3c132f0bbc0fb10c3810640c35055203d013580a580250014a07e403c500ba05d4060903e2060603a805ce031c13571356106e0a10106d091607e80ca3135513540555035a066d02f3132a114205241352135111d60676078a066704df07e7078513500fc0134f0fbe134e0bcf07e10970134d0bcd106b09e3134c0925134b09e8134a09221349090113480bc313470962134608ca00660bc0134508d413440918),
  (8,64,0x137b0d4c137a0d9008860e631379137801e201b910e90d880139012d071b06ad13770d8413760d82026c137513740d7f1325132713720d3213710d7a084a13700d6e136f136e02f6013000db08ee089f136d0d5607ed0d54136c0d5210d10d50136b0d4c136a0d4a13690d4613680d1913670d4313660d4107720d3f02dd0d3e136502f113640d3b02e00d3a10cb0d3707b60d3510c90d3413630d3201ce0d3111ab0d2f13620d2c11a908a70691064f13610d0210a70b8d067805b710a30d00058b04ab058b0cfe10a10c9f0239018a055203f8067e03ed0539050b05390599066804bc05390caa10770ca910b60b4910750ac5002b018a07e5053c13600923),
  (8,64,0x9f007313970d9913960d98087c0f851395139406940572132b1143076d1392131610e2139110e0107a0f0f06910f0d13900f0c11240e03138f0d9a138e0e08138d0d96138c0d73138b0f03138a0db713890d4a08790f0013880eff13870d8c13860d19009f09eb07dd0ef800490ef607650ef411040e7d002c0214002c0177006d014a0271013d023b00fd05890e6d10dc0e6b110f0e6910da0e50000e018413800e65076d071e13850e6102730e6010ce0e5c07b80e5b0ffb0e5907b906b301de021401e2017713840d8a0140012413830e0813820d7301e201bb021b013d0267013d02e001c9026400f013810d9a137d0d9813800d96137f0d73137d137c),
  (8,64,0x113d13aa11600baf0817000013a908a1114809a305d9033311dc095011eb08dd1148093513a608be081c0000003400ce0034000008050000117e0000041b0a1b003b040a00d0040c012f044f0453034100ec037007f6080a13a20ab4139f0a77005100f60322031c000611940409040c041b040c019813a007fb031304110000139f0000003511b3139d1150115300000340034111b50a77139a08e400510038000600381399117f0006040a1151117400db04070198031200e80312116a0d7a116808a307fb0000003500ce113508e900cc0000115e0000115d08a7003500000012003811eb114700c900ce00e20000113d08be10ab0f5d13980e25019401e6),
  (8,64,0x13c4125c13c100cc13c0123d12a2123913bf00cc00060035116909a700eb0000113d123513be1230124800ce13bd00cc13bc00000077006305da03c5000311ce003a11910628043b005e00380011113913bb13ba13b91214003e063113b811b8003a0b38081804db13b70a8200cf11b3121c11b013b411af00c9113b1219115313b602f812120add120c119d05ed081e0011050705ea03410011080a13b50ab4065f119413b302f1001100db0393031c13b4113b05be02f1003e11911194121402f608e413b30a9213b208e411eb118913b113b011ee063111eb000013af0a2913ae094411f50a19088b05f707fb02f111fc13ac11fb08ca003a08c913ab09cd),
  (8,64,0x13f3122d13f113f013ed13ec0008011713eb12ad13ea0e6e13e912a901b913e813e713e600e713d113e513e413e313e2005112c103220e4900ca00cb0425000013e113e013df13de00db000013dd12b413db13da13d8031c035902ef001200fd13d6129d00ec00f6012f00f000ea00cc13d50e49001200cb13d400ce1248000013d312a907f3000013d202f102f40000000600c612a2000002f802ef02e8003511ab11a9030d0000030702ff13d002ef11850dc513cf128313cd040701bc00f612810d7a005100d813bf0d63000600d8116a0d5b00ea00ce127913cc12780d3f01b8003513cb000013ca123013c913c8115900f613c7125e13c613c500e701b6),
  (8,64,0x11b508af0340000008620000003902f100390000130d12b4130712b1001b0117140912ad140812ac081a07f3140405db083512a40003010c140712a2081804d50818000003921290005a11b7048414060832129814050e4914040e4d14030e49066500cb1402129208301290065d000013020e1c12fb128512fa12831301140113000d4a00771279003a1400003a003513ff127b13fe0de8003a0df213fd0d1900df127700cf00ce08240d1f13fc127413fb0de813fa1271027d00ce12e81260003b003512db02fd13f7123d00340d630063003804840324005e00fd005e00d812f100ce0824123013f6123d13f50d3f13f4123908171237003b115e13f31230),
  (8,64,0x132d0a9e10c90a9c11a908e4021800db03e102f8066d037e080700e20524050707720341076400ce08651194131d02f1133d0a79001300db0340031c11b5113b02c9119113190a9e0f9d08e407630000000808110805040a0457040c031a03150130086b0130044d0124044900db03100449040701ce042f0765095c1410094402ca042f00e5040c040b0407140f0a02139f09b107670790132e090e084a08641325140e1319140d00c6031008ee140c00db11af140b08ca132d08c000230012001300380524031500130790011400fd07660341022900e203340000001202f800c9033b00db02ef00bf08df003908c3132508d7131b090e131a08be02290000),
  (8,64,0x106a0a8200190124087a03c51421090b07e005db0877031c00bb121713420c9b07dc0ad913401214076202f114200a580880043b0049063300ba063108290423062e043b062704220626040c141f09e8141e09e3141d0901141c09d8141b09b1141a1200132f0bb9132d0bb7131c11ff133f11fe05cc03341419096c024e00fd080c031c05c302fe05c002fd1417113d1347091d1346090e14121134066d0340087e0786087d02f61415132014140000141311df006608df141208dd134408db00ba08c911940bb713180baf04bf081104b30449013908710870044f077303c514110aad0869043b0868043b133011bb11ab0b250765037d0867031c07b60aa0),
  (8,64,0x136c12a6138512a410d00e490007010c142d12a2076704d504c7129002e0129f10cb129d07b6129c10c9129b086706a90140014a0007012d14300d82012f00db142f0d4a13640d19011a013d026c00e7012e00f001ce01b6142e0d4c00130d90142d0d46142c0d190013142a1429123d00390d6314280000026c000613740d37001300e2084a02f8141a0d32139f0d2f1410123500c900000775124102dd0839142502f1136412301424123d03400d3f1423123901ce115e11ab09a707e3053c14220b49135c0ac5088204a71359122a07dd05fd07dd0b77132f0c9b0223012403b303e10660035907e8078807e8051e07e2037e07e80aef134d121b135f0aad),
  (8,64,0x1445096c0853040a144408ca144308db132d0baf065f0000144209440013086314410a79001300001405031c083002ef001100cb05be02ff13fe128313fa040713fd0d3f13f313c813f400cc04490000000600cb0006000014401174139f11a9003a00380817031c047c040c13b40000143f08e413a908a7143e0e08143d0d730278013d0049005100191255143c0d4c00660d9008961311143b143a076d031a1325113d076714381408136f143702f6143612ef087912ee143512ed13870d5014340d4c14330d4a14320d4614310d1907f90d4108770d3f08670d3b004909c6076512e313820e500023014a0023012d00bf00fd026100f0010b00ce088612a8),
  (8,27,0x14480d4a08670d19076702f80867123013640e49001300fd003900ce04c7000001ce0035012f00fd14470d7a139f09a707f903c514460aad141d0a820892043b141a13ba076505d407650ad9132d1214022100db039e02f8087f000008770341141202f1134308e400ba1191),
  (9,64,0x14b014af14ae149d14ab14aa14a814a714a614a514a4148a090a14a314a214a114a0149f149e149d0364149c149b149a14991498149714961495148a08fa14941493149214911490148f148e148d148c148b148a034814891488148714861485148314821481144b1480000008e6147f147e0000147d0000147a1479147814771476147508d508d41474145d08d114731472147114701452146f1456146d146c146b145d1468146714651464146300001462000008ba146114600000145f000008b708b2145e145d0309145c145b145a14591458145714561455145408a900001453000008a614521451144914500000144f0000144e144d144c144b089b0000),
  (9,64,0x3f303f203df098d14fe14fd098c098314fc14f409890988098708f214fb14fa14f914f814f714f614f514f403df14f314f214f114f014ef14ed14ec14eb14ea14e914e8097514e714e6148714e514e414e314e214e114e0096909680967096614df14d0096308d9096208ca14de14dd14dc14d014db14da14d814d714d614d514d414c6094f14d314d21469094c094b14d114d003af0947039c090114cf14ce14cd14770942093a0941094014cc14c6093d08ad093c08a114cb14ca14c914c814c714c6039c14c5145b14c414c314c21451145614c014bf14be000014bd0000092914bc14bb144914ba14b914b8149d092114b714b614b514b414b314b21477),
  (9,64,0x157d157c157b15281579157815771576157515740a171573157214c40a1315711570156f156e156d156c14e01566156501d71560155f155e155d155c09fd155b155a149a15591558155715561555155415531552045615511550154f154e154d154b154a1549154815471546154315421541154009de153d153c147b153b153a1535153409ca09c51530152f011f152e152d152c152b152a152915281527152609ba09b31525152409b615231522145a15211520151f151e151d151c151b14620415151a15191518151715161515144f1513151215111510150f150e150d14ff150c150b1509150815071506150514f409961504150314ac15021501150014ff),
  (9,64,0x15d615d50a9b0a9615d415d304df15d215d115d015cf15ce15cd15cc15cb15ca0a8b08ad15c9145d0a8915c815c7145a15c6149015c5145615c415c315c215c115c015bf041515be15bd15bc15bb15ba15b9000015b7144d15b6144b00b6021404780a7515b515b40a740a710a73098d15b315b215b115b015af15ae15ad15ac047815ab15aa15a915a815a715a515a415a315a215a115a00a62159f159e14f1159d159c159b159a159915980a1309e10a5209e8159515940a461590158f158e0a410a40158d158c00830a3c03cb0a3b158b158a158915400a360a2e0a350a341588158709fd09be0a30090115861585158415831582158103cb1580157f157e),
  (9,64,0x163715e516361635049915e1163415e00af50af41633163203d00af003bd0ac516311630162f15ef0aea098e0ae90943162e14d00ae70a8f0ae60901162d162c162b162a1629162803cb16271626162516241623162215cc162014ca161f161e161d161c161b161a052116191618161716161615161414e016121607161015ef160e160d160c160b03fe14ad160a16091608160716061605160416031602149d0abe16011600149a15ff14fa15fe15fd15fc15fb15fa15f915f7148e15f615f515f215f115f015ef15ee15ed0aab0aaa15ec15eb04f015ea15e915e815e714b315e6147715e415e315e215d315df15de15dd15cc15db15da15d915d803b615d7),
  (9,64,0x16a21686169d169c0b5e169b169a1699169815b21697169616951694169316921690168f168e168d168c1561168916881687168601771683168215f31681156d167c167b167a166e0acd0b3c16761675024316741673167216711670166f166e166d166c092309be166b153e0b30155b166a166916681558166716661665166416631662056416611660165f165e165d165c165b16591658165716561654161316531652165114ff055d1650164f1611164e164d164c164b050d0b10164a16490b0c0b0b164814ff0b080b070b06098d16471646164516441643164216411640163f15ef163d14f8163c163b018a053c0af90af8163a1639051d03c7051a03c5),
  (9,64,0x16fe16fd16fc16fb16fa16f909fc0bc716f816e30bc516f716f616f516f416f316f216dc16f016ef16ee15eb14db16ec16ea146e16e916e80bb116e716e616e50bac094716e416e305cd16e216e116e016df16de16dd16dc16db16da0ba008ad16d916d8093d16d716d616d516d416d316d2144915c416d116d016cf041514c515bd14c416ce14c2024c01970557053c05b116c916c816c70b930b9216c616c500320b8e04a10b8d16c416c316c216860b880b870af70a3716c115970b5e0a710b840a3b16c016bf16be16bd16bc16bb04ab16ba16b916b816b716b616b5166e16b316b216b116b00b6f16af16ae16ad024c16ac16ab16aa16a916a816a716a6),
  (9,64,0xc14098e1738173705480b0b0619053c0990098e0478173616411735150c17340afa0ad5098a093a17331732173117300c0b0c0a172f1722172e172d172c1639172b172a17281727172617250bfd17240bfb0bfa1723172216fe1721172016fb0bf50943171f171e162d171d171c171b03cb171a162616ad14db17190bed0be30bec0a3b0beb17181717171617151714171316fb008305fd0be20a3b150c1710170f14e00925091609fc0bde092209010bdd170e170d170c0bd80a3b05f4170b170a1709170817070bd6098d0bd509010989170617051704170317020503098d05e703c509030901045614f315fa14f1170114ef08fe08f20ab20a1508fb08a1),
  (9,64,0x178f178e178c178b178a1730178717860c6a1782178117800c650c64177f177e1769177d177c17660b890a37177b177a1779177816c017771776177504ab177416b9177315951772176f176e176d1598058a0c4e064204a70c320a07064115ab169315a9176c15a70b5209f90b500b1d0b4e09b117691768176717660a121763176216ff176117601595175a0c340a3c1756175501d717541753175217511750174f174e174d174c0a7209be174b174a09fd1749174816e0174717461667174517441743056415801660157e1742157c00b604ab0c0b0c1517411740173f16a60c1e0c1d0c0b0c1c0b17098e0c1b173e173d1711173c173b0c160c15173a1739),
  (9,64,0x21404bc0b5d0cb3047817120cb20b8d17d317d20cb00a750caf0a3b0b0817d117d0170917cf173706750b100cac0ac517ce16400cab0b6d17cc17cb17ca17c917c817c70ca60ca517c617c503d017c417c317c217c1171417c016fb17be17bd17bc17bb17ba17b917b717b617b515eb03cb17100c990af017b417b3066917b217b117b017af17ae17ad17ac17ab17aa0c8c0a8f17a916e30ae717a817a716e017a6170217a516dc17a417a317a217a117a015d305641627179f1625179e1623179c16d1179b179a1799145d06220c82062205b70c620b870622179817711797176f17960c810a6f0c800b730c5d0a2e0c7f1795179417351793179217911790),
  (9,64,0x181a18191818181718161815181418130ad30a71181217640b5e18111810180f180e1778180d180c180b180a18091675067916ba180816b8180716b618051804180318021801153e025804c50c650ce00b890c15062217f8180017d517ff17fe17fd16a60b140cdd17fc17fb0cda0c1517fa17f906220cd70cd60b1117f817f717f616490cd10b0b0cd00cbc0b930ccf17f517f417f217bf17f117f017ef163904ab17400b140ccb17ee17ed17cc17ec17eb17c90cc60aeb17ea172217e917e817e717e617e5163204ab17e417e317e217ba17e117df171d17de17dd17dc14d0024c04c50ad30c77054917db17da17d917d817d717d617300cb50b8d17d41649),
  (9,64,0x187b14fd187a185e18791878187718760d69187518741873187218711870183f186f186e186d14f6011f186c186b186a1868186709b618661865186418611860185f185e185d185c0d490d48185b18460d45185a18591858185718561855183f18541853185215eb185014da184f1477184d146e184c15d8184b145d0d2e14d3184a14691849149f184814560d290d241847184605cd184518441843184218411840183f183e183d0d1802ff183c183b0d14183a1839183818371836183500001834183306550d090d080b65183218310d050c4e0d040ce50d030a07182e182d182c182b00321828182717cd1826178b182118200cfb0b8e181d181c024c181b),
  (9,64,0x18d51594188b15400dfb0df618d418d301d718d218d118d018cf18ce18cd18cc18cb18ca0dec0d6718c918c818c7184318c618c518c018bf18be165218bd14ff0ddd18bc18bb188d18ba164d18b914e00dd40dd318b618b50dcf0dce0d6f0d6d18b418b318b2185e18ac18ab09fd18aa18a9186a0dbe0dbd0dbc0dbb18a6189e0db80d4e0db70d4a18a2172718a1163518a014d00dad1590189f158e0da50da40da30da2189c189b0d9d0d1d0d9c0d19189a18991898187f0d95189718961895189418931892185e1890150e188f161a188c150b188b14e0188918881887160b1886149d0d7e18851884188318821501188114771880187f01d7187e187d187c),
  (9,64,0x193218931931185e1930192f192e17bb192d192c192b15ef192a15e519291928192715eb06dc15e1192615e00e570e521925192406691923192219211920191f191e191d191c191b0e440d1d191a18460e42191919181843191718711916183f0e3b0e3a0dcf0dd519151914191318a7190c18b1190b190a190919080a741907190618ae0e1a0e190e300e080e2d1902190117800e230e220e210e2018fe18fd0e1b0d730e1a18fc18fb18fa18f918f818f718a718f418f318f21598025818f118f018ef18ee15b418ed18da0dcf18ec18eb187c18ea18e918e818e718e615ae18e5156901d718e418e318e218e0186e18dd18dc18db18da18d9186218d818d7),
  (9,64,0x1984193c198318f8198119801957168606ff16c9197f16c70cfb0eb1197e197d024c197c197b197a1979197819771976197519740ea80dce1973197219711970196f18e90cfb0e21196c18b80cfb0e3a0e760dd5196b196a196918a719661965196414ff0e910dd60e900da61961189e0e8e0e480e8d0d731960195f195e195d01de16ac1937187e195c195b195a18a719591958195716491955160e195419531952161a0209188e1951186c1950194f194e194d194c1938194b194a1949187f0e7618ec1948187c194718b31946185e1945194419431607194219411940193f193e149d193b193a19391938193719360e670e6619351934071f15f4193315f3),
  (9,64,0x19e419e319e219e10d920f0719e019cd0f0519df19de19dd19dc19db19da19c619d819d719d619d519d3172a19d116f119d017b60ef5172419cf170c0ef30da819ce19cd074819cc19cb19ca19c919c819c719c619c519c40ee70d1d19c319c20d9d19c119c019bf19be19bd19bc19bb17a419ba19b919b819b715eb0564171a179f16ad19b617190e800ed919b319b20ed60e2519ab19aa19a919a819a715970ecb19a619a519a40001198a196019a3198819a219a119a0199f18330275199e199d18af199c199b199a16a619991998199719850cfb1996194b199519941914198a1993199216a418ee1991198f198e198d198c198b169e1988198719861985),
  (9,64,0x1a2d1a2c1a2b1a2a1a291a281a271a260e3a0dce1a251a241a2319ca1a221a21180d1a201a1f1a1e1a1d175d06791774180817731a1c17720e1a0f410c720ce00f400c150c721a1a1a1919f81a1817fe0f3e0dd61a161a151a1419e30e360dc90c720f381a0f1a061a0a1a091a0817f01a0716390f2d17820f290da61a041a030e1a0f220f210e250c7219fe19e219fd19fc19fb19fa19e300b304ab0f1b0c7719f7174018f216a60f190d8a0f180cb30e810a3b0f1819f619f5173b0f170e25025819f419f319f219f1173919f019e30f150d730dcf19ef19ee19ed19ec19eb19ea19c601d70e0f0752053c01d718af194218ae19e917340e0b0d5e19e619e5),
  (9,64,0x1a831a8204c4173a1a8117cd1a8019fb1a7f19e31a3a1a7d1a7c1a7b1a791a78199d17bf1a771a761a7519d5044717400e800e941a741a7306861a721a711a701a6f1a6e1a6d1a6c1a6b1a6a0f760e481a6919cd0e8e1a681a6719ca1a6619eb1a6519c61a641a631a621a611a6017bb067917e41a5f17e21a5e17e11a5c19ba1a5b1a5a1a5915eb0e3b0b890ecf0ed00c800b870e3b1a561a551a131a541a531a3a1a511a501a100f591a4e1a4d1a4c0e3b0e211a491a481a471a461a3f176f1a3e1a3d02580cf3065505b70f5e0c530258190f18ee190e1a3c17960a740e0f1a3a1a391a381a371a3619e71a351a341a3117860e3b0e261a301a2f02581a2e),
  (9,64,0x1acd1acc1acb1aca1ac91ac80a0e0aaa1ac71abc09631ac61ac51ac41ac31ac21ac11ab61abf1abe1abd1abc1ab91ab81ab71ab61ab41ab31ab21ab11ab01aaf094f1aae1aad08a71aac1aab1aaa000005cd1aa9184416691aa814ce1aa715ca093d15c80e800f3f1aa51aa41aa31a100ecf0f430cd00c150e800e921a9f1a061a971a021a961a951a941639000102580de40ec400011830196019f41a881a931a921a100e1a0f91199f1a91027502140c720c790f900c7700b319f90e800e9f19991a901a8f1a850f8f0e250cfb1a8e1a8d19f21a8c1a151a8b19e302580ebd0f8c0b8d1a8a19670f8b0ec90f8a0a3b1a881a871a861a8519601a840d9b0f87),
  (9,64,0x1b2c1ad91b2b1b2a0b061b291b281b271b261b251b241b230214053c019703c71b221b1c0fe70fb21b211b201b1f1b1e1b1d1b1c1b1b1b1a1b191aca1b171b161b151b141b131b120a461b111b101aba1b0f1b0e060b0532162d1b0d06140fe014e31b0c053e03c5060703aa1b0b1b080fde0a8f162d15e51b0a1b0914cb1b081b0615da1b051b041b031b021b011b001aff1af40fdb1afe1afd1afc1afb1afa1af91aca1af71af61af51af41af11af01aee1aed1aec1aeb1aea1ae90fc91ae81ae71ae61ae51ae41ae3161a078b1ae21ae116991ae01adf1ade16030abe1add15ff1adc15fe1adb1ada1ad905101ad81ad71ad61ad41ad30abb1ad21ad11ad0),
  (9,64,0x5491ba41ba31ba21ba016a01b9f1b9e1b9d1b9c10251b9b1b9a1b991b981b97101f0c4a1b931b921b911b5f101c1b8c1b8b1b8a1b891b8816c01b8704ab0c77065604a71b861b850ec70a3b16c016801b841b8315861b821b8016781b7f1b7e1b7d1b7c1b7b1b7a1b791b231b731b721b6d1b6c1b6b169916971b6a1b691b68058c1b671b661b651b631b621b601b5f1b5c1ace1b561b551b541b5318d11b4e1b4d166c1b4c16691b4b1b4a1b491b481b471b461b441b431b421af61b411b400ff31b3f1b3e1af21b3d1b3c1b3b1b3a0549054e1b391b38068404bc1b371b320b080fee16471b36164516131b351b341b331b32050d1b311b301b2f1b2d160d),
  (9,64,0x24c064f024c053d1bf31bf20686053d1bdc1bf11bef1bbf1bee1b1e05b11bba1bed1bb9054906821bec1beb054910401bea1be9054f053c067f05321be81b0d103e0c9017e917bf1be71be61be415e51be31b0919991be21be11be006861bdf1bde1bdd1bdc1bdb1bda1b231bd91bd807af1af31bd71bd61bd51bd41bd3161a0b081bd21bd01adb1bcf1bce1bcb1bca1bc91bc81bc71bc60b6210311bc51bc4051d1bc31bc21bc11afb1b201bc01aca1bbe1bbd1bbc1bbb1bb81bb71bb61bb51bb41bb304991bb21bb11bb0160817bb06691baf19221bae1bad16301bac1bab160215eb0ae71baa062210261ba91a3d0c7f0a751a8916a51ba81ba71ba61ba5),
  (9,64,0x1c4c1c4b1c4a1c491c481c471c451c441c431bc41b1b1c411c3f1ac01c3e1c3d0bfd1c3c1c3b1c3a10610fe01c3917c507481c3819cb180f1c3717211c3617aa105e0a8f1c3516e30fde17a80686064f06551c321c311c301c2f1c2e1ba8182505490f911c2d1833068605b71c2c1c2b105b0c771a8918251a891c2a062219af176f19ae182119ad1c2916861c2716cb1c261c251c001c241c231c221c1e1c1d1c1b1c1a1c191c181c161c151c121bcc1c0c1c0b1c0a1c091c071823197b1c061c051c041c0316841c021c01198a1bff19991b4a1b441b4806861bfe1bfd1bfc1bfb1bfa068604c51bf91b3a0e80104310250a751bf81bf71bf516131bf41b34),
  (9,64,0x622064f1ba81c8a1c891c880683053c17fa1c87062204c50549055705491c8617f81c851c841c83054f03f51c821c811c801c7f00b606141c7e1c7d1c7c1c7b18301c781b1f1bf21c7a1c791b1f1c770c6a1c761c751c74062206821c731c7217331c71075705321c701c6f04ab1a0017e319a4172b19ff0e3b10890cf30c770b141c6e1c6d1c6c1c6b1c6a1c691c52003204a110880c771b471c661c651b230ca6108610851c641c631c6210810c7706861c611c601c5f1c5e1c5d1c5c1730107e0a750b081c5b1c5a170917cf1c5906750a75051303f5058c1b3117ce17351c581b2f0caf10221c551c541c531c521c511c500b5d0ca51c4f1c4e10701c4d),
  (9,64,0x106550cfb0f4200011ba81c001cd51cd01cd41cd31c7f0b93109905491c680e80102610bc0c770e801cd21cd11c5f10bc10bb1cd01ccf1cce1ccd19991ccc0b9310931ccb1cca05491cc91cc81cc71c6b1c7b1cc61c5217911cc51cc41cc31cc11cc01cbf1bc81cbe1cbd1cbc1bc404ab1cbb0e8010401cba1cb906861cb81a711cb71cb617ec1cb51cb410ae0c901cb317c5103e1cb21c821cb11caf1c7f1c821cae0f6a1cac1cab1caa1ca91ca81a891ca71ca61ca506221a43176f1a4217871a411ca31ca21c9f1c561b931c991c951c941a2d1c931c9218131c9117641c90180f0001054900b6064f1ba81b471c8f1c220b141c8e1c8d1c671c8c1c8b),
  (9,64,0x1d0e1b1a1d0d1aca1d0b1ac01d0a1bb31d091abc0dad1b111d081aba1d071b0e1d061ab61d05193407481d041d0319701d02189d1d01191b1d0018460d9d19191aa51cff1c001ccc1c821cfb1cfa1c151aa51cf81c001cf71aa51cf61cf518291cf41cf31c341cf21cf11cf01cef1823065519af1a3c19ae1cee19ad1cec1ceb1cea1ce91ce816840258064f1c341bfd1cd01ce71ce61c221aa51ce51ce41c88065504c5068605570e801ce31ce21c851ce11ce00001062219991cdf1cd01cde198a1c311bef1bf206221cc21ba81cdd1cd01cdc068606821cdb1c721a891a7e1a891cd917e91beb06221a9b17411a9a1cda1a991cd817bf1cd71be61cd61b0d),
  (9,64,0x1d5c1b480de41d391d5b1d3c1d5a1bfa1d591b23025802141d561b3a0cfb0ea8196b1d551654160e0b5e1d250275064f0275053d1d4d1bf20d0d10d91d501d4f1d4d1bbf1d4c1b1e1d4b1b1c0e2d1b8c1d4a1b8a1d491b8810f40e481d471d461d451d440de41d431d1d1d421d411d401d3f1d1e19601b4a1d3d1be01d3b1b461d3a1b231d381d371d361bd81d351af410e81d341d331d321d311b3c1d301aca1d2f195d024c161d1d2e19951d2d1b381d2c18a71d2b194a1d2a187f0e761d2919471d281945198e1d271b3402431d260b301d241d211d201d1f1d1e1d1d1d1c0e180e661d1b1d1a0db81d191d181d171d161d151d141d131d121d111d101bc4),
  (9,64,0x1de1b421d4d1da91da81da71da6195d0cfb1da51da41da31da2161a1da11da01d9f1d9e19601d9d0de411111d9c1d9b04741bcd1d9a1bcc1d411d4f1d991d1e1d471d981d971cc31d961d951d941bc81d931d921d911bc406ff1bba1d901bb919501d8f06861d8e1d8d1d8c1d8b19621d8a1d89194919340e8e1d881d8619a0198a16541c001d831d821d810cfb1d6d0d0d0f5d0d0d1d7e1d7d1caa1d7c1c2e1c271c2b11070e251d471d7b1d7a1d511d781d771d761b97198a1d751d7419041d731995198a1d721c001ba71d711d70024c1d6f1d6e1ba21d6b1d6a1d691d221d671b921d3a1b5f1d661d651d641d631d6219741d6119721d6019701d5d1b44),
  (9,64,0x1de61de51de41de31de21de11a3a1ddf1dde1ddd1ddb1c791d5b1c461dd91cbd0f2d1c761dd81c740ecf10f61dd71a8206551dd61dd51dd41dd31a051dd21a6a111f0e481dd119cd10f41a681a641dd01dcf1dce1dcd19d506791a001a5f19a41dcc19ff1c001dc90e800ec41c341dc91c341c280ecf1dc81dc71dc61da11dc51d5d1bef1da11dc41dc31c221da819961dc219901aa51dc11dc01dbf1da11dbe1d781d9d1dbd1dbc1dbb1c1506391c321dba1c301aa51db91c001db81aa51db71db61db51db41db31c001d5800010cfb1aa51db21db119a01c001d541bf91beb0e800f3d19881daf0001199919601dae1da11dad1dac1d5119881dab1daa1be0),
  (9,64,0x1dbd1e0400011c821dbd1de01dee1c8f1c341e171dbd1e151dbd1dea1dee1cae1cf11e131c341e121e111a371cf11e101e0f1e0e1e0d1dd41c341e0c1cf11e0b1e0a1e0906551a431a3c1a421e081a411d471df81a881ce70655064f1aa51e071e061a101d5d1cdf1dee1e031d5d1c311e011c780f591cac1e001ca8065506821dfe1c7200010e3b0e1a0ec40001182e1d471dfb1a881dfa1df91deb0e1a0f421df71b471d761c220e1a0f1c0d9b10990d9b1df61df51c8b0ecf0ec4198a1a8e1c001c8a1df41a10112c0e250cfb1df31df219f21a8c1df1024c1d531a8a1a131df01c831def16a61dee1ded1dec1deb1d471dea0c720f871de91de80f591de7),
  (9,64,0x9c309c100d81e511e501e4f1e4e1e4d1e4c151209b400001e4914af1e4814f414f014aa1e461e451e441e431e4214e807f80362035308f21e411498097c097a08fa08f808f608e91e4014ec1e3f148c1e3e14e8035314891e1d14871e3d14851e3b00001e3a000014cf1479095709550954114c08d102f108ce08a71e391e381e3714c614c314671e351e341e33000011461145033308b21e1d1458092c089d1144000008a60000144e14bf1e321e3111411e301e2f1e2e1e2d1e2c1e2b148a1e29145f1e2708a31e2600001e2500001e24000007f41e231e1d1492145918361e22148211381e21145100001e2000001e1d1e191e1c1e1b08bc00001e1a0000),
  (9,64,0x1ea7145d04ee1ea61ea51ea41ea314521ea21ea11ea015bf1e291e9f031200001e9e00000a940a921e9d15bf00cb1e9c1e9b1e9a1e201e991e9814540a8500001e970000144e1e961e951e940083014a1e92155c1e911e901e8f15541e8e1e8d03df15511e8c154f1e8b154d1e891e881e871e861e85145f158b154209de09dc157d153409611176006309c51e80152a0a200a1e1175117409b609b31e7f1e7e1e7d1e7c11470000039c151a1e5015181e5315161e1a144f1e7a1e791e7800001e731e72011f1e6e1e6d1e6c1e6b1e6a1e691e681e671e661e651e2503481e641e631e621e611e60148308a31e5e15101e5b1e5a11631e301e581e211e531461),
  (9,64,0x1ed21526090b09b31ed11524119715231ed01520151f1ecf1ece1ecd1ecc000004151ecb15191eca1ec91ec81ec700001633164205080ab811a80983162e14f40abe09880abb08f214f91ec61ec51ec414f215f9012403c511a409661ec314d004f0032a04ed031c11a311a21ec2162803340a9603150a821ec115ce1ec015cc119f093a119e09401ebf14c60a8908ad0a8608a114cb1ebe1ebd1ebc144e1b02039c15be145b15bc1e3d15ba1e21000015ee1ebb15ec149d080b1eba1eb91eb81eb715fb1eb51eb403701e2a1eb31e1f15d415fb1eb21eb11eb0149615c9148a119714941eaf1492148f1eae1ead15bf14881eac1eab1eaa1ea91ea8119208d4),
  (9,64,0x8d7090e09b50bb208d208a111e51f1c03641f1b1f1a17041f191f1808fa1f171f161f15034e08f2034a031c08b508a108eb08e908e8089c1f131f121f111f1009b508d41f0f16d811db1f0e1f0d1f0c1f0b1e191f0a1f0914c31f0708b914611f0516d803091f041f0316d51f021f011f001eff08a7000008a61e191efe14491e1f00000177014611d211d11efd16bb00280b3c1efc16701efb166e11cc0a2e09970a341efa15870b3009be15861ef91ef81ef71ef61ef503cb1661157f165f1ef4165d1ef3165b1eee1eed15571eec1eeb1eea15501ee91ee61ee5012d1ee31ee2153a1edd1edc0b3a0b381ed9166201171ed81ed71ed61ed51ed41ed3165b),
  (9,64,0x1f5d1f5c04df1f5b1f5a1f591f581f570a791f561f5516da1f5416d80a8916d71f5316d51f5216d3089b144904c30a6f04c004a70a3e0a2e0a690a670a660a220a320a1e1f4e1f4d1f4517501f4c174e1f4b1f4a15a81f48045d09f9045a043b09c809b109f209f009ef09a509b808a31f451f4409dd1f421f411f40157d1f3d1f3a1f39011f1f381f371f361f351f341f331f321f311f301f2f1f2e09b61f2d1f2c1f2b099f098e0969099a0c000bfe0964093a1f2a1707035c098303e203c50949093a0979092e093e089d0c0011f11f29171e14de1f281f261f251f24171e1f1316de1f2316dc1f2214bf11ea1f211f201f1f006305d40914090114f01f1d),
  (9,64,0x1f95145d1f941467151514561f9314641f920000123414611f910000123202ff1f90183b03091f8f145b18381f8e1f8d1f8c000002fa0000058a0b590b580b2c1f891f8800281f861f85176016b71f831f811f8002431f7f1f7e1f7d1f7c1f7b1f7a1f791f78174c1f77174a0b3017491f7617460b130b110b09098e05480b020b010ae409a00c0a1f7517221f741f731f6a17ae1f7217ac1f71171e018a04bc09230a3b050b1f701f6f1f6e0acc0ac5014a037e03df1f1e0ac70ac51f6d1f6c0ac2098d0abf09010abe17061f6b170405030ab80ab70a821f6a1f691f681f67121a0bc71f6616e303341f651f641f631f6216f31f611f6016241f5f039c1f1d),
  (9,64,0xdf40df21fd91fd8011f1fd7152d1fd61fd51fd41fd31f971fd21fd10de600ce1fd01fcf1fce14501fcc1fcb1fca15061fc914f4126b126a1fc81fc70d690d670d650d631fc51e8812651264126312621fc4189b0d450d430d410d3f1fc314d71fc214d51fc114c6125a0d9e125902ff1fc01fbf0d1402ff0d1100001fbe1fbd1fbc187612541fbb1fba1fb91fb814af1fb7149d1fb514aa1fb31e701fb214a51fb1148a124c1fb01faf14a11fae1876011f1fad1fac18731fab1faa1fa91fa812451fa71fa600001fa5186700d81fa41fa3186411381fa11f9f1f9e1f9d183f1f9c1f9b123b02f11f9a183b06af1ea61f991ea41f9800001f9700001f96146c),
  (9,64,0x12b30da412b20da22013189b0e420d1d0e3f0d19193720121935187f01bb168320041fad20111607200f1eb501c91fb6200e1fa41925200d200c200b19481878191a18760e751875200a1873186f2009186b2008200720062005191d200415ed12a30d4820031846033715ea200215e8200118562000183f1fff15e31ffe15d31ffd15de1ffc15cc1ffb15da06aa15d71ffa15d5129a0e4d1ff91ff804df1ff715d11ff61ff51ff41ff31ff21ff1183d129102ff1ff0183b128f183a1fef18381fee18361fed00000d950d9312890e1c128812871fea1fe9188c15651fe61fe51fe41fe3011f1fe21fe11fe01fdd1fdc185f18cc1fdb1fda18501534184f1528),
  (9,64,0x7305fd0d880a3b204f17100d840d820ef60bde0d7f09010ef6204e0d750d7301d7204d204c19ed0d6b0d190d69204b204a2049011f0d5e0d5c0d5b20472046204519c62044204312e90eff204219c20f0020412040203f203e203d203c19bb203b16ef203a16ec203916e80ef416e71f9416e5203819c205cd203716e119bf20362035203419bb20332032203120300d14202f202e202d202c202b12d30e2212d20e20202918fd2028202718e8202618e320252024202319391976202218d7192d167b192b166e0eaf0ead202120200243201f1673201e201d201c201b201a201918ca0ea20d67201818c8201718c512b90dd3196118b50e760dce0e750d6d),
  (9,64,0x20891a0301de02140d970e25000f18282082204d0e870b8d01e6014a007320500e7f0e7d208820870e770d730e7619ef208619ed01d70e702085208420831a6c208217c712560f07208119cd033917c4208017c2207f19db207e19c6207d17bd207c17b903c11710207b207a0669207917b120782077207620752074207319c4207219c20e4219c1207119bf207019bd206f19bb206d206c19f7176e2069206819e41a282067206619d3175a2065206401d720631753206220612060205f205e205d205c205b205a205920580de30de10f2f0c1c0dde098e0dd10da40dc60dc512f712f620571a0320561725205520540d9a0d980d960d730d92205320522051),
  (9,64,0x20cf1b12050b078a20ce1adf03ee037e0abe0fc014f9160d20cd1ad920cc1b2a05081ad820cb1ad620c91eb420c8209e20c71b0220c61acc014a03c50146032a1b1d1b1420c51b1220c41ab820c31ab620c120c020bf031320be20bd03b203aa03a8031c03a602ff14cb15da1ebd1b0420bb1e3420ba000020b920b8132920b720b620b520b420b320b220b120b01ae920ae20ad20ab20aa20a920a820a71aaf132320a620a508a320a4208b086020a31ff520a2119720a115c620a0209f209e080a209d1ff31b02209b144b20990000209720962095209408d12093209208a720911e212090208f208e1aaf208c208b08be08a708a3000008ba00000e9e0dd6),
  (9,64,0x213e1b8705ab04a7213d1b8521391c09213221312130212f055104bc1be81b32017703c7212e1b1c05380532212d1b0d03ed03c5053003aa212c1b081bc7212b1bc51af40521212a21292128079320af212721262125212421231bb52122212121201abc04f0211f211e211d20b41ac2211c1ab6211b211a21192118211721162115211403b621132112000015b11ef221111b682110210f050d1b67210e1b65210c1eef210b210a2109210821051b5521041b530490043b15861ee120ff20fe1e7f20fd20fb1eda20fa20f920f8145f20f220f120ec20eb051020ea20e920e820e620e520dd20dc20db20da20d61af620d51b4020d41af020d220d120d020b1),
  (9,64,0x219e0000219c219b219721960032061421951c7d21941c7221931c6f0549219221912190050d2160218f218e218d218c218b218a21891c4e03d021882187218621621c4921851c47218421832182218103cb2180217f1ca2217b217a2179217821762175210521700083053c216d1c5d054804bc03f803f503ed0366216c1c52008305df216b216a1b1d216921681c6f21672166108c21652164216321622161002805d520d4215f121a10821353215e215d215c078b215b215a21590abe215817a62157036903660abf0fbb2155215421531c47215221512150214f0bc5214e214d214c214b214a214921482147214620c42144214221410bb12140213f1aab),
  (9,64,0x21e01d1a071f1bc321df1bc121c61d1521de1d1321dd1bbd21dc1bbb21db1bb721da1bb506dc1bb221d91bb01d3b1b72024321d51d1f21d31d0e1b551d0d1b531d5c20d221d21af621d11b400214014a0e7610e2160e1eb501e6053c020903c721d01b1621cf1b1421ce1b1221cd21cc21cb21ca137e21c921c821c721c621c521c41af621c31af421c11af021c021bf21be1aeb21bd1ae9137321bc21bb21ba21b91ae4024315ee0e7521b8191721b7011721b6119721b521b321b221b11d1321b021af21ae21ad0d4521ac21ab21aa21a921a821a720bd21a61abe21a51abc21a41ab821a31ab621a21ab321a11ab121a01aaf0d2e1aae219f08a70d2b1aab),
  (9,64,0x1e801e5a11630000114b00ce003809c122111e4d116f00002217000000d82216221122151e4e22142211000022101e2c220f14e81e3d145f220e0000220d0000003800ce1e1d1836114e00001138000000ce0000220c08a31dec220a1ddb1c9900b3061422091c7d22081c770d9b220721fa220622052204000f04a122031c66139310861393220222011c62024c17c80e7622001a6621ff21fd21fc21fb1de121fa21f921f821f70f0521f621f521f421f321f221f121f021ef1c4421ee1c4121ed1c3d0ef51c3c21ec1c3a1d9f21eb1d961c0b1d941c09024c0214196021ea1d9c1d4401de21e921e121e801bb21c221e721e621e521e421e321e221e11bc6),
  (9,64,0x3802f108af08a11e3d000008be08a307f4223d223c1f151f02202b1efe0000223c1e19012d00f613a513a4223b1ef500120b38222e1ed4144e165b13a30a1e11531174223a1574119709b31e7f223922382237039c1ecb1e501eca22171ec8223322321e6913a1223100001e6308e4222e1f98220d1e2111b511b32228000000cb2227144e08e41eaf1512113b00001ec21ec4139e097a1ebf14e8119708f81e4022261e1d1eac00db031c1154114c222514c604ee02f104d1000002ef089d139b0000144e1e341ea922241ea7148a00e21e1d222315bf1eaf14821e4b0000006300fd22211e6a2220221f221e1e6603531e6422111e6222171e60221c0000),
  (9,64,0x22601f57226614bf0124037e090b090100122265226422630aa10a8200fd03410353223e0a990a8222622261119808f20a8a08a111971f1722521f15034e0ab40a7e08e42260225f225e225d113908d4225c16d804d11ea4225a22591e3d208b0a79225800cb225722551eff044e0a670423043b0a290a1e1180117f0a1d0a1b0a19000022511e7e224a1f3422501f32224f1e791e8b224d07ff09f00418040c08eb08a309a10000224a00001140223c1f0b000009ac08a300d809c12246224522441f2e095d093a095711550950089d22431f180038097a02fe031c0935089d092a000011ec114c224214bf1e392241224014bf223c1f0113a7223c223f08a3),
  (9,64,0x1254125213ce128300fd00ce229a15741fb51e72229722962295229400d82293221122182290228f1f9d1f971f941461127700ce228e227c1e500000228d1f8d228b228a22891e43228814e813c300ce124500ce00f0031c01b602f122871fbf06af02f11237000000cc1e3402fd000022860d6322851fa801b61e1d2284000022831e2c2282148a2217145f228008a3227f1fa800d81e231e1d0000227e0000227d0000227c0000045d11c20b270b25227922780012227622751f401ef4227322711ecf01172270226f226e11b5226d0a791eca226c1f30226b1f2e11971f2d226a1f2b0af20ae40ae8093a035c11a60adf0add115a11f12269171e22682267),
  (9,64,0x22c81e7913ef0e1c13ee128722c61fe922c522c41fe422c31fe122c222c122c02005201a22bf1fda1ffd1edc1ffc165b12c312c122be22bd011722bc1ed722bb22ba1e6a22a522b922b81fd112bb00ce22b71fcf22b6145013dc126a20131fc70e750d6712ac0d6303590d9e13d702ff22b21fbf128f02ff128d0000200422b12003187600e71ee322a41e2322b015fb22ae220e01b6228122ad1e1f1ff922ac22ab22aa200a1faa1ff01fa812ac1fa722a900001fa522a81fa31fa122a722a622a51ff222a41ea813d102f122a3183b22a21ea422a11ea122a015bf22171e9f06a800002229000000cb02ff229f1b0200cb229e1e9b1ea41e201836229d1f8d),
  (9,64,0x22f61f6022f51f5f03241f1d22f422f304df22f21f5a22f122f01f1822ef203222ee2030128f202f128d202d22ed202b22eb22ea204f1f4822e722e62045205e22e5223c203a1f3d22e422e3011f22e21f3722e122e022df22de222922dd22dc22db1e7922da1e1f0db1126d12f50bfe0dae093a0da00d9e1267117f005113f822d9205422d81f2522d720300d4c0d900d460d1912e9227622d622d5005105d40d37090122d31f1d0d320d7a12e20bb20d2f08a112e21e300d270d19011f22d222d120490d1600001245223d22d0000000d80d5b22cf19bb22ce22cd003502f122cc20300839225b22cb1ea422ca1f091f941f0722c920300309202f1f03202d),
  (9,64,0x232c145f232a20dc232920da0422040c1e7f222c232600002321031022ba231e080a033b22a514bd231c151008c30000231920b123181b12231720ad231523142313031000120786231220a2035b0341119713201e401eb42311209e1e9b1b02230f0000230e209600fd031c00f602f120c50313230d208b07f702ff230c230b140a0000230a08a32309031023081aaf2306000000cb00001e201e34230400000e8f0da4230220540184014a0e650d7300081f8622fb22d20e5c0ac5013d00fd005122d40e550e50230123000e430d190e75204b22ff2049011f0e6e22fe22fd22fc207422fb1f6713c00eff22fa19c207f31f6522f91f6322f8203d22f719bb),
  (9,64,0x3e103660359030a236a1c47006305db2369236820c502f12367216623661e34141823652364236312182362001202f323172307113911d6141620a608c3208b0860236022f0235f1197235e1f52235d030d030a0a8a089c235b235a2359214808d708ca11db02f12358235708b9000023551b8204b3043b23541b7c2350212f2349234823472346050e037e212c1b2a012d032a23451b12080d03aa23441b080359031c04d602ff22b21b022122234321201ae9080b23422341234008632307233f0000233e233d233c2114233b233a23391aaf04ee2305233823371ea023362335208b1e912236233420eb23332332050820ea233120e8232f220e232e232d),
  (9,64,0x14a00fd0e75136f1eb5220e013d03c501c9032a00f020c023b3031300cc20bd23b223b123b023af142b23ae23ad23ac12a123ab23aa20b123a91ae923a720ad23a60d7a142720a823a51aaf113d000023a408a31426208b01171ea912ac22a91fee1e3400cb23a323a123a0239f20bd239e239d239c20bd06af2305239b208f239a1aaf08b9208b123508a7123400002398239723932392002805df2391216a23901c6f238f2166050b238e238d238c05082361238b238a23892388238723862385214f0334238404ed23831218214a0aa62148238223812380237f039c237e237d2175237923782377237623742373232a236e006303c5236b2159035c037e),
  (9,64,0x223c202b00e200002211221421fb23e921ee2170007305df23e8216a23e72169125623e623e523e423e323e2000805d523e1215f14391082143923e023df215c02431f680e7523de207023dd23db23da23d921f023d823d723d623d50f00238423d423d3083902f123d2000023d1214623d0214412e221410ef4214008b91aab21e323cf21db213121da212f018a014a21e123ce21e021ca01bb23cd23c523cc00e723a823cb23ca23c923c823c723c623c5212123c421ad0337211f23c3211d12a121a823c220bd23c1211a23c0211823bf211623be211406aa211323bd000021c120f1011723b921b123b721a420dc21a320da23b6231523b520b123b41b12),
  (9,64,0x1290000012ac223d00d812a922f8225b00c6225d02ef1ea422d822592217208b00cb23fb02ef1e7923f91e7922d3224d22e5000022cf222900d800ce2246000023f71e79125e13c50035114c125c089d23f62030123d0d63123900000035223c09a708a1123508a31230000000d8223d223c00000449128323f5157423f42216229512a923f31f9800cb00ce00cb2216144e000022a91f8d00db00ce12ac00ce02ef000022a400ce22a31fa823f115bf01b6000000cc000007ff13a10a7700001194000000cb11b322521f2e02f80add119d089d0038115011eb114c23ed14bf00db0341113b08a10a7708e40a7908e40038117f040a040c040700001147089d),
  (9,64,0x22ed1e3424200000123d0d3f115e235723c7241f23bf234823be2346012400fd23c5241e23c423af00c6241d241c20bd00c6233a241b233722a0233623a70310239f000012ac0000123920bd24181aaf2416241524112410001205db240f2368240e216623fd1e340012240d0507240c1194240b0a79240a240922592304208b240823732407222c240508a10038031c2403235f0038034102f8030a24022148223b20fd0449040c23f5145f240023460809034100e202f11e2020bd233b2224222000ce23f3231e144e14bd22b6000023ff031012b10d9e23fd2030010c00fd12a20d190006227600c6223d129d0a8200f000ce00351e1d12980e4923fc223d),
  (9,13,0x241c0000094408a100c600ce11a908e423d9242223d0236e005105db00f0236813c00000000602f324212307113d11d60117225e),
  (10,64,0x96a248d248c248b248a2489248824872486247b14d9248524842483248224812480247f247e247d247c247b0943247a247924782477247624742473247224712470246f14c1246e246d246c246b246a24672466246524642463246214ad14ac2461244414a92460245f245e245d245c245b243d2459245824572444245424532452243d2450244f244e244d244c242e1484244b244a24492448244724462427147c147b2445244408d92443244224412440243f243e243d243c243b146a1469243a242e146624392438243724362435243424272433243224312430242f242e08ad242d242c242b242a24292428242724250000144a1449089c000024240000),
  (10,64,0x24ea24e924e724e624e524e424e324e2157a24e124e024df24de24dd24dc24db24da24d9156a15691568156724d824c7156415631562156124d724d624d524c724d424d324d2246424d024cf24ce24cd24cc24bd154c24cb24ca24c91545154424c824c709e1153f09da153e24c624c524c424641538152f1537153624c324bd153315321531152424c224c124c024bf24be24bd09be24bc24bb24ba24b924b824b7243d24b524b424b324b224b124b0151424af24ae243724ad24ac24ab248e150a24aa24a924a824a724a624a5246424a324a224a1248e249e249d249c2464249a2499249824972496247b14ee249524942493249224912490243d248f248e),
  (10,64,0x255625552553255225512550254f254e1621254d254c24782549254825472546160f25432542246825412540253b253a2539252b15f825352534245515f415f32533253203c725312530252f252e252d252c252b252a252915e115e02528252715dc25262525244125242523252225212520251f251e251d0a8f251c251b251a251925182517251625142513251225112510250f15b8250e250d242b250c250b250a24f925092508250724d92505250425032502250124ee15a6250024ff24fe24fd24fc24fb246424fa24f90a560a550a54159724f824f71596158c24f624ee159315921591158724f524f424f324f224f124f024ef24ee0a3724ed24ec24eb),
  (10,64,0x16ca159725bf25be25bd25bc25bb25ba25b925b80b8925b725b625b525b425b325b125b025af25ae25ad25ac16b425ab25aa24eb25a925a825a725a625a525a416a116a0169f169e25a125a0259f25461691259b259a2599168b168a25982597019716850a0d16842596259525942546167f1675167e167d25932592167916781677153e25912590258f258e258d258c0a71258b258a2589258825872586252b25842583258225812580257f165a257e257d24ba1655257c257b257a25792578257724d925712570256f2546163e256a2569249f053d25682567256625652564163825632562248b25612560255f255e255d255c255b255a0aeb255925582557),
  (10,64,0x262225ff2620261f261e261d261c248e0afc24a0261b261a2619261826172616261526142613248e172926122611248b261024f4260f260e260d260c260b260a2608247f260726062605247b26022601260025ff25fe25fd1712171125fc25fb0bdf25fa25f925f825f724a625f6246425f425f325f225e225ef25ee25ed25db25eb25ea25e925e825e724440a6025e625e525e4170016ff25e325e20bca25e125e025df25de25dd25dc25db25da25d916ed158e25d8244416eb25d725d6244125d5248125d4243d25d325d225d125d025cf25ce0a8f25cd25cc25cb25ca25c925c825c725c5243225c425c325c2242e025805b70b1916cd25c125c016cc16cb),
  (10,64,0x2676267526742527179d267326722671266f266e266d266c266b24f90c82266a2669266826672666266524d9266426630c0b178d2662266117891788266024f91785178417831597265f265e265d265c265b265a26592658265725ff265524f226542653265224ee06450c5317711770265126500c500a090c4f0a07264e264d264c264b264a24c70b54264926482647176b176a264626450a12176509fc176426442643264225ff175e175d175c175b264124c7175917581757153e2640263f263e263d263c263b0a71263a2639263826372636263525db263324c126322631263024bd262f262e262d262c0c1f262b262a262926282627262624d926242618),
  (10,64,0x176f182226e725a3181f16cb181e168426e626e526e426e326e226e10cf326e026df26de26dd26dc26db268d26d926d826d726d626d52592180626d426d326d2062226d126d026cf26ce26cd26cc26cb26c726a60cd226c226c1262326c026bf17f326be26bd26bc26bb25be26ba26b926b826b726b626b526b326b226b126b026af256b17e026ae26ad26ac26a926a826a726a6047826a326a2260326a12578269c269b269a268d0c7d25f1269625f0173a17cd2695269406142693269226912690268f268e268d268c268b174016c7268a254417b8256326892688268725602686268526842683268226810c902680267f267e267d267c267b267a26782677),
  (10,64,0x274527442743274218a5163918a414e018a327412740273f273e273d0daa189e0da80d73189d185e0da6273c273b273a27392738171b14d0171a16ad17191477273527342733273227312730188e188d272f272e188a272d272c272b272a2729272827272725272427232722271f271e271d271c271a245a27192718186927172716271518631862271427130d4e271227112710270f270e270d270c270b270a1851158e27092708184e2707270627052704270327022701270026ff26fe26fd26fc26fb0d1d26fa26f926f826f726f626f526f4062205960d0a0c530d0626ef26ee26ed1830182f26ec26eb00b6182a0b5d182926ea26e926e826a618241823),
  (10,64,0x2580e3a190f1904278b278a2789278819111910190f190e17961598190d278727862785278427831905190427822781190315982780277f0e2819000e260e2518ff18da0e21277e277d277c274d277b1775158c1774177317721540277a27792778277718f618f52776277527742773277227712770276f276e274a276c276b276a276918e1276818df18de27672766273527652764273218d6175b2763276227612760275f275e275d275c0dce275b275a2759271f27582757271c18c418c318c216a618c1275627552754275327522751275002140dd518b718a7274d274c274b274a18b014ff18af18ae173414e018ad27492748274718a818a70dbf2746),
  (10,64,0x19ac27fe27fd27fc27fb27fa27f927f827f727f627f427f327f227f127ee27ed27ec27cd199027e827e727e6198a198927e527e427c327e327e227c01982182227e127e027df27de27dd27dc27db27da27d927d80e3a27d727d627d527b327d427d327b027d027cf27ce27cd27cc27cb0e9719630e940e7d196219380e9227ca27c927c827c727c617e6163217e417e217e115ef27c327c227c127c0195627bd27bc27bb27ba27b927b327b227b127b027ac27ab193d193c27aa27a9053d27a827a727a627a527a427a327a227a127a016c916c7279f279e1638279d279c279b279a27992798279727962795279427930e48279227912790278f278e278d278c),
  (10,64,0x1a1216a60b89284c1a111a10284b284a1a0e1a0d1a0c16a61a0b2849284828472846277f0f2c1a061a0519e3284528441a0116391a0019a419ff14e028412840283f283e283d283c19f919f8283b283a0a1228392838283728362752283527502833283228312830282e282d282c282b282925f528282827282625fb0a71282519e819e7282428230f09282228212820281f281e281d281c281b281a19d417802819272e19d228182817279b2816273d2815272728142813281228112810280f0e48280e280d280c280b280a280928082806280528042803280224440e3b19b50e3b0e9f19b419850e3b280127d2280027d027ff19b016c519af19ae19ad1686),
  (10,64,0x289a2899289827de2897289628952894289328920f3d28912890288f288e288d288c288b2889288828872886288525441a5d28842883288206550ed0198a1a581a571a3d0e3b28812880287f287e287d287c26cb17911a52287b287a1a4f1a3d287928780e3b1a4b1a4a1a37287728762875284d1a4417881a431a421a41159818301a402874287328712870286f286e286d26500cf3286c17911a3b286b286a284128692868283e1a331a32286727752866286528642863286228610e3a2860285f285e282e285d285c282b285a285928582857285624c706220f4317411a1b0c6528552854285328522851285027f11a171a10284e284d064f0c1517f21a13),
  (10,64,0x1af31af228f828e21aef28f728f628f528f428f328f228db28f028ef28ee25fb28ec24d328eb246428e9245a28e825e828e724441ad5253528e6245528e5249128e4243d1acf1ace28e328e20fb228e128e028df28de28dd28dc28db28da28d91abb1aba28d828d71ab528d628d528d428d328d228d128d025d3280528cf28ce28cd24440a8f28cc25cc267128cb24b828c928c828c728c60ecf1aa11aa01a8528c528c41a9d1a9c1a9b1a9a1a9916491a9828c328c228c128be28bd28bc28bb00b628b828b728b628b527f328b028af28ae28ad28a928a81a891a8428a728a6062228a528a428a328a228a128a0289f289e289d17411a7a289c27be17f3289b),
  (10,64,0x1b951b94295a29591b901b8f1b8e1b8d29582957295628fb294f294e1b81294d294c294b1b771b761b751b74294829401b711b701b6f1b6e2944276b2943264b294224c71b64259b294125991b5a1b591b581b57293e293d1b521b511b501b4f293929382937291e1b4529362935293429332932293128fb292f250b292e262c292b2508292a24d9292829272926261d2925248e1b2e292429232922292124fc29202464291f291e053d291d291c291b291a24f7291928fb29182917291629151b1829142913291229112910290f28db290e290d290c24f0290b248e0532290a29092908290724e9290529041b0729032902290128fe28fd28fc28fb28fa28f9),
  (10,64,0x1c001c211c201c1f1c1c29bb29ba27e61c101c0f1c0e1c0d29b729b61c081b5d1c0029b029af29ae29ad29ac29ab294929a829a729a625a41bf629a529a4292c065529a329a229a129a025c0299f29891bf0299e299d291b299c299b299a2999299825ba299725740682299629952994299325b32991290d1be52990298f2908298c298b298a2989298828ff29872986298325a0292a25461bd12982298127ab1bcd1bcc2980297f053d297e297d297c297b297a29792978297729761bba1bb929752974297328df2972297126862970296f296e296d25320c90296c267f296b296a2587296529642963266c296224f91ba129612960295f295e2666295d24d9),
  (10,64,0x2a1c2a1b2a1a262c0599292d2a19290a2a182a172a162a152a142a002a132a122a11291e1c78299e2a10291b2a0f29572a0e28fb2a0d2a0c2a0b26182a0a2a092a082a072a06248e2a032a022a012a0029ff29fe1c681c6729fd29fc1085260429fb260329fa293229f928fb29f729f629f529f429f229f129f025ff29ee25f529ed29ec29eb25fb102325f129ea25f01c571c5629e929e8107029e729e629e529e429e329e229e129e029df1c421b8a29de28e21c4029dd29dc28df29db291029da28db29d929d829d729d629d525e20c9029d429d329d229d126361c341c331b901b9629cf29ce29cd294929c5295529c429c329c229c11c2829c029bf2952),
  (10,64,0x6862a7b2a7a2a202a792a782a7726cb2a762a752a742a5e1a892a732a132a722a7129ce2a632a702a6f26c92a6e2a6d2a6b2a6a2a692a682a6726c31cd92a662a652a642a612a602a5f2a5e2a5d2a042a5c29ac2a592a582a1f26a610bd29f32a5728a81a891ccc2a562a5506222a542a532a522a512a502a4f2a4e2a4d2a4c1cc21c302a4b2a4a2a492a482a47299b2a462a452a442a432a42269410b12a412a402a3f2a3e26dc1a891c112a3b295c1a891c331cad1b962a3a2a392a3829492a352a342a3324f91c9d1c9c1c9b1c9a2a3029401c981c971c961b5d2a2a2a292a282a27054926d129ff291d2a262a252a2429492a222a212a1f26612a1d2620),
  (10,64,0x2ad42ac71bf01bf21d4e1b231bf02ad32ad22ad12ad02acf2ace2abc06821beb10f60e251d4818a706822a202a0a2a642acd277b1be61b0d2aca2ac92ac82ac72ac62ac51b421d3c2ac42ac31d392ac22ac12ac02abf2abe2abd2abc2aba2ab92ab82ab72ab4276f2ab3274a2ab128f12ab028271d2527682aaf27471d231d222aae2aad10d92aac2aab2aaa2aa92aa82aa72aa62aa52aa41d0f1b8a2aa32aa21d0c2aa12aa02a9f2a9e2a9d2a9c2a9b28142a9a2a992a982a9727220e482a96280d2a952a9427581c821cfd1a891cfc2a912a901cf91c132a892a882a872a862a8525a31ced2a842a832a8200012a632a2a2a812a612a802a7f2a7e2a7d2a7c),
  (10,64,0x2a6e2b2c2b2b27ff1cd91beb2b292b282b272b262b252b242b232b222b1f27ed2adb27cd2b1e2b1d1c341d9d2b1c2b1b06552b1a2b192b182b172b162b152b142b132b121c321c302b112b102b0f2b0e2b0d2b0c28972b0b2b0a2b092b0827b60f3d2b0728902b062b0527d41c001d8519991a581d841a3d19992b032b022b012b00287d1d7f1b972afe2afd2afc2adf1c2a1b8719991d792af72af62af12af02aef286e2aee26501d6d27e81d681c9a2aeb2aea1c001d5f1d5e1c2219992ae42ac62ae32ae22ae12ae02adf024c0e3a1d5719a02adc278a2adb27881d541b3a1d531a131c8316a61d532ada2ad927831d521d5106552ad82ad72ad62ad52781),
  (10,64,0x6551cdd1dff1a102b842b831dfd1dc61dfc16a62b802b7f2b7e2b7d2a2a2b7c1b4b1df82b7b2b7a0b932b792b7828b62b772ae12b762adf2b292b742b732b722b702b6f2b6e284d2a7a29f82b6d2b6c2b6b2b6a0ad3286c1c821dea2b692b680f6a2b672b662b652b642b632b622b612b602b5f1ddc1caa2b5e2ac31dda2b5d2b5c2b0e2b5b2acf2b5a2abc2b592b582b572b562b5528300f3d2b542b532b522b51285d2b4f2b4e2b4d2b4c2b4b25fb1c3418251cf11dca19af18331c342b482b472afb2b462b452b292b432b422b411da82b3f2b3e2b3d1c341cfc2b3a2b392b382b372b3027d02b2f2b2e2b2d2add06551a7e0ecf0e9f1db0196d065529d0),
  (10,64,0x2bca246c2bc9247b114d2bc82bc724832bc62bc52bc42bc32bc2246f1e362bc12bc000002bbf24732bbe08a12bbd246f09402bbc2bbb246c2bba00002bb72bb62bb52bb41e2a14a12bb3242e1e282bb22bb12bb02bae2bad2bac242e2baa2ba92ba800001e1f000008e400001e1e14712ba7242e02f12ba62ba52437146100001e1914491c821e182ba22ba12ba02b411cf11e161a431a3d1c821e142b9c2af62b942b932b922b912b902650000106551ba81ce6000128c02a2a2ad82b802b8f2b8e2b411c001e062b8c2b8b0686064f19991a561e051a1b024c2ade1c821e042a762b8a2b892b7d1a891c311e021c221a892b882b872ad62b862afd2b852adf),
  (10,64,0x1e8a2c082c072c062c0524ee117d0a49117c15872c0424891e8415812c0324e21e831e821e8115742c0224e62c01247d2c0024e20a342bff2bfe24df2bfd24762bfb2bfa2bf92bf82bf72bf61e7b2bf52bf4000024c624661e7615521e751e742bf324bd1e711e701e6f15462bf22bf12bf024bd24b924532bee2bed2bec2beb2bea24b01e5f2be92be82bb01e5d1e5c2be724bd09dc1e5908bc15242be6243f2be5243d1e5614621e551e542be424b01e5208a32be324b42be22be12be024b009b32bdf2bde24372baa24291e4b00001e4a00002bdd2bdc2bdb247b1e472bda2bd92bd82bd72bd62bd5247b2bd32bd22bd02bcf2bce2bcd2bcc246f1e3c2bcb),
  (10,64,0x2c732c72259625481ef01eef2588253a1ee81ee72c6d258c01461ee42c6c252d2c6b252b1ee016621edf1ede2c6a257f1edb1eda2c692c682c672c662c652c6409be2c632c622c612c6025182c5f25162c5d2c5c2c5b2c5a2c592c582c532c5203c72c4e2c4d2c4c2c4b2c4a2c492c482c472c462c452c4409432c432c422c412c402c3f2c3d2c3c2c3b2c3a2c392c382c352c341eb62c322c312c302c2b2c2a15ea15e82c26251d032a2c252c242c232c222c212c2025162c1f2c1e15d715d52c1d250f2c1c2c1b2c1a2c192c182c172c16000008ad2c152c142c13145214492c1100001e9300002c1024a22c0f24ee24ea249d2c0d2c0c2c0b2c0a2c0924e2),
  (10,64,0x2cc22cc12cc02cbf09be2cbe24bb2cbd2cbc25c92cbb25c725fe2cba25fc248e11f22cb92cb82cb72cb6260c2cb42cb3097e2bd42cb22cb125e3260c2cb02caf2cae248725d8247b1f2724852cad248324802cac2cab2caa24792ca92ca82ca72ca62ca51f1e14ac2ca424440bdb2ca32ca22ca12ca0245c2c9f2c9e2c9d25ce2c9c2c9b2c992c9808ed2c972c962c861f1416f52c9525ce0bc32c942c932c922c912c902c8f25c72c8e243b1f0814692c8d242e1f0624392c8c243524332c8b2c8a2c892c882c8408ad2c87242c2c862c852c842c830000019704a72c8225642c812c802c7f255c2c7e2c7d0a372c7c2c7b2c7a2c7925552c772c762c752c74),
  (10,64,0x2d0e2d0d2d0c2d0b0a712d0a258a2d092d08267c2d07267a2d022d01255f2d002cff2cfe25582cfd2cfa2cf905fb2cf72cf625402cf12cf017c417c22ced268105df2cec2ceb2cea2ce92ce82ce7267a2ce62529171015e02ce525271f5e25262ce4252325222ce32ce22ce12ce02cdf0a8f2cde251b2cdd2cdc2cdb2cda2cd92cd72cd60a6b2cd52cd42cd32646265a0c00177a1f51158c264124ee1f5015921f4f158724f32cd22cd12cd024ec2ccf06330a071f4915672cce24c712050a020c3509b12ccc2ccb09f42cca2cc92cc81f471f462cc7263b09dd1f4309b5174a2cc625dd2cc525db1f3f152f1f3e15362cc424bd1f3c15321f3b152424c22cc3),
  (10,64,0x2d542d5314f614f4186c186a14ef14771fc62d521860185e12662d512d502d4f2d4e2d4d14dd14d014da147714d92d4c2d4b2d4a125b189b0d240d191841183f0da22d492d482d472d462d4514c814c614c514c414c214562d422d412d402d3f1fb618832d3e27081fb42d3d2d3c2d3b2d3a2d392d372d36245726fb2d332d322d302d2f1fa22be92d2e24471fa018582d2d2d2c0d432d2b2d2a2d292d282d272d262d252d242d232d222d2114662d202d1f24372d1e2d1d2d1c2d1b2d1a2d192bac000002ff2d182d162d172d16000024280000064404711f8b1f8a2d1326e100831f872d12268f2d11268d1f841675176e167d2d1025921f82167825912d0f),
  (10,64,0x2da22da12da02d9f162a162816271625162315cc2d9c2d9b20102d992d982d972d922d912d8e2d8d03c72d8c2d8b2d8a2d892d882d872d862d852d842d832d8215dc2d812d802d7f2d7e2d7d2d7c2d7b2d7a2d790d1d2d782d772d762d752d742d732d7215b418da15ae15ac18e418e215a7154018dc18da2d71274215941540128b1feb0df60d7318ce18cc0e202d702d6f2d6e2d542738158315811580157e157c15281fe81fe72d6d276224d72d6c24d5275c2d6a2d691fdf1fde2d682d672d42270e2d66270c2d652d642d632d622d612d602d5f2d5e0d672d5d2d5c2d5b2d3326f62d5a26f4150e14ff150b14e01fcd2d592d582d57014a0d6d14fd185e),
  (10,64,0x19e519e32deb2dea172d1639172a14e0172927412de9273f0daa1a0319c819c6273b2de82de52de42de32de22050188d2de1272e09dd2de02ddf2dde2ddd27292ddb2dda25f2280f2dd82dd709be2dd5204819dd2dd42dd30f032dd22dd12dd02dcf2dce2dcd2dcc2dcb270a2dca270816eb27072dc927052dc827032dc7270127002dc62dc52dc42dc32dc20d1d2dc126f92dc02dbf2dbe2dbd2c1b12d6202a0eb10e7d197819760e212dbc2dbb2dba2da527c616bd16bb16ba16b816b6166e2db62db52d9c27a42db427a22db32db22db12db02daf2dae2dad2dac0dce2dab2daa2da92d92278e2da8278c2da52da412b620140e520e50191f191d0da62da3),
  (10,64,0x209a24472e30242720981ac42e2f28d708d92e2e244228d42e2d2e2c2e2b28d02e2a2e29208d08a72e28250f08c02e272ba52e262e2500000e97208a1a6e1a6c27c92e232e202e1f00832e1d2e1c27b92e182e172e152e1406142e132e122e112e102e0f2e0e2e0d2e0c27a02e0b279e17b8279d2e0a279927982e092e082e072e062e050e482e0427912e032e022e012e002dff05b70b871a391a37178615980e28206e1a2a1a28277d2dfe15b518f52dfd2775206b206a2dfc2dfb2de5281e2dfa281c2df9276227612df82df72df62df52df40dce2df3275a2df22dd8280a2df1280804ab0c15174016a612f82df02def2dee173919e3053c098e0a372dec),
  (10,64,0x2e782e7721032102210121002e742e7320fc2e722e712e7020f620f520f420f32e6f293d20f020ef20ee20ed2e6e24cf2e6d24cd2e6c24bd20e724cb2e6b24c920e120e020df20de2e6a2e6920d909cd20d820d72e682e672e66291520d32e652e642e632e6224a22e61248e2e5f249d2e5d2e5c2e5b24972e5a247b20ca2e592e582e572e56291503c72e552e5429122e532e522e512e5020c22e4f2e4e2e4d2e4c290403aa2e4b2e4a29012e482c3c20bc2e472e46246c2e442e432e4228db2e412e4020af1ae62e3f28d720ac2e3e2e3d2e3c2e3b2e3a2e3928d02e3824582e3724442e3624532e35243d2e34244f2e33244d2e32242e209c244b2e312449),
  (10,64,0x29de29151c7729142ec12912290e2ec029092ebf2ebe2ebd2ebc29e12ebb25fd21601af22eba28e2092425fa2eb925f82eb828f32eb728db2eb625f32eb525e22eb425ee2eb325db2eb225ea0fbc25e62eb125e421561c4b2eb02eaf0bca2eae25e02ead2eac2eab2eaa2ea92ea828d921451aba2ea728d7214328d62ea628d42ea528d22ea428d0213c213b21362135213421332e9f2e9e292b25702e9b2e9a2e992e9805322e972e962e952e922e9128fc29782e902e8f28ec253a28eb252b1bc31bc12e8e2e8d03c72e8c25302e8b2e8a2e892e882e872e862e851bb21bb02e842e832e822e812e7f2e7e2e7d25022e7c24ee210d2e7b2e7a2e7921072106),
  (10,64,0x1d342f002eff2efe2efd2efc2efb2a9b2efa272428ee27222ef9271e2ef8271c2ef727181d2427172ef6271521b41d172ef52ef40d4e2ef327112ef22ef12ef02eef2eee2eed2eec2eeb2eea1ab52ee92ee82ee72ee62ee52ee42ee321991c0f21981c0d2ee129b62ee02edf299a2ede29952edd2edc2edb2a012a4e2eda298629f2269b29f0268d1cc91cc72ed92ed806142ed726922ed62ed52ed42ed32ed22ed129761cbb1bb92ed029742ecf2971217d1b942a3029591cad1b8f217c1b8d21721b5921711b572eca293d216f1b51216e1b4f29ff2ec929fd291e050d26a32ebb2e552ec826182ec62cb407ab2e602ec52e4b29e92ec42ec32ec22a102917),
  (10,64,0x2f3f282d2f3e282b0b4f282521fe1de52f3d2f3c0f092f3b28212f3a2f392f382f372f362f352aa42f342aa21c402aa12f332a9f2f322a9d2f312a9b2f2f2f2e2adc27cf2f2a2f292ac82b142f282f272ab427b22ab327b02f262f25053d2f2427a72f232f222f212f202f1f2f1e2f1d2f1c2f1b2f1a2f191ba71ba51d6f190e1ba215981b921b5f1b831b8221d721d62f182aea2f1727692f152f141b4a1b481b461b231b422f132f122f11018a0dd51b3818a72f0f274c1b341b321d2618ae1b2f14e01d262f0e1d201d1e053d2f0d2f0c2ad11b1e1b1c1b1a1aca1b182f0b2f0a2f0905321b0d1b091b082f062f052f042aa62f032f0221c21d322f012aa2),
  (10,64,0x2f100002f6b2bd62f6a24e22bfd2bd22f682bfa2f672f662f652bf6221d2bcb2f6400002f6324e200f611772f622bc5221b00002be42bf6221a00002f612bfa2f6008a12f5f2bf611742f5e2f4f00002be62bb603121e25221122182f5d24b01e2808a32f5c2f5b2f5a24b0221322122f5924b02f582f572f56246f2f5400002f5308e92f52246f2f5000002ba7246f02f12f4f1cae1b972f4c2aea0549064f1b471c22003228b82f452f0d1c8a1a100557053c018a2f101ded1deb2f4b2f4a1c781bf21c791b231c782ad32f492ad106821c722f482f472f462b612f45283c20d61d3c2f442ac3092628392f4328372f422abe2f412abc2f40283229f52830),
  (10,64,0x13a82fb12faa2fb02faf2caa2fad2fac11502f512fab00002c952caa2faa2fa92fa82bc32c8d246f02f12bc12bbf2fa72fa62c842bbb00002fa52fa42fa32fa2223e14a12fa1242e2f9f2f9e2f9d2c842f502f9c1f0e1f0c2f9b2c8402f12e270146043b2f9a2c4a2f992f982f972c462f962f950a342f942f932f922f912c3f2f8f00002f8e2f8d2f8c00002c6c2c342234220e2c602c2a2230222f2f872c6400f6222d2f6f2c212f862516222b0000222a22292f5d2c582f852f842f832f822214000009b32f812f802f6c1e2114492f7c08e9032a2f792f782f772f762f75139c2c3c0a9208e41e99000009402f742f73246c2f6f00001e2100001ea61ea4),
  (10,64,0x2c692ff32ff22ff12ff02fef09be2fee2c622fed2fec2cdb2feb2cd92fe62fe52c492fe42fe31f562c422fe22fdf2fde05f72fdc2fdb2c302fd62fd51f651f632fd22cdf05db2fd12fd02fcf225b2fce1e192cd92fcd2c1e1f1d15d52fcc250f2c1a2fcb2fca2256202b000008ad2fc92c1424242fc72fc611822fc52fc42fc32cc72cd011ec1f4a225415812cc424e222531e82225215742c022fc22fc12fc02bfe2fbf063109b1224e1e742fbe24bd13ad0d7a11fe08a32fbc2fb611672fbb2fba2e26224c224b2fb92cbf1140224908bc1f2e2fb82c902fb725c72248146222471e542be32fb62fb52fb409b32fb32bde2e262f502c842ca62fb22ca4247b),
  (10,64,0xfd229b0df20d191fd41f971287302230213020300f2d451e7c0000151a15181516144f22992298301f2d642bf2301e2bf02d5e301c301b22922291301a301930052d27301824b0301730162f5c30152f5a000000ce30142f4f2ffa14af14f414aa1477228c30133012301100fd0d631498183f300f2f4f148c14e81fa41864148514561f9e183f13c2300e300d300c300b300a1e3814c6146714561e3630092d1f000002ff1fbf02ff00001836000002ff30082d16246c3005300430033002228114a130012d211e2830002ffe2ffd2f59000002f12ffb082a044f227b227a2ff72d0b006322772ff62ce82ff5267a227416621f481ede2ff4257f22721eda),
  (10,64,0x2dcd306e05db306d306c306b306a306930682d2330672d211f062d202c8c2d1d2d1c3066306530642f9d000002ff306313f222c70ead0e50201c201a0e20306230613060304b2d9f1ef71ef51661165f165d165b305c305b30422d88305a2d86305930583057305630553054305330520d6730513050304f30382d74304e2d72304b304a13d922b30e4d0e491ff41ff20da2304930483047304630451ebc1b0215be15bc15ba00003042304122af303f303e303d3038303730343033032a3032303130301ea6302f302e302d302c2c58302b302a30293028302730263025000002ff3024155c18cc15541e8d1fe21fe0154d15281fdc18cc30232d4d15341528),
  (10,64,0x30ac30ab05df30aa30a930a830a730a630a530a430a32d8430a22d821f5e2d8130a12d7f2d7e30a0309f309e309d15d50d1d309c2d77309b309a30993098000004a70a2e20681a28175a1540128b22ec2060205e2d6f30971e921fe73096276222e922e830953094307e2dce30932dcc30922d642d6330913090308f308e308d0d67308c2d5c308b30712dbe308a2c1b05fd098e171014e013f9308930883087170719c603c5093a0a343085204619c6308430831f2814d016ec14771f272d4c30822d4a125b2054203519bb2d483081307e307d307c307b22d41883307a2708114030793078307730762d39307430732c9d2dc23071307009b32fbb2041203f),
  (10,64,0x30ee2f751e21242430ed30ec2113000030eb250f2c1c000030e930e830e72c0a30e624e2233030e530e430e3232b040c30e230e12328040c03120000232730de086f23242323232230dd2e6923200d7a231f20d730dc2bed30db2beb30da24b0231d2be930d92bb0116108a3231a08a730d82c58115f08a330d730d630d52e50231630d430d32e4d30d22bd630d1247b30cf2bd230cd2c3c209d2bcd30cc246f23102f5530cb246c30ca2e50032a30c930c82e4d30c720bd30c62c3803132f4f30c52c3c30c330c230c130c0230708a330bf250f30be2bad30bd242e230508a730bc250f12b62303207620742da230ba30b730b6006330b430b32d9730af30ae),
  (10,64,0x31272e69236d09cd236c20d72ebb31262eba2915035a2cf7311830c93125260c31232fad078230d0312230082eb031213120311f2ec12e522ea72e5021692e4f311e2e4d2e4c311d2e4a311c311b311a31192ea931182ca523611ae6311728d711422ca331162ca131152e3a311428d031132c9e311225ce31112c9b311025c7310f2c980fba2c97310e2c86235c214c310d310c0bc3310b2c932ca1310a2bc52ba52c8631092e29235608a730c6250f0baf2e273108000023532352234d234c234b234a310331022e5f2c5230ff30fe30fd30fc03aa30fb30fa30f930f630f52e422e8730f430f32e362c2a2e352516211f211d30f230f1032a30f02c2430ef),
  (10,64,0x1ad91b2a21b6186a1ad6147721b6316121b21d1303c73160315f2f091b141b121ab81ab620c2315e315d315c03aa1b081b041b023159315831572eee3156315523a821ba31542eea21bc3153315231513150314f314e2ee3314d2d362e3726fb314c2d32314b26f4314a2d2f21b52be923a221aa314931480d4331472d2a31463145300a3144314331422c5808c03141314000002395213523942133313e2e9e313d313c2e99313b2e96313a313931382ebc2ed231372e8f2eb42cf02eb3267a218821863136313505df31342ceb3133313231313130312f312e2e8521801bb0312d2e83312c2e81237b21062eca2e77217c2102237a2100237020e0236f20de),
  (10,64,0x21fc1de1319e319d1c771b1c1c411aca1c772f0b319c2f0905321c6f319b319a31992f3631982de223191d3231972aa211432de031962dde31952efc31942a9b31932dda2eb5280f31922dd73191280809ee2dd523dc21f43190318f0f03318e2dd1318d318c318b318a318931882eec31872eea21432ee931862ee731852ee531842ee3318231812f0f2da4317d317c2f042f1f317b317a2ef92d912ef8278c3179317803c731772d8b3176317531743173317231713170316f316e316d316c1b68210f21d518e21b6515401b551b5320fe20fd23bb23ba316b2f14316a2d69316831671af61b401af01aca21c231663165316401240d6d1adf185e31622d53),
  (10,64,0x31bc3045223700001ecb1eca1ec8000031c230521e1d302f31c1000031c031bf00ce31be31bc000002ff1b0202ff31bb1e1d00001e6a1f971e660000229322181e60144f228f1f9731b7300a1461144f00ce31a52f5c2f591e2c14e8145f145602f131b6035300ce23f023ef31b32fef003823ee223c2fce224d22292f85000031b208e409b331b12f80000031ad31ac139c1e342f730000223c0000225b1ea431a62bfa11742f5131a500002fb92fc02fa331a42fa1246f31a32c8400f6040c31a22f7500ce000011b308e4117400002211000031a12bf62f592bf61c991b5f319f2f1404a1053c1c661b2300282e1d319831601c5d19e303f503c501243163),
  (10,64,0x31a200002305000031f20000033b2f6631f12bf623a32f5531f0000030d80000031008a331ef20bd1e34246f30bc2c3813d923fe1f1815d5304831ed31ea31e9003831e731e6303d31e2000031e015d505db31df02f12030225b31de31dd302d31dc2c5830291e3431db1ea402ff31da043b0a1e22e6205e1f3d152800fd23fa22df2229302131d92221229831d82d6423f023f831d731d631cc3069301731c931d531d400ce31d305d4093a1f1d1477003831d231d131d01f1819bb031c089d203d19bb306c31cf224114c61f07145602f1300902ff203031cc31b6306c31cb1e1d14a12f5d2d2131c831c700fd20fd12c10e491e6a22b9128731c631bd31c5),
  (10,64,0x20b11b1220ad1ab623a831e70310315c00db0d6320a2183f32122f4f209e1b0223a318641b02145623a020bd032a300e300d315c031320bd208b0000031331b60310321030be2ffd30bd00002413234c2412234a320e3102320d320c30fd320b30fa320a320932083119312f230730f331112fd531102cd9238423833207320605db2f792fd031aa02f12f75320530ec237e00003204250f0631040c312730e1237a040c13aa08a3240408a73118320031172e5003402fdc31ff2caa31fd0000033b2f4f31bb0000310d31fc2fa32f4f311e20bd30c51e3431502fa030be2f9e1e342c8402f108a7240100ce13a000000313000030cf08e931f631f502ff2c3c),
  (10,64,0x32120000231e000014bd144f031020bd1e34000002ff1e34040c000002f1089d21701b53322b316705d503c5215f1aca001230b43227300e215919c60366031c00db302123da21f0322a322921691b1221441ab62169315e306c315c03aa2166322831ce3227307b23ff21ba32262eea113d30793225307731422ee33224307331122dc23212307032232c1b089f2fbb238423d3318a322205db3221306c31cd318a300a322031430baf3141321e321d3162304a317b321931573172314c3037314b2d7223a03218032a3217303120bd230531bb32163215208b2c58302b000020eb233223b91fe020e8152820dc20da00e224193214316730be301b31082c58),
  (10,8,0x236e20da02f3031c23071ab6235f19bb030a0000306c31b602f120bd30be31c7),
  (11,64,0x32a432a332a232a132a0329f24d1329e329d329c329b329a32993298329732963295329415393293329232913290328f328d328c328b328a3289328824b6328732863285328432833280327f327e327d327c327b24a0249f327a3279249b32783277327632753274327332723270326f326e325b326b326a326932543267326632653264326332502475326232613260325f325e325d324924692468325c325b14b1325a3259325832573256325532543253325224562455325132502451324f324e324d324c324b324a3249324832473246324532443243146e324232413240323f323e323d323c323a32393238323732363235242632343233000032323231),
  (11,64,0x330533043303330233013300257525742573257232ff32fe256e256d256c256b32fd32fc32fb32fa32f932e932f832f732f6327d32f432f332f232f132f032e4255432ef32ee32ed32ec32eb254b254a32ea32e9161325451611254432e832e732e6327d253e2532253d253c32e532e4253825372536252732e332e232e132e032df32de32dd32dc15e532db32da32d932d832d732d6325432d432d332d232d132d032cf251532ce32cd32cc32cb32ca32c932c832c732c6250632c532c432c332c232c132c032bf32bd32bc32bb32a832b832b732b6327d32b432b332b232b132b0329f24e832af32ae32ad32ac32ab32aa327232a932a8156b32a732a632a5),
  (11,64,0x33753374337333722621336f336e336d336c336b336633653364335526093360335f335e26042603335d335c0be3335b335a335933583357335633553354335325f125f03352335125ec3350334f334e334d334c334b334a334933483347334616f1334533443343334233413340333f333d333c333b333a3339333825c6333733363335333433333332332133313330332f3300332d332c332b332a3329331d25b233283327332633253324332332bf3322332116a516a416a325a33320331f25a22597331e331d259e259d259c2592331c331b331a33193318331733163315168033143313331233113310330e330d330c330b330a33092585330833073306),
  (11,64,0x33e733e626da33e533e433e333e233e133e033df33de33dd26c626c526c426c333db33da33d833d733d6337226b433d233d133d033cf33ce26ab26aa33cd33cc04c526a517d526a433cb33ca33c93372269f2694269e269d33c833c7269926982697254433c633c533c433c333c233c133c033bf17bf33be33bd33bc33bb33ba33b9335533b733b633b533b433b333b2267933b133b033af33ae33ad267033ac33ab33aa33a933a833a733a633a0339f339e337226563399339833970c5433963395339433933392264f33913390338f338e338d338c338b338a338933883387175f338633853384338333823380337f337e337d337c337b2634337a33793378),
  (11,64,0x276d34513450338f344f331b344e344d344c344b344a3449344734463445344434433442343f343e343d343c343b343a274f274e3439343818b1343734363435343432fc343332bf34313430342f341f342c342b342a3418342834273426342534243414171d342334223421273727363420341f1891341e341d341c341b341a34193418341734162721272034153414271b34133412334e341132e234103272340f340e340d340c340b340a16f134093408340734063405340434033401340033ff33fe33fd33fc06550d0e179826f333fb33fa26f226f126f025a333f933f833f733f633f533f433f333f2182533f133f033ef33ee33ed33eb33ea33e933e8),
  (11,64,0x190f27f534ab34aa27f027ef34a934a827eb27ea27e925a334a734a634a534a434a334a234a134a0349f343c349d349c349b349a349934980ea0196d27d227d1349734961968164b19671649346934953493349234913490348f348517e8348e348d348c27c527c4348b348a165427bf18af27be348934883487343c27b727b627b527b43486348527af27ae27ad2544344f34843483348234813480347f347e17bf347d347c347b347a3479347834183476347534743473347234713470346f346e346d1912346c346b346a34693468346733a6346534583463343c34613460345f345e345d34521777345c345b345a34593458345734563455345434533452),
  (11,64,0x35293528288a352735263525352435230e3b352235213520351f351e351d351c351834f51a453513351235113510350f2872350e350d350c350b33f8350a35093508350735063505350335023501350034ff34fe285b34fd34fc34fb34f834f734f634f50b8934f234f134f034ef33da34ea34e934e834d91a0234e434e334e22843284234e134e00f1c34df34de34dd34dc34db34da34d934d834d7278a282f34d634d5282a34d434d334d234d133c534d034cf34ce34cd34cc34cb19d934ca34c934c834c734c634c534c434c234c134c034bf34be34bd280734bc34bb34ba34b834b734b634b534b434a819b134b334b234b134b034af34ae33a634ad34ac),
  (11,64,0x3590358f2929358e358d358c358b358a3589358835863585358435833580357f357e357d357b357a35793578357732792906357635753574290028ff357335721af835713570356f356e356d356c356b356a356928ed27ab3568356728ea3566356535643563356235613560355f355e355d355c355b355a1ac0355935583557355635553554355335513550354f354e354d32500e3b0cdd1aa21a91351f354b1a9e3547354635453544354328c028bf35423541025828ba17f228b93540353f353e34f528b328b227d028b1353d353c28ac28ab28aa26a4350b353b353a353935383537353635351a7e35343533353235313530352f34d9352d352c352b352a),
  (11,64,0x35e235e135e035df35de35dd35dc35db35da35ab35d835d735d635d535d432fe299235d335d235d1298e298d35d035cf359635ce35cd35932985298435cc35cb35ca35c935c835c735c635c535c435c31bbf35c235c135c0358035bf35be357d35bc35bb35ba35b935b832e429692968296726cb296635b735b635b535b435b335b235b105b71b96295b294935ae35ad35ac35ab295424f929532952295124d9295035aa35a935a8294a29491b7835a735a635a535a435a329472650294624d9294535a235a135a0359f359e1b6129401b5e1b5d293f28fb1b5b359d359c359b359a3599293c24c7293b26d2293a2464359635953594359335923591292d292c),
  (11,64,0x2a312a001c9e363e363d363c363b363a2a2e26452a2d2a2c2a2b25ff36373636363536342a1e36313630362f362e362d36273626362536243620361f2a052a04361e361d1089361c361b361a36193618361736163615361429f328a83613361229ef36113610360f360e360d360c360b360a3609360836071c46360636053604360336023601360035fe35fd35fc35fb35fa335106551c3329d029bd35f935f835f735f629cb29ca29c929c829c725a429c635f535f435f335f235f129be29bd35f035ef29bc25a435ee35ed1c1729b91c141c1329b829891c1135ec35eb35ea35ae35e929b4259729b329b229b1254635e835e735e635e529aa29a935e435e3),
  (11,64,0x1d3e36a0369f369e369d369c369b369a369936982ab62ab5369736962ab236953694360f369335c93692358836913690368f368e368d368c1c46368b368a368936883687368636853683368236813680367f34141c342a931c341cfe2a922a5e1c34367e367d367c3644367b2a8e26eb2a8d2a8c2a8b26a62a8a367a367936783677367636753674367336723670366f366e366d366a3669366836412a6c366436633662366136602a632a62365f365e3637365d365c36342a5b2a5a365b365a365936583657365636553654365336521c3136513650364f3627364e364d3624364b364a36493648364733c736443643364236413640363f1ca42a321ca11ca0),
  (11,64,0x36f136f036ef34961a7e36ee27f92b2a36ed36ec36c136eb36ea36be2b212b2036e936e836c636e736e636e536e436e336e236e11c3136e036df36de36ad36dd36dc36aa36da36d936d836d736d634850e3b1d87278b2b04198a36d536d436d336d236d136d0366d2aff2af836ce36cd0ec4190428712afb2afa2788182536cc2af92af836cb36ca2af52af42af327882af236c936c836c736c635ed1d6c2aed2aec2ac736c536c42ae827712ae72ae62ae5274a36c136c036bf36be36bd36bc2ade2add36bb36ba165436b936b836b736b635e136b535b136b336b236b136b036ad36ac36ab36aa36a836a736a636a536a4343817bf36a32acc2acb36a236a1),
  (11,64,0x374e374d374c374b1cf12b9e2b9d2b7d374a37492b9a2b992b982b972b96284d2b9537483747374637433742374137400258373d373c373b373a366f3734373337323731372d372c2b822b81372b372a0e3b372937283727372637253724372337223721278b2b713720371f2872371e371d371c371b3658371a371937183717371637151de037143713371237113710370f370e370c370b370a3709370834d52b503707370637050ecf1dcb2a632b4a2b492b2e1c343704370337023701370036ff351c27f92b4436fe36fd2b402b2e36fc36fb1c342b3c2b3b2b2636fa36f936f836cd2b3527ef2b342b332b3227cd28c02b3136f736f636d236f536f336f2),
  (11,64,0x2c0e37b337b237b137b037af37ad37ac37ab329437a837a737a537a437a337a237a132882bfc37a0379f379e379d379c379b32941e77379a379937983797379637953794379332882bef379237913790378f378e378d378c378b378a378937881e5737873786378537840000378237813780377f377e323508a3377d377c000037793778377737762bd42493377532502bd137743773377237713770376e376d376c3243376937683766376537643763376232352bb900002bb8245e3761324314a73760375f375e375d375c2baf323c375b375a2bab24493759323514823758375700003756323137553754375337522ba42427146400003751000037500000),
  (11,64,0x331132b737f737f637f537f437f333092c7837f237f137f037ef33151ef216941ef1259237ee32a32c71258c37ed33092c702c6f2c6e257f37ec37eb37ea329637e937e81ee137e737e637e537e4328f37e237e137e037df37de37dd2c5e37dc37db37da32e8327f2c56255a2c552c5437d932e42c512c502c4f254e37d837d737d632dc32d8326a37d437d337d237d137d032cf2c3e37cf37ce37cd2c372c3637cc32dc160d2c331609252737cb325637ca32542c2e251d2c2d2c2c37c932cf2c292c282c27250f37c837c737c637c537c437c315da37c237c137c03769323e37bf323c37bd37bc37bb37ba37b900002c1237b837b7000037b637b537b4329f),
  (11,64,0x33bb33652cfc2cfb386633bf04bc2cf838653357386433552cf426812cf32cf2386333b22cef2cee386238613860385f385e385d15e5385c385b385a385933413858333f3856385538543853385238512cd83850384f384e384938480a09384438433842384138402ccd383f383e383d383c383b383a3839383838371539383638353834383338323830382f382e382d382c382b382838272cb5382538243823381e381d25fa25f8381933460916381838173816381538143813333f3812381125e625e4381033382c9a380f380e380d380c380b380a380938083807146e3806380538043803375238022427380037ff37fe37fd37fc37fb37fa32bc37f93315),
  (11,64,0x38c738c638c538c4341534422d6b329e38c3329c3411329a38c238c138c038bf329238be38bc38bb38ba38b938b838b738b438b338b238b12d562d5538b0341418ab38af38ae38ad38ac327438aa38a938a8340a38a538a438a238a138a0389f389e33fc14ca389d389c389b2d442d43389a340a18883899389838973896389538943403389338922d352d34389133fc2d31324f3890324d388f324b388e3249388d388c388b388a38893888146e388732413886388538843883242738813880387f387e387d387c05960b65387b33922d152d14387a387938783389387738761680387538743873387233823870386f386e386d386c386b33cb33742d042d03),
  (11,64,0x39123911390f390e390d390c390b390a39083907390639053904349816bf390339023901348b34a218e427e02db927d8348634982db8259d2db72592331a390038ff38fe331338fd38fb38fa38f938f838f738f60e7b19382da72da638f5348520151642194115ef38f338f238f138f038ef3471162c38ee38ed38ec2d9e2d9d38eb347e160e2d9a186c279e38ea341a38e934182d9527932d942d9338e834712d9025372d8f252732e138e738e638e538e438e315e538e232da38e138e0340538df340338dd38dc38db38da38d938d8343b38d7343934521fec38d638d538d4343432c138d2344b38cf38ce38cd38cc38cb3442158538ca38c938c83420344b),
  (11,64,0x397739762451397539743973397239713970396f396e396d396c396b396a39691ab339683967396639653964396300000e990b112e222e21395f353502142e1e395e34db395d34d92e1a289227cf2e19395c35282e16269833c4395b395a39593958395717bf395633bd3955395434c6395334c439513950394f394e394d394c0b89394b34ef33a839453944282a339134d1338d39433942394139403385393f393d393c393b393a39393938393539340dc939323931336b392c392b2de72de6392734cb0d8a39263925392439233922392134c43920391f274c2dd9391e34bd2dd63350391d334c391c391b391a39193918391716f139163344391539143913),
  (11,64,0x39c739c62e942e9339c539c43999356d39c3356b39c239c139c039bf39be39bd39bc39bb1b1639ba39b939b8398a355539b73553250b24f9250824d92e8039b639b539b439b339b204a71b8d24f728fb39af39ae24f024ee2e76294b24e924642e7539ad39ac39ab28fd28fb20f739aa39a939a839a739a624d624c724d3246424d139a539a439a339a239a120e4293d20e31b4f28dd28db20e239a0399f399e399d399c24bf24bd24bc24ba24b8243d39993998399739962e602922399535672e5e39943993399239913990398e398d326e355a398a3989398739862e493985398439832e4528f5398239811aed3980397f397e397d397c397b397a39793978),
  (11,64,0x26e326e126e026de26dc268d3a133a1239f936183a1136163a103a0f3a0e3a0d3a0c3a0b3a0a3a091bbf3a083a073a0639ef36023a0536003a023a0121772ecb2174217329e329e11b5b3a0039ff39fe39fd39fc263d263b263a2638263625db39f939f82ec739f639f539f439ef39ee39eb39ea0be339e939e839e739e639e539e439e339e239e139e039df25ec39de39dd39dc39db39da39d939d839d739d61ac039d539d439d339d239d139d039cf25c0298925ba25b82ea22ea125b32546298b298939ce35a325a02546213a2ea021381b5d297a2978213739cd39cc39cb39af3599258e258c258b25892587252b2e9d2e9c39ca35cb32fb39c932f935c3),
  (11,64,0x3a593a583a573a561bbf3a5535c13a543a3936873a5336850e3a1904278a278821d83a523a513a5036b635b327812ac70e2518da277b274a16803a4e2ac92ac73a4d3a4c27732771276f274a276d35a23a4b35a03693359e21d42f162aa82aa6359c3a4a275e275c275b27592758271c3a473a463a453a442f10292c3a433696160e3a423a413a403a3f358a3a3d3a3c342f368c3a393a3815e53a362f082f073a353a341d373a333a323a313a303a2f3a2e3a2d3a2c3a2b3a2a3a29271b35663a2835643a2735623a2635603a253a243a233a223a213a201ac03a1f35583a1e3a1d3a1c3a1b3a1a219d2ee2219a1ca02a502a4e1c113a193a183a173a02363a),
  (11,64,0x3aab3aaa3aa93aa83aa615743aa537883aa200003aa03a9f3a9e3a9d3a9c378822193a9b3a9a3a993a9800003a973a963a953a942f553a913a903a8f2f51246c3a8e32353a8c00002f4e2bb008a30000220b2f4d2b632b61363d3a8a286328612860285e285d282b3a873a8602143a843a83362d3a7e3a7d3a7b3a7a0f1c3a793a783a773a763a753a743a733a723a713a703a6f282a36113a6e360d3a6d3a6c3a6b3a6a3a693a681c463a6736053a663a653a643a633a620e9f198527ff27cd2b282b2627ed27cd1c172f302b162b1435eb3a6127da27d827d727d527d427b02f2d29a93a6036e82f2c2f2b3a5f3a5e3a47369c3a5d369a3a5c3a5b35c83a5a),
  (11,64,0x2ca32ca13ae23807090e3ae13ae03adf2fa039642baf24273ade3add2c972c863adc37fb08e900003adb3ada3ad939643ad837ac3ad737e837e437a73ad53ad43ad33ad23ad137dd2f903ad03acf3ace3acd37e822361eea2235257f3acc37962f8b2c643acb37dd2f8a2f892f882c583aca3ac93ac8378a3ac73ac6222c3ac53ac43ac33ac13ac03abf3abe3abd00003756000037cb37780ab42c442f7e2f7d3abc32cf2f7b2c3c2f7a2c383abb3aba3ab937c33ab73ab63ab53ab42f7200002f712f703ab337c31eb42f6e1e1f250f2f55375c2c83323c222200002f6d2c133ab20000209a00003ab100003ab02f6c1e3400003aaf3aae3aad32882f693aac),
  (11,64,0x300730063b4238881e703b413b403b3f3b3e2bb03b3d38802ffc246c3a9d387c08a337583ab13b3c3b3b2ffa04710b2c3b3a38402ff92ff83b393b383b3738393b363b351ee13b343b333b323b3138323b2f3b2e3b2d3b2c3b2b3b2a386538272fe82fe73859381d2fe12fe03b25385d037e2fdd3b2438143b23333f2fd92cdf2fd82fd73b2238512fd42fd33b213b203b1f3b1e3b1d3b1c15da3b1b3b1a3b193ae637522c1b24273b173b163b153b142fc83b133b123b113b0c3b0b0a023b073b063b053b043b032fbd3b023b013b003aff3afe3afd3afc3afb3afa1e573af93af837853af600003af53af43af337fb3af03aef2fae3aed3aec3aeb3ae60000),
  (11,64,0x3b90347122b41ec4200815cc3b8e3b8d3b8c3b8b3b8a38d81ebe3b893b883b87304430433b8638e31eb530401fa42d823b8538953b843403303b2d79303a30393b8338d830362c283035250f37c83b823b813b803b7f246c15da3b7e37c13b7d3b4938843b7c24273b7a3b793b78246c38b23b7738b03442229c3b763b753b7438ac37af3b7238bf3b6f3b6e3b6d3b6c3b6b38b71e7e3b6a3b693b68389a38bf3b673b663b653b64389138b7301d37923b633790388f378e3b623b613b60388837863b5f3b5d3b5c3b5b3b5a3b573b563b553b5430102e573b5333fc1e883b523b513b503aa937703b4e3b4d3b4c38883b493b483b463b453b443b4314bf0000),
  (11,64,0x3bef3bee3bed3bec15e53beb385b3bea3be939133be839113be63be53be43be33be23be10dc93be03931384e3bda3bd92dd6383f391d383d3bd83bd73bd63bd538353bd43bd23bd13bd03bcf3bce3bcd3bca3bc90dc53bc73bc638233bc13bc03080307f3bbc39170d823bbb3bba3bb93bb83bb73bb639113bb53bb42d5330723bb3390a306f380f3bb2380d3bb13bb03baf3bae3bad302a146e3bac38053bab3baa24373ba924273ba73ba63ba5387d387d37fb3ba33ba23ba13ba03b9f38f61ef93b9e3b9d3b9c38eb38fe1fe22db2305f2dac38e838f6305e2c6f305d257f37ec3b9b3b9a3b9937e63b983b963b953b943b933b923b9112ad191d304d304c),
  (11,64,0x3c2d3c2c3c0139643c2b000024a224ee249d246430ea3c2a3c293c283c273c26043b2100248928db3c233c22247d24e230e02e702476243d30df3ad03c21379c2e4328db23253c203c1f3c1e3c1d3c1c2bf124bd2453243d2bef3c1b3c1a3c193c183c17231b2e6909cd20d72e2c28d009cd3c163c153c143c1300002be124b02bdf2437242924273c103c0f3c0e3c0d30d02e573c0c397630ce3c0b3c0a3c093c083c073c053c04376c39693c01000030c42e3c3bff28d020aa3bfe3bfd3bfc2fa02e263bfb3bfa2ba924273bf93bf808a7000012b70ae430b930b83bf43957014a30b53bf339223bf234c430b12e052da430b03bf1394c30ad2cee38623bf0),
  (11,64,0x1b163c7a3c793c783c6139d13c7739cf3c743c7323753128237223712eab2ea920e23c723c713c703c6f3c6e2cc12cbf2cbe2cbd25c925c73c6b3c6a31243c683c673c663c613c603c5d3c5c09163c5b3c5a3c593c583c573c563c553c543c533c523c512c9a3c503c4f3c4e3c4d3c4c3c4b3c4a3c493c481ab33c473c463c453c4439643c43000025642978255c2c7d310631052555252b2e9129783c4239a6253a252b23513104234f1b4f2e892e87234e3c413c403c3f3c23399c2c662c642c632c6125182516310131003c3e39c137d83c3d37d639bb3c3b3c3a30f830f73c393c383c10397c3c37397a3c363c353c343c333c323c313c303c2f20c03c2e),
  (11,64,0x3a3f39b227422aa60d7318cc2738271c1ee13cbc2f052aa63cbb3cba2d6c275c271e271c2d6b39a53cb939a33a2739a123b831692ef02eee399f3cb82d602d5e2d5d2d5b26f626f43cb53cb43cb33cb2316329223cb13a291eb53cb03caf3cae3cad39903cab3caa38a83a203ca73ca615da3ca4315b315a3ca33ca221bf3ca13ca03c9f3c9e3c9d3c9c3c9b3c9a3c993c983c972d3139753c9639733c9539712447396f3c943c933c923c913c9000001ab33c8f39673c8e3c8d2e263c8c00002399313f239621732ed42ed221373c8b3c8a3c893c7439fc2d0d2d0b2d0a2d09267c267a3c853c843c6b39e53c8339e33c823c813c803c7f3c7e3c7d3c7c3c7b),
  (11,64,0x3d0115743d003ac63cfe3ac03cfd00003ab33ac600ce00003cfc000008e400003ab000003a903cfb23ea31a02f382f3639ff3cf82df62df42df32df2280a28083cf53cf4014a3cf23cf139f43cec3ceb3ce93ce80d8a3ce73ce63ce53ce43ce33ce23ce13ce03cdf3cde3cdd2dd639de3cdc39dc3cdb3cda3cd93cd83cd73cd61ac03cd539d43cd43cd33cd23cd13cd00e7d197627c627b02f292b1427b227b0213a31832f212f1f39cc3ccf2dae2dac2dab2da9278e278c31802e9c3cce3a5b317f317e3ccd3ccc3cb53a2f3ccb3a2d3cca3cc939c03cc83cc73cc63cc53cc41b163cc339b93cc23ca73a1c3cc13a1a0dd518da274c274a23bc3cc03cbf3cbe),
  (11,64,0x3d303b9122393d2f3d2e3d2d3b863b992293305831c430523b833b9131c32f892f592c583aca3d2c3d2b246c3d293ac03d28000000ce1ff231bd30f93d2738d823f21b021fa100003d25246c31ba31b93d24246c220e31b81e1f2c5831b62bb03037246c3b553d233b5338b7221f3d223d213d203d1e38883cff3ac03d1c3a9d3d1b3b5c3cfc3b3c3cff3b452f4f246c3d18000031b60000044f0b253d173b0331b531b43d163d153d143afc3d132cd9222c00003d123ac33d1000003d0f3d0e144900003b243aef31ae000031ab31aa3d0a3b1c034131a92f4f39642c83242723ec000008e924243d09000031a73d083d073d060d7a08a323eb00002f4f0000),
  (11,64,0x3abb3d723ab93c2f31f430ef3d7024242f4f2e263d6f00002bd624e22bd2243d31f33d6e3d6d3d6c3d6b3d6a040c00002bc528d03c22000008a12bf631a5000030c228d00d7a3d6808a32c582f5b24b008a72c5808e93d6613da0add31ec31eb3d613bec00fd31e83d603bb73d5f391131e415d5304a31e33d5e3be131e12fd33b213d5d3d5c3d5b3d5a000015da3d593b1a3d583d3c2437302a24273d563b163d5500000dc53d543bc63b113d4e3d4d306f3b023bb23b003d4c3d4b3d4a302a3af83b5f3d4800003d473a9d3d443d43117f3d413d073aeb3d3c000031ce31cd3d3a302a0d7a3d393d383d3731ca2e263d363ba63a9d37fb3d343d333d323d31),
  (11,64,0x30212e573daa3c97220e3da93da83da73d6b3c073da53da43b4c00003da1000031ce32110d7a3da03d9f3d9e2417320f241423713131312f234e3d9d3d9c3d9b3d883c6e2ff12fef2fee2fed2cdb2cd93d973d963d833c573d953c553d943d933d923d913d903d8f3d8e242420c03d8d3d8c3d8b3a8c39643d8800002406320109cd08a32bc52c8609cd3d873d863c142fb400002fb32e262c8400003d832f4f31fe3d813d803d7f3d7a2c86090e2fa23bfd250f3d793d782f9c00003d7700002c4a2e872c462f9531fa31f92c3f251630f52e873d763c1c2c2a2516031c31f8040c20d72f752424040c3d753d742c582f8200002f812f6c31f730f93d733c35),
  (11,64,0x3de03c663ddb3dda3dd831890d823dd73dd63dd53dd43dd33c9c3dd23dd13dd03dcf3dce306f3c503dcd3c4e3dcc3dcb3dca3dc93dc800001ab33dc73c463c8e3dc62e260e50201a2d9f278c317c2f1f2d91278c2351321f317431723c403dc5305430523051304f2d742d72321c31003dc43cc9321b321a3dc33dc23dae3c9d31b63c9b3dc13dc03c343dbf3dbe3dbd3dbc000020c03dbb3c2d3dba3da12e263db900000d6d18cc2d53271c241a3db83db73db63cad3c262d4d2eee0d191f972d4526f4222c3d2f31582eee3db43db3301e2d5e2d3226f4301d3c1b3db23c193c953c170d3f3213300a00003c153db13015000030142ffa3dae3dad3dac3dab),
  (11,44,0xd3f32223d863db131d4000031d3000031e731b600ce3df42f4f3d7f0d7a31cb3df13dec0e4922b930452d723219317230372d72031c323031bb000031bf000031be00003df03dc0322e20bd0d631f972f4f26f400ce3def22183dee2f590000031c31a8040c08a33ab02c5831b1000008e92bf611740000322e00003d0a000000ce322d31b62e26117f3dea3cff00002423322c318b31893c713de7308f308d308c308b2dbe2c1b3de43de300fd3de1),
  (12,64,0x3e6a3e693e683e673e663e3c3e653e643e633e623e613e60253f3e5f3e5e3e5d3e5c3e5b3e5a3e1e3e583e573e563e553e543e5332d53e523e513e503e4f3e4e3e4d3e133e4a3e493e483e473e463e4532ba32b93e443e4332b53e423e413e403e3f3e3e3e3d3e3c3e3a3e393e383e253e353e343e333e1e3e313e303e2f3e2e3e2d3e1a328e3e2c3e2b3e2a3e293e283e273e13328232813e263e2524a43e243e233e223e213e203e1f3e1e3e1d3e1c326d326c3e1b3e1a32683e193e183e173e163e153e143e133e123e113e103e0f3e0e3e0d245a3e0c3e0b3e0a3e093e083e073e063e043e033e023e013e003dff323b3dfe3dfd3dfc3dfb3dfa3df90000),
  (12,64,0x3ecd3ecc339d339c339b339a3ecb3eca3ec93ec83ec73eb73ec63ec53ec43e473ec23ec13ec03ebf3ebe3eb233813ebd3ebc3ebb3eba3eb9337733763eb83eb726253371262333703eb63eb53eb43e473369335c336833673eb33eb233633362336133513eb13eb03eaf3eae3ead3eac3eab3eaa25f53ea93ea83ea73ea63ea53ea43e1e3ea23ea13ea03e9f3e9e3e9d333e3e9c3e9b3e9a3e993e983e973e963e953e94332e3e933e923e913e903e8f3e8e3e8d3e8b3e8a3e893e763e863e853e843e473e823e813e803e7f3e7e3e6c330f3e7d3e7c3e7b3e7a3e793e783e3c3e773e7625763e753e743e733e723e713e703e473e6f3e6e3e6d3e6c32f53e6b),
  (12,64,0x344134403f2f3f2e18b83f2d3f2c3f2b3f2a3f293f283f273f263f25342e342d3f243f2334293f223f213f203f1f3f1e3f1d3f1c3f1b3f1a3f193f1827263f173f163f153f143f133f123f113f0f3f0e3f0d3f0c3f0b3f0a34023f093f083f073f063f053f043ef33f033f023f013ece3eff3efe3efd3efc3efb3eee33ec3efa3ef93ef83ef73ef63ef53e8d3ef43ef326ca26c926c833dc3ef23ef13ef03ece33d933cc3eef3eee33d533d433d333c73eed3eec3eeb3e8d3eea3ee93ee83ee73ee63ee526a03ee43ee33ee23ee13ee03edf3e473edd3edc3edb3eda3ed93ed833b83ed73ed63ed53ed43ed33ed23e3c3ed13ed03ecf3ece33a433a333a233a1),
  (12,64,0x35043fa63fa53fa43fa33fa234fa34f93fa13fa00f3f34f4284f34f33f9f3f9e3f9d3f4434ed34e034ec34eb3f9c3f9b34e734e634e534d53f9a3f993f983f973f963f953f943f9328343f923f913f903f8f3f8e3f8d3f273f8b3f8a3f893f883f873f8634c33f853f843f833f823f8134b93f803f7f3f7e3f7d3f7c3f7b3f7a3f743f733f723f44349e3f6d3f6c3f6b196e3f6a3f693f683f673f663f653f4434943f643f633f623f613f603f5f3f5e3f5d3f5c3f5b3f5a27b83f593f583f573f563f553f543f273f523f513f503f4f3f4e3f4d34773f4c3f4b3f4a3f473f463f453f4434623f413f403f3f3f3e3f3d3f383f373f363f2734483f323f313f30),
  (12,64,0x400f3e8d400d400c400b3ffb4008400740063ff4400440034002400140003ff028593fff3ffe3ffd359835973ffc3ffb29303ffa3ff93ff83ff73ff63ff53ff43ff33ff2358235813ff13ff0357c3fef3fee3fed3fec3eb03feb3e3c3fea3fe93fe83fe73fe63fe528f13fe43fe33fe23fe13fe03fdf3fde3fdc3fdb3fda3fd93fd83fd735523fd63fd53fd40ecf1aa628ca354c3fd33fd23fd13fb1354a35493548353c3fd03fcf3fce3f7a3fcd3fcc3fcb3fca3fc93fc828b43fc73fc63fc53fc43fc33fc23f443fc03fbf3fbe3fbd3fbc3fbb352e3fba3fb93fb83fb73fb63fb53e8d3fb43fb33fb23fb135173516351535143faf3fae3fac3fab3faa3f44),
  (12,64,0x4073407236393638407140702a2336332a203632406f406e406d4018362b362a36293628406c406b36233622362133704030406a40694068406740664065406429f84063406240614060405f405e3ff4405c405b405a40594058405735ff405640554054405340524051405029cc404f404e404d404c404b404a3f7a4048403b4046401840444043404240414040403429b5403f403e403d403c403b403a403940384018403740364035403435d940334032403140303eec402f3e8d402e402d402c402b402a402940283ff440264025402440234022402135bd4020401f401e401b401a401940184017401635b035af40154014295540134012401140103eca),
  (12,64,0x40d93fae40d440d340d240c32ae940ce40cd40cc36c336c240cb40ca1d5840c940c840c740c640c540c440c340c240c136af36ae40c040bf36a940be40bd40bc40bb3f9940ba40b940b840b740b640b52abb40b440b340b240b140b040af40ae40ac40ab40aa40a940a840a7368440a640a540a440a240a140a0409f409e40922a8f409d409c409b409a409940983f7a4097409629d0367140954094366c366b4093409236673666366533dc40914090408f3f7a408e408d408c408b408a408940884018408640854084408340824081364c4080407f407e1cb02a3c36463645407d407c2a3726632a362661404c407b40794078407740764075406b2a2f4074),
  (12,64,0x4148414741464145244f41444143414241414140413f0000413d413c413b413a1c341a522b9f2b8b410b41372b9b4133413241314130412f37453744412e412d0655373f2b8d373e412c412b412a40df3738373737363735412941283730372f372e34f340f641274126412541244123412241212b754120411f411e411d411c411b40c3411941184117411641154114370d4113411241114110410f1c34410e410d410c410b410a41094108410440df2b3640ff40fe40fd40fc40fb40fa40df36f440f940f840f740f63fcf40f540f440f340f240f140f040ef40c340ed40ec40eb40ea40e940e836db40e740e640e540e240e140e040df182540dc40db40da),
  (12,64,0x41b641b541b441b341b141b041af3e6041ac41ab41a941a841a741a641a53e5337e341a441a341a241a141a0419f3e602c57419e419d419c419b419a4199419841973e5337d54196419541944193419241914190418f418e418d418c2c2f418b418a41894188418741854184418341824181418037be417f417e417d417c417b4178417741763e1e4175417437aa37a941733e1a37a6417241714170416f416e416d3e13416b416a41693e0d4166416541643e06416241614160415f415e3dff3783415d415c415b415a4159377b377a41583e0d24994157415641554154415341523e0641514150376b376a414f3dff3767414e414d414c414b3dfa414a4149),
  (12,64,0x41fe3ed8387141fd41fc41fb41fa3ee52d0626b72d0533c741f93e71386a33bf41f83ed838693868386733b241f741f641f53e6241f441f32cf541f241f141f041ef3e5b41ed41ec41eb41ea41e941e8385741e741e641e541e43e4941e33e47384c3387384b384a41e23eb2384738463845337b41e141e041df3eaa41de3e3441dd3e1e41db41da41d941d841d73e9d383141d641d541d4382a382941d33eaa261f3826261a335141d23e2041d13e1e382133463820381f41d03e9d381c381b381a333841cf41ce41cd41cc41cb41ca25ea41c941c841c741c63e0841c53e0641c341c241c141c041bf41be380141bd41bc41bb41ba41b941b83e6c37f841b7),
  (12,64,0x427942783910427742764275390942744273427242714270426b426a38fc42664265426420164263426242614260425f38f4425e425d425c425b425a4259425842574256425542542d964253425242514250424f424d424c424b424a4249424838de4247424642454242424142403f2738d0423e423d423c423b423a4235423442333f1138bd422f422e422d38b638b5422c3f1818b5422b422a42294228422742263f114225422438a738a642233f0a38a3422242214220421f421e421d421c421b421a421942182d384217421642154214421342124211420f420e420d420c420b420a388242094208420742063e8a42053ee542043e8542024201420041ff),
  (12,64,0x42ca42c942c842c742c63fde42c542c4398c398b42c33fd739883e1942c23e1742c13e1542c03e1342bf42be42bd42bc42bb42ba245a42b93e0b42b842b742b642b542b442b242b142b042af42ae42ad0ea11a852e24353c42ac3f66396239613960352842ab42aa42a93f5c42a842a72e1b42a642a542a442a33f5542a142a0429f429e429d429c3952429b429a429942983f4642973f4439483947394634fe42953f3742943f27393e4290428f428e39373936428d3f930dd639332ded34d5428c3f29428b3f27392f34cb392e392d428a3f86392a3929392834bd4289428842874286428542842ddc42834282428142803f13427f3f11427d427c427b427a),
  (12,64,0x262039f7290a3612431f3ff6431e3ff439f2360739f139f0431d405739ed336239ec33513eaf431c431b431a4319431825f543173ea8431643153fe043143fde431243114310430f430e430d4017430c401540342ea3430b430a430940103e8f4307402b430443034302430143004021259042ff42fe42fd3ffc402b42fc42fb42fa42f93ff1402139c83e6b42f83e693fec3e6742f742f642f542f43e5e42f342f142f042ef42ee42ed42ec42e942e842e73ff442e642e539b139b042e43ff0294e42e342e242e142e03e3e42df3e3c42dd42dc42db3fe542d842d742d63fde42d442d342d242d142d03fd724c142cf42ce42cd399b399a42cc3fe5292742cb),
  (12,64,0x3f58437a4378437743764375437443734370436f436e40c31b87436c4012436b436a3f3d43654364436340ae2760435f435e435d3a493a48435c40b51b3a435b435a435943584357435640ae435543543a3b3a3a435340a73a373f223fee3f2043523f1e43514350434f434e434d434c2726434b3f16434a434943484347434643444343434243414340433f433d433c433b433a4339408126e54338433743364071408b2996365a3a163652406c40813a1533d43a1433c73eea4335433443333ee343324330432f432e432d432c432b217e2a003a043a03432a406b2ecd265a2ecc25ff432843274326432543244057263f43234322432139fb39fa43204064),
  (12,64,0x43ca000043c9417b43c843c743c643c543c443c32c1943c243c143c043bf000043bd000043bc000043b943b843b73e0643b643b53aa43aa343b43dff3aa143b343b243a843b043af43ae414543a5413c43a5413a3a933a9243ab41452bcf43aa43a943a843a7242743a6413c43a500001ca71a372a36284d286543a143a0439f3a893a88439e4121064f3a852a20371f439d40c5439c40c33a8137153a803a7f439b41143a7c34e6362134d53f98439a4399439843974396283443953f914394439340b0439240ae4390438f438e438d438c438b1825438a404e438940d93f7c27dc4383438243814380437f36a93f6440323f6240bb3f60437e437d437c437b),
  (12,64,0x441c418e441b441a2fda4419441844174416418744144413441244114410440f3b18440e440d4139440c4177440b3e1e3b0f38373b0e3b0d440a3e9d3b0a3b093b08382b44094408440741ca4406416544053e06440344024401440043ae41be3af743ff43fe43fd3af23af143fc41ca2cb33aee2cb1333843fb415343fa3e063ae938073ae83ae743f941be3ae53ae43ae337fb43f843f743f643f543f443f32c9843f243f143f043ef414043ed000043ec43eb43ea3e533ad643e943e843e743e643e543e343e243e1418c43de43dd43db43da43d943d843b441803ac243d743d643d543d3418c2f7f43d243d143d043cf43ce43cd43cc414f41803ab843cb),
  (12,64,0x447c447b22b5447a44794478447744763b8f447544744473447244714470446f446e446d446c446b303c446a446944684467446644644463446244614460445f3b7b445e445d0000445a445944583f113b7044564455445444534452444d444c444b42113b5e4447444644313b593b58444542181fc744444443444244414440443f4211443e443d3b4b3b4a443c420a3b47443b443a420744393dfa44384437443644354434413c2fff4433443244314430414032310000442e0000442d41b0442c41f3442b41ab4429442844274426442541e83b30442444234422442141f32fea2cfe2fe933b24420419a3b29385d441f41e83b283b273b263851441e441d),
  (12,64,0x3c033c0244cd42ad3c00414e443a414c43c93dfa44cc44cb44ca44c944c80000244f44c7414344c64141000044c400000e951a6c30bb352844c3425f3bf73bf63bf5394c44c244c144c0425644bf44be30b244bd44bc44bb44ba424f44b844b744b644b544b444b33be744b244b144b044af424144ae3f273bdd3bdc3bdb393844ac423444ab3f113bd344a744a644a53bcc3bcb44a442840da43bc8308634bd44a3422744a23f113bc439173bc33bc244a142783bbf3bbe3bbd390a44a0449f449e449d449c449b3075449a44994498449742134496421144944493449244914490448f3ba8448e448d448c3ba4448b448a448944884487448244813b97447d),
  (12,64,0x3c6439d63c633c624527430d3c5f381b3c5e333841cf4526452545244523452225ea452141c84520451f42b6451e42b4451c451b451a45194518451742e6451642e44021310745154514451342e041b3451142f4450e450d450c450b450a42ec2c6845094508450742cc42f4450645054504450342c342ec3c3c41964502419442c141924501450044ff44fe418a44fd44fb44fa44f944f844f744f644f344f244f13fde44f044ef3c253c2444ee3fd72e7344ed44ec44eb44ea416e44e93e1344e744e644e542ba44e244e144e042b444de44dd44dc44db44da42ad24b444d944d844d73c123c1144d642ba2e5c44d544d444d344d244d144d042b444cf44ce),
  (12,64,0x457a4579457840ae1b82457642e245754574423a456f456e456d43462d624569456845673cb73cb64566434c1b324565456445634562456145604346455f455e3ca93ca8455d433f3ca5422242c24220455c421e455b455a45594558455745562d384555421645544553455245514550454e454d454c454b454a454945474546454545444543432b2d0f454245414540432043332e973a0f3c883a09431d432b3c8738683c8633b241f7453f453e453d41f1453c453a45394538453745364535237c29e13c763c7545344057312a2cd0312925db453245314530452f452e430d2cc3452d452c452b3c6d3c6c452a43182cb43c692e4b39df452942c745283fde),
  (12,64,0x45c343c545c245c131a845c045bf000045b1000045bd43b845bc3e061e793afa3aa100003a9d37fb45bb43af43a543f33d043d0345b943f32fac3d0245b845b73cff45b645b5000045b32c5843ab43c32c3c45b1246c000045b000002f6c0000217a1a282ecc282b2df845ab45aa45a93cf73cf645a84396053c3cf3290a3a6f45a7435745a640ae3cef3a683cee3ced45a5438b3cea392939ec34bd428945a445a345a245a145a02ddc459f4282459e459d4348459c4346459a459945984597459645951b874594430a4593436a42702db0458d458c458b458a45893a37425e42f8425c4352425a458845874586458542524584458245814580457f457e457d),
  (12,64,0x460c444c460b42113d494607460645fb3d463d454605449b0d9e3d423008390a46044440460342113d3f302a3d3e3d3d4602448f3d3b3b16387d37fb4601460045ff45fe45fd413c31c945fc45b945fb43a541403d3545fa45f945f845f745f645f145f03d2a45ed45ec00001b2a45eb45ea45e945e845e73d26443b45e6000043bc417b45e545e445e345e245e124273028000045e0000045dd45dc43b742113cff45da45d944313d1a3d1945d3413c1b0245d645d5443145d4000045d3000045d243e245d1441a45d043dd45ce45cd45cc45cb3d1145ca45c945c845c7441a31b01f5631af385145c643ce3d0d3b1c43f9440f3d0c3b163d0b000045c545c4),
  (12,64,0x2fad3d8230083c51465044d1464f42b43d7d3c483d7c3c0243a745173d7b3ae443f8464e464d464c2c98464b43f1464a43ef000044f0464844ee42ec31fb46474646464544ea43e5464344fe4640463f463e463d462b44f62f84463c463b45c844d644fe463a46394638463744cd44f63d7143cb463646354634000043c100004630462f462e42b4462d462c3c223d69462b42ad46292427462746263d672c3845b900002c3c462345d5242743a7000012b4207431ee394c462244763d643d633d623be146214620461f446d461e461d31e5461c461b461a461944664617461646154614461346123d57461146100000460f4459460e3f113d513d503d4f3bcd),
  (12,64,0x469d469c3ca5447545024473455c4471469b469a4699469844694697469546944693469246914690468d468c468b434620fd468944ec46884687445246824681468045503016467c467b00003db03daf467a45561b2a4679467846774676467546744550467346723da33da24671454943bc3dfa467045d3466f462645fd00002fff466e4432000044300000466c466b466a4669466845352ff3466746664665452a453d30fb3c813d9a3c7b452745353d993b273d983851441e46644663466244184661465f465e465d465c465b0000040c2ea93d8a3d89465a430d32022fc030de25c7465846574656465543a545172fb64654465346523d853d8446514522),
  (12,64,0x464646da468745f646d4000045ea46d346d2000046c3000046cf46ce462e4550462900003ded00001b023dec45d5000046cb463f462d46ca46c945c84651466231bb3d933ab0242445c52424462d463f031c15d531bb3be146c745e73deb3b1646c646c546c445e246c3242746c245dc45bc42113cff00003de9145646c100001b02000045b945c12378205e31292808309146bd46bc46bb3de63de546ba45a003c53de22e4b3cdd46b9456146b843463dde3cd63ddd3ddc46b745953dd93bbe3c5e390a44a046b646b546b446b346b2307546b1449946b046af455246ae455046ac46ab46aa46a946a845171b8246a7451446a645744487305646a0469f469e),
  (12,17,0x222c222930de2c1b31c946e246e100003df73df646e046b2031c3df530083dce46df467546de45503df300003df23da245d44517460145d346dd462631c946dc20fd46db),
  (13,64,0x475b475a475947584757472d475647554754475347524751336a4750474f474e474d474c474b47224749474847474746474547443ea34743474247414740473f473e4714473b473a47394738473747363e883e87473547343e834733473247314730472f472e472d472b472a4729472847254724472347224720471f471e471d471c471b3e59471a4719471847174716471547143e4c3e4b4713471232be47114710470f470e470d470c470b470a47093e373e36470847073e32470647054704470347024701470046ff46fe46fd46fc46fb46fa327146f946f846f746f646f546f446f346f146f046ef46ee46ed46ec3e0546eb46ea46e946e846e746e646e5),
  (13,64,0x47c447c33f713f703f6f3f6e47c247c147c047bf47be47bd47bc47bb47ba477747b847b747b647b547b447b33f5347b247b147b047af47ae3f493f4847ad47ac34663f4334643f4247ab47aa47a947383f3b3f2e3f3a3f3947a847a73f353f343f333f2347a647a547a447a347a247a147a0479f3432479e479d479c479b479a479947224797479647954794479347923f1047914790478f478e478d478c478b478a47893f0047884787478647854784478347824780477f477e477d477a4779477847774775477447734772477147703ede476f476e476d476c476b476a47694768476733a547664765476447634762476147384760475f475e475d3ec3475c),
  (13,64,0x482c482b295c482a48294828482748264825482448234822400a4009482148204005481f481e481d481c481b481a48194818481748164815358748144813481248114810480f480e480c480b480a4809480848073fdd480648054804480348024801480047ff47fe47fd47fc47fb47fa47f847f747f647f547f447f33fc147f247f147f047ef47ee47ed47ec47eb47ea351b351a35193fb047e947e847e747c53fad3fa047e647e53fa93fa83fa73f9b47e447e347e2478247e147e047df47de47dd47dc34ee47db47da47d947d847d747d6477747d447d347d247d147d047cf3f8c47ce47cd47cc47cb47ca47c9476947c847c747c647c53f783f773f763f75),
  (13,64,0x48a848a71d8040de36cf40dd48a648a548a4484640d740ca40d640d548a348a240d140d040cf40bf48a148a0489f489e489d489c489b489a36b44899489848974896489548944836489248914890488f488e488d40ad488c488b488a4889488840a34887488648854884488348824881487b487a4879487840874873487248714870486f2a3d486e486d486c486b486a48694846407a486848674866486548644863486248614860485f485e362c485d485c485b485a485948584836485648554854485348524851405d4850484f484e484d484c484948484847484640454843484248414840483f4839483848374836402748314830482f482e482d401d401c),
  (13,64,0x490b46ec4186490a4909490849074906490546e5417a41794904490337ae49024901490048ff48fe48fd48fc48fb48fa4168416748f948f8416348f748f648f548f448f348f2000048f148f048ef48ee48ed48ec376f48eb48ea48e948e848e748e6000048e448e348e248e148e048df413e48de48dd0000413900001cf12ba3374f413848dc48db48da48ba413641354134412848d948d848d7488148d648d548d448d348d248d1373948d048cf48ce48cd48cc48cb487848c948c848c748c648c548c4411a48c348c248c148c048bf48be47ec48bd48bc48bb48ba410341024101410048b848b748b448b348b2487840ee48ad48ac48ab48aa48a940e440e3),
  (13,64,0x4983498249814980497f497e497d497c38ab497b497a497949784977497646f349744973497249714970496f4210496e496d496c496b496a496949684967475d4203496649654964496349624960495f495e4751495b495a49584957495649554954474441ee4953495249514950494f494e494d384d494c494b494a49494948494749464945494441dc4943494249414940493f493e493d493c493b493a4939382249384937493649354934493249314930492f492e492d41c4492c492b492a49294928492549244923470b4922492141ae41ad4920470741aa491f491e491d491c491b491a470049184917491646fa49134912491146f3490f490e490d490c),
  (13,64,0x49d949d849d749d649d549d442b349d349d249d149d049cf49ce47dc49cd49cc49ca49c949c849c749c647cf42a249c549c449c349c249c149c049bf394a350739493f9b49be49bd42963f9349bc49bb4293429242913f8649ba49b949b849b749b649b549b449b3393049b249b149b049af49ae49ac49ab49aa49a949a849a7427e49a649a549a449a349a249a149a0499f4738426e3f5a426d426c499e47a74269426842673f4d499d499c499b499a4999479f4998499749964722499449934992499149904792424e498f498e498d498c498b42444243498a498938d3423f38d13f23498849874986470b42383f1842374236498549844232423142303f0a),
  (13,64,0x4a594a584a574a564a554a544a534a523a3e4a514a504a4f4a4e4a4d4a4c480e4a4a4a494a484a474a464a4543454a444a434a42433e4a414a404a3f4a3e4a3d4a384a3743314a334a324a312ece4a304a2f4a2e4a2d4a2c43294a2b4a2a4a294a284a274a264a254a244a234a224a2139f34a204a1f4a1e4a1d4a1c4a1a4a194a184a174a164a1543134a144a134a124a0f4a0e4a0d482443054a0b4a0a4a094a084a074a024a014a00480e42f249fc49fb49fa42eb42ea49f949f8295949f749f649f549f449f349f249f149f049ef42da42d949ee49ed42d549ec49eb49ea49e949e849e749e649e549e449e349e2398f49e149e049df49de49dd49dc49db),
  (13,64,0x4aaf4aae4aad4aac43d400004aaa4aa94aa848ec4aa54aa44aa300004aa14aa04a9f4a9e4a9d48df43be4a9c4a9b000043bb43ba4a9a4a993aa74a984a974a964a954a94415900004a934a9243ad414243ac4a914a9000004a8f4a8e4a8d4a8c414000003a8d4a8b4a8900001e152b7d3a8b41284a884a8743a443a343a241144a864a854a844a834a824a814a804a7f3a824a7e4a7d4a7c4a7b4a7a4a784a774a764a754a744a7343914a724a714a704a6f4a6e4a6d484643864385438440e84a6c4a6b4a694a684a67483643794a634a624a61437243714a604a5f1d6a436d3a4f40bf4a5e4a5d4a5c4824436840b5436743664a5b4a5a43624361436040a7),
  (13,64,0x4b164b154b144b13445c445b4b124b113b7344573b713f0a4b104b0f4b0e48fc44504218444f444e4b0d4b0c444a44494448420a4b0b4b0a4b094b084b074b064b054b043b4f4b034b024b014b004aff4afe00004afc4afb4afa4af94af84af7442f4af64af54af44af34944442a4af24af14af04aef4aee4aec4aeb4aea49394ae74ae64ae44ae34ae24ae14ae0492d44154adf4ade4add4adc4adb4ada4ad93b104ad84ad74ad64ad54ad44ad34ad24ad14ad044044acf4ace4acd4acc4acb4aca4ac94ac84ac74ac64ac53aea4ac44ac34ac24ac14ac04abe4abd4abc4abb4aba48df43ee4ab94ab64ab54ab448fc4ab34ab243e043df4ab148f843dc4ab0),
  (13,64,0x4b744b7344e444e34b724b7144df4b704b6f4b6e4b6d4b6c4b6b4b6a4b694b684b674b663c064b654b644b634b624b614b6000004b5e4b5d4b5c4b5b4b5a48df44c54ab94b5900004b584b574b5649b34b554b544b524b514b504b4f4b4e49a744b94b4d4b4c4b4b4b4a4b494b484b473bdf39403bde3f864b464b4544ad42844b444b4344aa44a944a842784b424b414b404b3f4b3e4b3d4b3c4b3b3bc54b3a4b394b384b374b364b344b334b324b314b304b2f44954b2e4b2d4b2c4b2b4b2a4b294b284b27470b44854254448444834b2649844480447f447e42484b254b244b234b224b21497c4b204b1f4b1e46f34b1c4b1b4b1a4b194b18496f44654b17),
  (13,64,0x45834be74be64be5457c457b4be44be321d345773cbd40a74be24be14be049f14572434c457145704bdf4bde456c456b456a433f4bdd4bdc4bdb4bda4bd94bd84bd74bd63cac4bd54bd44bd34bd24bd14bd049db4bce4bcd4bcc4bcb4bca4bc9454f4bc84bc74bc645484bc54bc44bc34bc24bc14bbc4bbb453b4bb74bb64bb5312b4bb44bb34bb24bb14bb045334baf4bae4bad4bac4bab4baa4ba94ba84ba74ba64ba53c654ba44ba34ba24ba14ba04b9e4b9d4b9c4b9b4b9a4b99451d4b984b974b964b934b924b9149f1450f4b8f4b8e4b8d4b8c4b8b4b864b854b8449db44fc4b804b7f4b7e44f544f44b7d4b7c2e774b7b4b7a4b794b784b774b764b75),
  (13,64,0x43be4c0e45df45de4c3e4c3d3d1f45db3d1d420a4c3c4c3b43af413c45d8443145d70000413a00004c3a4c394c384c374c344c334c324ad045cf4c314c30440f4c2f4c2e4c2c4c2b4c2a4ac54c274c264c244c234c224c214c2048df45be4c0e4c1f4c1e3d054c1d3aa341be4c1c4c1b4c1a4c1945ba4a894c184c174c1637fb3ada00004c144c134c1243c345b143c045b200004c104c0f45af43a83cfa2427220a2b613cf941144c0c4c0b45ae45ad45ac438b4c0a4c094c084c074c064c054c044c033cf04c024c014c004bff4bfe4bfc4bfb4bfa4bf94bf84bf7459b4bf64bf54bf44bf34bf24bf148244590458f458e43734bf04bef4bed4bec4beb480e),
  (13,64,0x4c9b4b5d4c9a4c994c9848df46494ab94c954c944c934b7546414c914c904c8f4c8e4c8d4c884c4546334c0e463246314c844c8330e14c824c814c80462a4c7f4c7e4a89462544c646244a894c7d4c7c4c7b4c7a3d654c794c784c774c764b3b4c754c744c724c714c704c6f4c6e4b2f46184c6d4c6c4c6b4c6a4c694c684c673d533bd53d5242784c664c65460d449b4c644c63460a46094608448f4c624c614c604c5f4c5e4c5d4c5c4c5b3d404c5a4c594c584c574c564c544c534c524c514c504af745be4c364c4f4c4e4c4d48fc45f4446b45f345f24c4c4b0c45ef45ee43d8445f4c4b4c4a4c494c484c474b044c464c454c4400004c424c414c404c3f),
  (13,64,0x46c046bf46be45954d004cff4cfe4cfd4cfc4cfb4cfa4cf93ddf4cf84cf74cf64cf54cf44cf24cf14cf04cef4cee4ced46ad4cec4ceb4cea4ce94ce84ce749f146a346a246a1457d4ce64ce54ce34ce24ce149db46964cdd4cdc4cdb468f468e4cda4cd923b7468a3db5433f4cd84cd74cd64b7546854556468446834cd54cd4467f467e467d45494cd34cd24cd14cd04ccf4cce4ccd4ccc3da64ccb4cca4cc94c464aff4cc800004cc64cc54cc44cc34cc24af746334c36466d4cc14cc04cbf4cbe4cbd4cb84cb746604cb34cb24cb132034cb04caf4cae4cad4cac46594cab4caa4ca94ca84ca74ca64ca54ca44ca34ca24ca13d7e4ca04c9f4c9e4c9d4c56),
  (13,57,0x3dec0000242231893df845954d354d3446e4467e46e345174d334d324d314d304d2f4d2e4d2d4d2c3ab04d2b4d2a4d294d0d4c564d274cc54d264c7c4a894af745b04c364d254d244d234b7546d746d6463d469046d54d2246d146d04d1e4d1d4626000046cd00004d1b4c354d1a4d1946cc4d184d17000045b14d1645b04c0e322f2c863d69451744c44a892c384c7c3d78000045b1000046c824274d104d0f4d0e4c5b4d0d00004d0b4d0a4d094d082229302a3d1d448f4d074c1b4d064c393b1637fb4c3c4d052c5824274d044c0f45da44314c1245c123e92f363de8438b4d024d01),
  (14,64,0x4dac4dab4daa4da94da84d7e4da74da64da54da44da34da23f3c4da14da04d9f4d9e4d9d4d9c4d734d9a4d994d984d974d964d9547984d944d934d924d914d904d8f4d654d8c4d8b4d8a4d894d884d87477c477b4d864d8547764d844d834d824d814d804d7f4d7e4d7c4d7b4d7a4d794d764d754d744d734d714d704d6f4d6e4d6d4d6c474a4d6b4d6a4d694d684d674d664d65473d473c4d644d633e8c4d624d614d604d5f4d5e4d5d4d5c4d5b4d5a472747264d594d5847214d574d564d554d544d534d524d514d504d4f4d4e4d4d4d4c4d4b3e3b4d4a4d494d484d474d464d454d444d424d414d404d3f4d3e4d3d46f24d3c4d3b4d3a4d394d384d374d36),
  (14,64,0x4e154dd34e144e134e124e114e104e0f4e0e4dc84e0c4e0b4e0a4e094e084e0748574e064e054e044e034e024e014dba484b484a4e004dff40494845404748444dfe4dfd4dfc4d89483d483c483b483a4dfb4dfa48354834483348324df94df84df74d7e4df64df54df44df34df24df1400e4df04def4dee4ded4dec4deb4d734de94de84de74de64de54de4480d4de34de24de14de04ddf4dde4d654ddd4ddc4ddb4dda47f94dd94dd84dd74dd64dd54dd44dd34dd14dd04dcf4dce4dcb4dca4dc94dc84dc64dc54dc44dc34dc24dc147d54dc04dbf4dbe4dbd4dbc4dbb4dba4db94db83f794db74db64db54db44db34db24d894db14db04daf4dae47b94dad),
  (14,64,0x491549144e794e7849104e774e764e754e744e734e724e714e704e6f4e6e4e6d4e6c4e6b416c4e6a4e694e684e674e664e654e644e624e614e604e5f4e5e4e5d48e54e5c4e5b4e5a4e594e584e5700004e564e554e544e534e524e514e504e4f4e4d4e4c4e4b4e4a4e494e4848ca4e474e464e454e444e434e424e414e404e3f41074106410548b94e3e4e3d4e3c4e1a48b648b54e3b4e3a48b148b048af48ae4e394e384e374dd34e364e354e344e334e324e3140d84e304e2f4e2e4e2d4e2c4e2b4dc84e294e284e274e264e254e2448934e234e224e214e204e1f4e1e4dba4e1d4e1c4e1b4e1a487f487e487d487c4e194e1848774876487548744e174e16),
  (14,64,0x4ee84d7e4ee64ee54ee44da24ee14ee04edf4d734edd4edc4edb4eda4ed94d9549ad4ed84ed74ed64ed54ed44ed34d654ed24ed1426f4ed04ecf4ece4ecd4ecc4ecb4d5c4eca4ec94ec84ec749954ec64ec54ec44ec34ec24ec14d514ec04ebf4ebe4ebd4ebc4ebb42394eba4eb94eb84eb74eb64eb54d444eb34eb24eb14eb04eaf4eae49754ead4eac4eab4eaa4ea94ea84d364ea54ea44ea34d5c4ea24ea1495d495c4ea04d5849594e9f4e9e4e9d4e9c4e9b4e9a4d514e984e974e964d4b4e934e924e914d444e8f4e8e4e8d4e8c4e8b4d3d49334e8a4e894e884e874e864e854d36492749264e844e8341b24e824e814e804e7f4e7e4e7d4e7c4e7b4e7a),
  (14,64,0x4a664a654a64488d4f424f414f404f3f4f3e4f3d4f3c4f3b43694f3a4f394f384f374f364f354d734f334f324f314f304f2f4f2e4a4b4f2d4f2c4f2b4f2a4f294f284f274f264d894a3b485e4a3a4a394f254dfa4a364a354a3448514f244f234f224f214f204df14f1f4f1e4f1d4d734f1b4f1a4f194f184f174de44a1b4f164f154f144f134f124a114a104f114f1043084a0c430648204f0f4f0e4f0d4d5c4a0548154a044a034f0c4f0b49ff49fe49fd48074f0a4f094f084f074f064f054f044f0342de4f024f014f004eff4efe4efd4d444efb4efa4ef94ef84ef74ef649da4ef54ef44ef34ef24ef14ef04eef4eee4dae49cb4eed4eec4eeb4eea4ee9),
  (14,64,0x4fa84e644fa64fa54fa44fa34fa24fa14afd4fa04f9f4f9e4f9d4e584f9a4f994f984e7c4f974f964ae94ae84f954e784ae54f944f934f924f914f904f8f4e714f8d4f8c4f8b4e6b4f884f874f864e644f844f834f824f814f804e5d4abf4f7f4f7e4f7d4f7c4e584ab84ab74f7b4f7a43e44f794f784f774f764f754f744f734f724f714aa74aa64f704f6f4aa24f6e4f6d4f6c4f6b4f6a4f694f684f674f664f654f6443b14f634f624f5b4f614f604f5e4f5d4f5c00004a8a4f5b4f5a4f594f584e314f574f564f554dc84f534f524f514f504f4f4e244a794f4e4f4d4f4c4f4b4f4a4f494f48438840f2438748a24f474f464f454d894a6a489a4f444f43),
  (14,64,0x500c500b500a4ef64b9f500950085007500650054b954b945004500345124b90451049ed5002500150004e7c4b8949e24b884b874fff4ffe4b834b824b8149d44ffd4ffc4ffb4ffa4ff94ff84ff74ff644e84ff54ff44ff34ff24ff14ff04e644fee4fed4fec4feb4fea4fe94b5f4fe84fe74fe64fe54fe44fe34fe24fe14ec74b534fe04fdf4fde4fdd4fdc4fdb4d514fd94fd84fd74ebb4fd44fd34fd24d444fd04fcf4fce4fcd4fcc4eae4b354fcb4fca4fc94fc84fc74fc64d364fc54fc444864fc34fc24fc14fc04fbf4fbe4e7c4fbd4fbc4fbb4fba4b1d4fb94fb84fb74fb64fb54fb44e714fb34fb24fb14fb04faf4fae44514fad4fac4fab4faa4fa9),
  (14,64,0x505e4f6a505c505b505a4f6450584f6050564f5d505500004b5d4f5b4c154aae50544f7345b450535052000050510000505000004c0e00004c0d0000504f0000504e0000413c4f5b504d504c504b4f3b504a504950484d73504650455044504350424f2e4bfd50415040503f503e503d503c503b4592437b45914a5a503a503950384d5c4bee4a52503750364bea4be94be84a45503550345033503250315030502f502e4573502d502c502b502a502950284d445026502550245023502250214bcf5020501f501e501d501c501b501a50194d5c4bbf4a214bbe4bbd50184f0b4bba4bb94bb84a15501750165015501450134f035012501150104d44500e500d),
  (14,64,0x50b450b350b24fe44c974c9650b150b046444c9246424b7150af50ae50ad4f734c8b4b664c8a4c8950ac4f6f4c874c864c8548df50ab000050aa50a950a850a750a64f64462850a550a44f5b50a34f5b50a1000050a00000509f509e509d4fba4c73509c509b509a5099509850974e715095509450934fae5090508f508e4e64508c508b508a508950884fa14c5550875086508550844e585083508245f550815080507f507e507d507c4f73507b507a507950784c43507750764af750754f6a507450735072507150704f644437506f506e4f5b506d506c506a4f5d4c3600004c354f5b5067506650654f73506450634c294c2850624f6f4c2550615060505f),
  (14,64,0x4d114c8f51094f73242400004c0f00005108000051075106510550784d0c51045102510151004f6450fe4f5d50fd4f7345e450fc50fb000050fa000050f850f750f6502e50f550f450f34d4450f150f050ef50ee50ed50214cf350ec50eb50ea50e950e850e750e646a5458546a44bde50e550e450e34e7c4ce44bd650e250e14ce04cdf4cde4bc950e050df50de50dd50dc50db50da50d9468650d850d750d650d550d450d34e6450d150d050cf50ce50cd50cc4cc750cb50ca50c950c84fe450c750c650c54e7c4cbb4ba54cba4cb950c44ffe4cb64cb54cb44b9950c350c250c150c050bf4ff650be50bd50bc4e6450ba50b950b850b750b64fe94c9c50b5),
  (14,36,0x512e0000512d512c512b50d9512a512951284e645126512551245123512250cc4d2851215120511f511e4fe4511d511c46d9469846d84cd4511b511a51194f734d214ccc4d204d1f4c3f4af751185117467e45494d1c4f6445d3511651154f5b511300005112511151104f734d144ca14d134c7951054f6f4d124c864c2148df510f0000510e510d510c4f5b510a0000),
  (15,64,0x51a851a751a651a551a451a351a251a151a0519f519e519d483e519c519b519a519951985197519651945193519251915190518f4dea518e518d518c518b518a518951885185518451835182518151804dcd4dcc517f517e4dc7517d517c517b517a5179517851775175517451735172516f516e516d516c516a516951685167516651654d9b51645163516251615160515f515e4d8e4d8d515d515c4781515b515a51595158515751565155515451534d784d77515251514d725150514f514e514d514c514b514a514951485147514651455144472c5143514251415140513f513e513d513b513a51395138513751364d43513551345133513251315130512f),
  (15,64,0x5224522352215220521f521e521b521a521952185216521552145213521252114eb45210520f520e520d520c520b520a4ea74ea65209520849615207520652055204520352025201520051ff4e954e9451fe51fd4e9051fc51fb51fa51f951f851f751f651f551f451f351f251f151f0491951ef51ee51ed51ec51eb51ea51e951e751e651e551e451e351e24e6351e151e051df51de51dd51dc51db51da51d951d851d74e4e51d651d551d451d351d251d151d051ce51cd51cc51cb51c851c751c651c551c351c251c151c051bf51be4e2a51bd51bc51bb51ba51b951b851b751b651b5488051b451b351b251b151b051af51ae51ad51ac51ab51aa4e0d51a9),
  (15,64,0x529551db52945293529252915290528f4aab528e528d528c528b528a528900005287528652855284528300004f5f52825281000052800000527f527e527d527c4f54527b527a527952785277527651775274527352725271526e526d526c516c526a526952685267526652654f3452645263526252615260525f515e525e525d4a3c525c525b525a525952585257515552565255525452534f1c525252515250524f524e524d514a524c524b524a5249524852474a06524652455244524352425241513d523f523e523d523c523b523a4efc523952385237523652355234512f52315230522f522e522d522c4ee34ee2522b522a4ede52295228522752265225),
  (15,64,0x53075306530553045303530250275301530052ff52fe52fd52fc520a52fb52fa4bc052f952f852f752f652f552f4520152f352f252f152f0500f52ef52ee52ed52ec52eb52ea51f652e952e852e752e652e552e44b8a52e352e252e152e052df52de51e952dc52db52da52d952d852d74fef52d652d552d452d352d252d151db52ce52cd52cc52cb52ca52c94fd64fd552c852c74fd152c652c552c452c352c252c152c052be52bd52bc52bb52b852b752b652b552b352b252b152b052af52ae4fa752ad52ac52ab52aa52a952a800004f9c4f9b52a752a64aed52a552a452a352a252a152a0529f529e529d4f8a4f89529c529b4f85529a5299529852975296),
  (15,64,0x53715370536f536e536d51db536c536b536a5369536853674c8c5366536553645363536253610000535f535e535d535c535b000050a2535a53590000535653555354535353525351509250915350534f508d534e534d534c534b534a53490000534753465345534453415340533f0000533d533c533b533a53390000506b5338533700005336000050695068533553344c2d5333533253315330532f532e0000532d532c50594f5b532b00005057532a53290000532800005327532653255324532300004c1153225321000053200000531e0000531d0000531c531b531a53195047531853175316531553145313522353115310530f530e530b530a53095218),
  (15,60,0x45174f644c3553d24c7c000053d153d053cf53ce512753cd53cc53cb53ca53c953c8000053c653c553c453c353c153c053be53bd53bc53bb511453ba53b953b84d1553b753b653b553b453b353b2000053b14f6453b00000510b53af53ae53ad53ac00004c7c53ab53a74af753a653a5506f4f5b506c000050ff53a453a2000050f900004d0300004f5b0000539f539e539d539c50f2539b539a539953985397539652c05394539353925391538e538d538c52b5538a5389538853875386538550d253845383538253815380537f0000537e537d4cbc537c537b537a537953785377529f537653755374537350bb5372),
  (16,64,0x544c544b544a5449544854475446544554445443544254414e995440543f543e543d543c543b543a54385437543654355434543351e8543254315430542f542e542d542c54295428542754265425542451ca51c95423542251c454215420541f541e541d541c541b54195418541754165413541254115410540e540d540c540b540a54095195540854075406540554045403540251875186540154004dd253ff53fe53fd53fc53fb53fa53f953f853f75171517053f653f5516b53f453f353f253f153f053ef53ee53ed53ec53eb53ea53e953e84d7d53e753e653e553e453e353e253e153df53de53dd53dc53db53da513c53d953d853d753d653d553d453d3),
  (16,64,0x54bf54be54bd54bc54bb54ba52dd54b954b854b754b654b554b454b352d052cf54b254b14fda54b054af54ae54ad54ac54ab54aa54a954a852ba52b954a754a652b454a554a454a354a254a154a0549f549e549d549c549b549a54994f8e54985497549654955494549354925490548f548e548d548c548b5288548a548954885487548654850000548254815480547f547e547d5270526f547c547b526b547a547954785477547654755474547254715470546f546c546b546a5469546754665465546454635462524054615460545f545e545d545c545b52335232545a54594ee7545854575456545554545453545254515450521d521c544f544e5217544d),
  (16,64,0x55300000552f54e253a1000053a00000552e0000552d0000552c00005529552855275526552555245390538f55235522538b55215520551f551e551d551c551b55195518551755165513551255115510550e550d550c550b550a5509536055085507550655055504535853575503550250965501550054ff54fe54fd54fc54fb54fa54f95343534254f854f7533e54f654f554f454f354f254f1000054f054ef54ee54ed54ec54eb505d54ea54e954e854e754e654e5000054e354e254e154e054df0000531f54de54dd000054da54d954d854d754d654d5530d530c54d454d3530854d254d154d054cf54ce54cd54cc54ca54c954c854c754c454c354c254c1),
  (16,21,0x554d000053ab0000554c000055495548554755465545554453c253425543550953bf554255410000554054f2553e553d553c553b5538000055360000553554e053aa000053a953a8553454eb5103553355325531),
  (17,64,0x55c055bf55be55bd55bc55bb55b955b855b755b655b555b4549155b355b255b155b055af55ae55ad5484548355ac55ab527555aa55a955a855a755a655a555a455a355a2546e546d55a155a05468559f559e559d559c559b559a55995598559755965595559455935222559255915590558f558e558d558c558a55895588558755865585543955845583558255815580557f557e542b542a557d557c51cf557b557a55795578557755765575557455735415541455725571540f5570556f556e556d556c556b556a55695568556755665565556451765563556255615560555f555e555d555b555a555955585557555653e0555555545553555255515550554f),
  (17,64,0x5622000056210000554b554a5620561f53c7561e561d561c561b561a561955e856185617553a5539561655e1553756155614000056135608561256115610560f560e55e853a3560d560c0000560b000056090000552b552a56075606539556055604560356025601560055ff55fe55fd5515551455fc55fb550f55fa55f955f855f755f655f555e155f455f355f255f155f055ef534855ee55ed55ec55eb55ea55e955e855e655e555e455e355e255e154e455e055df55de55dd55dc54dc54db55db55da531255d955d855d755d655d555d455d355d255d154c654c555d055cf54c055ce55cd55cc55cb55ca55c955c855c755c655c555c455c355c252bf55c1),
  (17,3,0x554e0000562355e84f730000),
  (18,64,0x569a56995698569756960000569456935692569156900000560a568f56080000568e568d568c568b568a5689551a56885687568656855684568356825680567f567e567d567c567b55e7567a56795678567756765675000056745673567256715670566f54cb566e566d566c566b566a5669566856665665566456635662566155ba5660565f565e565d565c565b565a56595658565756565655565454735653565256515650564f564e564d564b564a5649564856475646558b564556445643564256415640563f563e563d563c563b563a5639541a56385637563656355634563356325630562f562e562d562c562b555c562a562956285627562656255624),
  (18,6,0x56a656a556a456a356a156a0569f569e569d569c553f569b),
  (19,36,0x56eb000056a2000056e956e856e756e656e556e4569556e356e256e156e056df56dd56dc56db56da56d956d8568156d756d656d556d456d356d256d156cf56ce56cd56cc56cb56ca566756c956c856c756c656c556c456c356c156c056bf56be56bd56bc564c56bb56ba56b956b856b756b656b556b356b256b156b056af56ae563156ad56ac56ab56aa56a956a856a7),
  (20,22,0x56ec5710570f000056ea570e570d570c570b570a5709000056de570857075706570557045703570256d05701570056ff56fe56fd56fc56fb56c256fa56f956f856f756f656f556f456b456f356f256f156f056ef56ee56ed),
  (21,11,0x5726572557245723572257215720571f571e571d571c571b571a571957185717571657155714571357125711),
  (22,6,0x573100005730572f572e572d572c572b572a572957285727)]

private def bank : Array Entry := compile pages

def entry (k : Nat) : Entry := bank[22322+(k-9)]?.getD emptyEntry

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem physical9 : (entry 9).truth = validMasks 23 9 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem physical10 : (entry 10).truth = validMasks 23 10 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem physical11 : (entry 11).truth = validMasks 23 11 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem physical12 : (entry 12).truth = validMasks 23 12 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem physical13 : (entry 13).truth = validMasks 23 13 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem physical14 : (entry 14).truth = validMasks 23 14 := by decide +kernel

theorem actual (k : Nat) (low : 9 ≤ k) (high : k ≤ 14) : (entry k).truth = validMasks 23 k := by
  have cases : k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 := by omega
  rcases cases with h|h|h|h|h|h <;> subst k
  · exact physical9
  · exact physical10
  · exact physical11
  · exact physical12
  · exact physical13
  · exact physical14

theorem contains {s : Nat → Bool} (free : Free s 23) {k : Nat} (size : count s 0 23 = k)
    (lo : 9 ≤ k) (hi : k ≤ 14) : Occurs (entry k).members (mask s 0 23) := by
  apply (entry k).covers
  rw [actual k lo hi]
  exact valid_member free size

end Erdos142Interval90.TailDictionary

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

def runFamily (p : Pool) (k : Nat) (test : Nat → Bool) : Bool :=
  visit p (rules p) test 22 0 (22-k) (2^p.length-1)

private theorem joined_known {s : Nat → Bool} {front suffix : Nat} (held : Known s front)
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

theorem by_family (p : Pool) {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 22)
    (k : Nat) (size : count s 22 23 = k)
    (domain : ∀ t : Nat → Bool, Free t 23 → count t 0 23 = k → Occurs p (mask t 0 23))
    (covered : runFamily p k IncrementalSelected.good = true) : count s 45 45 ≤ 18 := by
  let t := fun j => s (22+j)
  have legal : Free t 23 := by
    intro a d pos room h q r z
    exact free (22+a) d pos (by omega) h
      (by simpa only [t,Nat.add_assoc] using q) (by simpa only [t,Nat.add_assoc] using r)
      (by simpa only [t,Nat.add_assoc] using z)
  have total : count t 0 23 = k := by simpa only [t,count_translate,Nat.add_zero] using size
  obtain ⟨id,inside,word⟩ := domain t legal total
  have tail : p.word id = mask s 22 23 := by
    simpa only [t,TwoBlockCensus.shift_mask,Nat.add_zero] using word
  have countSum := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + count s 22 23 at countSum
  apply visit_sound inside free tail (rules p) IncrementalSelected.good _ 22 0 (22-k) _ (by decide) _ (by omega) _ covered
  · intro front held yes
    exact IncrementalSelected.good_sound free (joined_known held tail) yes
  · intro i b
    simp at b
  · simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using inside

end Erdos142Interval90.PackedLeft

namespace Erdos142Interval90.PackedLeft.Full
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema
open Erdos142Interval90.TailDictionary

def checkRank (k : Nat) : Bool := runFamily (entry k).members k IncrementalSelected.good

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkRank 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkRank 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkRank 11 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkRank 12 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkRank 13 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkRank 14 = true := by decide +kernel

private theorem checked (k : Nat) (lo : 9 ≤ k) (hi : k ≤ 14) : checkRank k = true := by
  have cases : k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 := by omega
  rcases cases with h|h|h|h|h|h <;> subst k
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14

theorem exact_twenty_two {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 22) :
    count s 0 90 ≤ 40 := by
  let k := count s 22 23
  have front : count s 0 22 ≤ 13 := bound_sound ForwardCap44.all free 0 22 (by decide)
  have hi : k ≤ 14 := bound_sound ForwardCap44.all free 22 23 (by decide)
  have split := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + k at split
  have lo : 9 ≤ k := by omega
  have right := by_family (entry k).members free left k rfl
    (fun _ legal eq => TailDictionary.contains legal eq lo hi) (checked k lo hi)
  have whole := count_append s 0 45 45
  change count s 0 90 = count s 0 45 + count s 45 45 at whole
  omega

end Erdos142Interval90.PackedLeft.Full

namespace FourTermInterval
theorem opposite22 {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 22) : count s 45 45 ≤ 18 := by
  have bound := Erdos142Interval90.PackedLeft.Full.exact_twenty_two free left
  have split := count_append s 0 45 45
  change count s 0 90 = count s 0 45 + count s 45 45 at split
  omega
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
end OMA.Erdos142P22

open OMA.Erdos142P22.FourTermInterval OMA.Erdos142P22.FourAP90 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2.H2 := by
  intro T inside free
  let s := selected T
  have legal : Free s 90 := selected_free free 90
  obtain ⟨left,right⟩ := half_counts inside
  change count s 0 45 = _ at left
  change count s 45 45 = _ at right
  change max (T.filter (fun i => i ≤ 45)).card (T.filter (fun i => ¬ i ≤ 45)).card = 22 →
    min (T.filter (fun i => i ≤ 45)).card (T.filter (fun i => ¬ i ≤ 45)).card ≤ 18
  rw [←left,←right]
  intro high
  rcases le_total (count s 0 45) (count s 45 45) with lr | rl
  · rw [max_eq_right lr] at high
    rw [min_eq_left lr]
    have swapL : count (backwards s) 0 45 = count s 45 45 := backwards_count s 0 45 (by decide)
    have swapR : count (backwards s) 45 45 = count s 0 45 := backwards_count s 45 45 (by decide)
    have opposite := OMA.Erdos142P22.FourTermInterval.opposite22 (backwards_free legal) (swapL.trans high)
    rwa [swapR] at opposite
  · rw [max_eq_left rl] at high
    rw [min_eq_right rl]
    exact OMA.Erdos142P22.FourTermInterval.opposite22 legal high

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

/-! Partition the 90-site interval into two 45-site halves, enumerate the denser half by suffix population, and bound its opposite by checking geometric interval and parity cuts. -/

namespace OMA.Erdos142P21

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

namespace Erdos142Interval90.LeftTwentyOne
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema
open Erdos142Interval90.RankedTails Erdos142Interval90.PackedLeft
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.TruthColumns

/-- Check the 22-site prefix for a fixed rank of the 23-site suffix. -/
def checkRank (test : Nat → Bool) (k : Nat) : Bool :=
  let p := PhysicalTailPool.family k
  visit p (rules p) test 22 0 (21-k) (2^p.length-1)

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

theorem rank_covers {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 21)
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
  apply visit_sound inside free tail (rules p) test _ 22 0 (21-k) _
    (by decide) _ (by omega) _ checked
  · intro front held yes
    exact finish _ (joined held tail) yes
  · intro i b
    simp at b
  · simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using inside

/-- Each rank is independently checkable and sufficient for the selections in its domain. -/
theorem covers {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 21)
    (test : Nat → Bool) {P : Prop} (finish : ∀ w, Known s w → test w = true → P)
    (checked : ∀ k, 8 ≤ k → k ≤ 14 → checkRank test k = true) : P := by
  let k := count s 22 23
  have front : count s 0 22 ≤ 13 := bound_sound ForwardCap44.all free 0 22 (by decide)
  have hi : k ≤ 14 := bound_sound ForwardCap44.all free 22 23 (by decide)
  have split := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + k at split
  exact rank_covers free left k rfl test finish (checked k (by omega) hi)

/-- A single closed Boolean check may be used in place of the seven rank receipts. -/
def checkAll (test : Nat → Bool) : Bool := (List.range' 8 7).all (checkRank test)

theorem all_covers {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 21)
    (test : Nat → Bool) {P : Prop} (finish : ∀ w, Known s w → test w = true → P)
    (checked : checkAll test = true) : P := by
  apply covers free left test finish
  intro k lo hi
  apply List.all_eq_true.mp checked k
  exact List.mem_range'_1.mpr ⟨lo,by omega⟩

end Erdos142Interval90.LeftTwentyOne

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
def pivot (on board : Nat) : Nat :=
  let unknown := ((board ^^^ (board &&& on)) >>> 45) % 2^45
  if unknown = 0 then 90 else 45 + Nat.log2 (unknown ^^^ (unknown &&& (unknown-1)))

end Erdos142Interval90.ImplicitTwelve

namespace Erdos142Interval90.IncrementalTwelve
open FourTermInterval Erdos142Interval90.PhysicalDecision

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

end Erdos142Interval90.IncrementalTwelve

namespace Erdos142Interval90
open FourTermInterval
def part (s : Nat → Bool) (b i : Nat) : Bool := s (2*i+b)

private theorem transfer {s : Nat → Bool} {x y : Nat} (h : s x = true) (eq : x = y) :
    s y = true := eq ▸ h

theorem part_free {s : Nat → Bool} {n b : Nat} (h : Free s (2*n)) (hb : b ≤ 1) :
    Free (part s b) n := by
  intro i d hd hl p q r t
  unfold part at p q r t
  exact h (2*i+b) (2*d) (by omega) (by omega) p
    (transfer q (by omega)) (transfer r (by omega)) (transfer t (by omega))

theorem count_split (s : Nat → Bool) (i n : Nat) :
    count s (2*i) (2*n) = count (part s 0) i n + count (part s 1) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change (if s (2*i) then 1 else 0) + ((if s (2*i+1) then 1 else 0) +
      count s (2*i+1+1) (2*n)) = ((if s (2*i) then 1 else 0) + count (part s 0) (i+1) n) +
      ((if s (2*i+1) then 1 else 0) + count (part s 1) (i+1) n)
    rw [show 2*i+1+1 = 2*(i+1) by omega, ih (i+1)]
    omega

end Erdos142Interval90

namespace Erdos142Interval90.ShortCapacity
open FourTermInterval FourTermInterval.Capped FourTermInterval.GroupedMask

def layouts : List (List Nat) :=
  [[11,12],[12,11],[5,12,6],[6,12,5],[8,8,7],[11,11,1],[12,10,1],[10,12,1],[5,12,5,1]]

def ceiling (m : Nat) := if m < 2^22 then 13 else 14

def value (m : Nat) : List (List Nat) → Nat
  | [] => ceiling m
  | p :: ps => min (cost DirectTwelve.cap m 0 p) (value m ps)

private theorem initial (m : Nat) : Local 23 m (ceiling m) := by
  intro s free held
  by_cases small : m < 2^22
  · have off : m.testBit 22 = false := Nat.testBit_lt_two_pow small
    have last : s 22 = false := by
      cases h : s 22 with
      | false => rfl
      | true => exact False.elim (Bool.noConfusion ((held 22 (by decide) h).symm.trans off))
    have total := count_append s 0 22 1
    have bound : count s 0 22 ≤ 13 := bound_sound ForwardCap44.all free 0 22 (by decide)
    change count s 0 23 = count s 0 22 + ((if s 22 then 1 else 0) + 0) at total
    simp [last] at total
    rw [ceiling, if_pos small]
    omega
  · simpa only [ceiling,if_neg small] using
      (show count s 0 23 ≤ 14 from bound_sound ForwardCap44.all free 0 23 (by decide))

private theorem from_layouts (m : Nat) (ps : List (List Nat))
    (valid : ps.all (fun p => decide (p.sum = 23) && p.all (fun k => decide (k ≤ 12))) = true) : Local 23 m (value m ps) := by
  induction ps with
  | nil => exact initial m
  | cons p ps ih =>
    intro s free held
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at valid
    have width := valid.1.1
    have small (k : Nat) (hk : k ∈ p) : k ≤ 12 :=
      of_decide_eq_true (List.all_eq_true.mp valid.1.2 k hk)
    have bound := partition_upper (word := m) DirectTwelve.upper free p 0 small (by omega)
      (fun j _ hi on => held j (by omega) on)
    apply Nat.le_min.mpr
    exact ⟨by simpa only [width] using bound,
      ih valid.2 s free held⟩

def cap (m : Nat) := value m layouts

theorem upper : Oracle 23 cap :=
  fun m _ => from_layouts m layouts (by decide)

end Erdos142Interval90.ShortCapacity

namespace Erdos142Interval90.ImplicitNineteen
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open Erdos142Interval90.PhysicalDecision (Known)
open Erdos142Interval90.ImplicitTwelve (Supports supported permitted pivot)
open Erdos142Interval90.IncrementalTwelve (History Valid insert ahead ahead_clear valid_insert fromWord fromWord_valid)

/-- Mask of a physical residue class inside the selected part of the right half. -/
def residue (board b start n : Nat) : Nat := mask (part board.testBit b) start n

private theorem residue_upper {cap : Nat → Nat} (oracle : Oracle 23 cap)
    {s : Nat → Bool} {board b start n : Nat} (free : Free s 90) (support : Supports s board)
    (parity : b ≤ 1) (fits : start+n ≤ 45) (small : n ≤ 23) :
    count (part s b) start n ≤ cap (residue board b start n) := by
  let w := residue board b start n
  let t := fun j => part s b (start+j)
  have parent : Free (part s b) 45 := part_free free parity
  have legal : Free t n := by
    intro a d pos room p0 p1 p2 p3
    exact parent (start+a) d pos (by omega) p0
      (by simpa only [t,Nat.add_assoc] using p1)
      (by simpa only [t,Nat.add_assoc] using p2)
      (by simpa only [t,Nat.add_assoc] using p3)
  have available (i : Nat) (_ : 0 ≤ i) (hi : i < 0+n) (on : t i = true) : w.testBit i = true := by
    have bit := mask_testBit (part board.testBit b) start n i (by omega)
    exact bit.trans (support (2*(start+i)+b) (by omega) on)
  have bound := block_upper (start := 0) (length := n) (word := w)
      oracle legal (by omega) small available
  have size : w < 2^n := TruthColumns.mask_bounded _ _ _
  have eq : block w 0 n = w := by simp [block,Nat.mod_eq_of_lt size]
  rw [eq] at bound
  simpa only [t,count_translate,Nat.add_zero] using bound

def packs (cap : Nat → Nat) (board : Nat) : Bool :=
  (decide (cost cap board 45 [22,23] ≤ 19) ||
   decide (cost cap board 45 [23,22] ≤ 19)) ||
  decide (cap (residue board 1 22 23) + cap (residue board 0 23 22) ≤ 19)

private theorem pack_sound {cap : Nat → Nat} (oracle : Oracle 23 cap) {s : Nat → Bool} {board : Nat}
    (free : Free s 90) (support : Supports s board) (ok : packs cap board = true) :
    count s 45 45 ≤ 19 := by
  have linear (parts : List Nat) (sum : parts.sum = 45) (small : ∀ k ∈ parts, k ≤ 23) :
      count s 45 45 ≤ cost cap board 45 parts := by
    have h := partition_upper (word := board) oracle free parts 45 small (by omega)
      (fun i _ hi on => support i (by omega) on)
    simpa only [sum] using h
  simp only [packs, Bool.or_eq_true] at ok
  rcases ok with contiguous | parity
  · rcases contiguous with a | b
    · exact Nat.le_trans (linear [22,23] (by decide) (by simp)) (of_decide_eq_true a)
    · exact Nat.le_trans (linear [23,22] (by decide) (by simp)) (of_decide_eq_true b)
  · have a := residue_upper (b:=1) (start:=22) (n:=23) oracle free support (by decide) (by decide) (by decide)
    have b := residue_upper (b:=0) (start:=23) (n:=22) oracle free support (by decide) (by decide) (by decide)
    have split : count s 46 44 = count (part s 0) 23 22 + count (part s 1) 23 22 := count_split s 23 22
    have odd : count (part s 1) 22 23 = (if s 45 then 1 else 0) + count (part s 1) 23 22 := rfl
    have front : count s 45 45 = (if s 45 then 1 else 0) + count s 46 44 := rfl
    have low := of_decide_eq_true parity
    omega

def check (cap : Nat → Nat) : Nat → Nat → Nat → History → Bool
  | 0, _, board, _ => packs cap board
  | fuel+1, on, board, h =>
    let j := pivot on board
    let next := on ||| 2^j
    let blocked := ahead h j
    packs cap board || (decide (j < 90) && check cap fuel on (board ^^^ 2^j) h &&
      check cap fuel next (board ^^^ (board &&& blocked)) (insert h j))

theorem checked {cap : Nat → Nat} (oracle : Oracle 23 cap) {s : Nat → Bool} (free : Free s 90) (fuel on board : Nat) (h : History)
    (held : Known s on) (support : Supports s board) (hist : Valid h s)
    (ok : check cap fuel on board h = true) : count s 45 45 ≤ 19 := by
  induction fuel generalizing on board h with
  | zero => exact pack_sound oracle free support ok
  | succ n ih =>
    let j := pivot on board
    change (packs cap board || (decide (j < 90) && check cap n on (board ^^^ 2^j) h &&
      check cap n (on ||| 2^j) (board ^^^ (board &&& ahead h j)) (insert h j))) = true at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with leaf | ⟨⟨inside,no⟩,yes⟩
    · exact pack_sound oracle free support leaf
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

def good (cap : Nat → Nat) (word : Nat) : Bool := check cap 45 word (permitted word) (fromWord word 45)

theorem good_sound {cap : Nat → Nat} (oracle : Oracle 23 cap) {s : Nat → Bool} {word : Nat} (free : Free s 90) (held : Known s word)
    (ok : good cap word = true) : count s 45 45 ≤ 19 :=
  checked oracle free 45 word (permitted word) (fromWord word 45) held
    (ImplicitTwelve.supported free held) (fromWord_valid held 45) ok

end Erdos142Interval90.ImplicitNineteen

namespace Erdos142Interval90.WholeRight21
open FourTermInterval Erdos142Interval90.LeftTwentyOne

def rightOK := ImplicitNineteen.good ShortCapacity.cap

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem rank8 : checkRank rightOK 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem rank9 : checkRank rightOK 9 = true := by decide +kernel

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

theorem all_ranks (k : Nat) (lo : 8 ≤ k) (hi : k ≤ 14) : checkRank rightOK k = true := by
  have cases : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rank8
  · exact rank9
  · exact rank10
  · exact rank11
  · exact rank12
  · exact rank13
  · exact rank14

end Erdos142Interval90.WholeRight21

namespace FourTermInterval
theorem opposite21 {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 21) : count s 45 45 ≤ 19 :=
  Erdos142Interval90.LeftTwentyOne.covers free left Erdos142Interval90.WholeRight21.rightOK
    (fun _ held ok => Erdos142Interval90.ImplicitNineteen.good_sound
      Erdos142Interval90.ShortCapacity.upper free held ok)
    Erdos142Interval90.WholeRight21.all_ranks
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
end OMA.Erdos142P21

open OMA.Erdos142P21.FourTermInterval OMA.Erdos142P21.FourAP90 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2.H1 := by
  intro T inside free
  let s := selected T
  have legal : Free s 90 := selected_free free 90
  obtain ⟨left,right⟩ := half_counts inside
  change count s 0 45 = _ at left
  change count s 45 45 = _ at right
  change max (T.filter (fun i => i ≤ 45)).card (T.filter (fun i => ¬ i ≤ 45)).card = 21 →
    min (T.filter (fun i => i ≤ 45)).card (T.filter (fun i => ¬ i ≤ 45)).card ≤ 19
  rw [←left,←right]
  intro high
  rcases le_total (count s 0 45) (count s 45 45) with lr | rl
  · rw [max_eq_right lr] at high
    rw [min_eq_left lr]
    have swapL : count (backwards s) 0 45 = count s 45 45 := backwards_count s 0 45 (by decide)
    have swapR : count (backwards s) 45 45 = count s 0 45 := backwards_count s 45 45 (by decide)
    have opposite := OMA.Erdos142P21.FourTermInterval.opposite21 (backwards_free legal) (swapL.trans high)
    rwa [swapR] at opposite
  · rw [max_eq_left rl] at high
    rw [min_eq_right rl]
    exact OMA.Erdos142P21.FourTermInterval.opposite21 legal high

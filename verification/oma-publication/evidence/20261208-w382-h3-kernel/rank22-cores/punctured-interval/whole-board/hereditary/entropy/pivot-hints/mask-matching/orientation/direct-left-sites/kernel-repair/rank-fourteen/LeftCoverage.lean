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

#print axioms OMA.Erdos142P23Suffix.FourTermInterval.ForwardCap44.all
#print axioms OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalDecision.forbidden_clear
#print axioms OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalTailPool.family_contains
#print axioms OMA.Erdos142P23Suffix.Erdos142Interval90.LeftTwentyThree.rank_covers

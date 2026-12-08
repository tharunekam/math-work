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

/-- Indicator of physical site occupancy. -/
private def occ (s : Nat → Bool) (i : Nat) : Nat := if s i then 1 else 0

private theorem four_sum {s : Nat → Bool} (free : Free s 90)
    (a d : Nat) (step : 0 < d) (inside : a + 3*d < 90) :
    occ s a + occ s (a+d) + occ s (a+2*d) + occ s (a+3*d) ≤ 3 := by
  have exclude := free a d step inside
  cases h₀ : s a <;> cases h₁ : s (a+d) <;> cases h₂ : s (a+2*d) <;>
    cases h₃ : s (a+3*d) <;> simp_all [occ]

/-- These sixteen occupied sites force the opposite 45-site half to have at most 17 points.
In conventional one-based coordinates they are 5,6,8,10,21,22,25,26,32,33,34,37,39,42,44,45. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem sixteen_site_opposite_at_most_seventeen {s : Nat → Bool} (free : Free s 90)
    (held : ∀ i, (28945985569456 : Nat).testBit i = true → s i = true) :
    count s 45 45 ≤ 17 := by
  have present4 : s 4 = true := held 4 (by decide +kernel)
  have present5 : s 5 = true := held 5 (by decide +kernel)
  have present7 : s 7 = true := held 7 (by decide +kernel)
  have present9 : s 9 = true := held 9 (by decide +kernel)
  have present20 : s 20 = true := held 20 (by decide +kernel)
  have present21 : s 21 = true := held 21 (by decide +kernel)
  have present24 : s 24 = true := held 24 (by decide +kernel)
  have present25 : s 25 = true := held 25 (by decide +kernel)
  have present31 : s 31 = true := held 31 (by decide +kernel)
  have present32 : s 32 = true := held 32 (by decide +kernel)
  have present33 : s 33 = true := held 33 (by decide +kernel)
  have present36 : s 36 = true := held 36 (by decide +kernel)
  have present38 : s 38 = true := held 38 (by decide +kernel)
  have present41 : s 41 = true := held 41 (by decide +kernel)
  have present43 : s 43 = true := held 43 (by decide +kernel)
  have present44 : s 44 = true := held 44 (by decide +kernel)
  have absent45 : s 45 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 24 7 (by decide) (by decide) present24 present31 present38 h
  have absent46 : s 46 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 31 5 (by decide) (by decide) present31 present36 present41 h
  have absent47 : s 47 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 38 3 (by decide) (by decide) present38 present41 present44 h
  have absent48 : s 48 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 33 5 (by decide) (by decide) present33 present38 present43 h
  have absent49 : s 49 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 25 8 (by decide) (by decide) present25 present33 present41 h
  have absent50 : s 50 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 32 6 (by decide) (by decide) present32 present38 present44 h
  have absent51 : s 51 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 21 10 (by decide) (by decide) present21 present31 present41 h
  have absent52 : s 52 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 4 16 (by decide) (by decide) present4 present20 present36 h
  have absent54 : s 54 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 21 11 (by decide) (by decide) present21 present32 present43 h
  have absent55 : s 55 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 4 17 (by decide) (by decide) present4 present21 present38 h
  have absent56 : s 56 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 20 12 (by decide) (by decide) present20 present32 present44 h
  have absent57 : s 57 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 9 16 (by decide) (by decide) present9 present25 present41 h
  have absent58 : s 58 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 7 17 (by decide) (by decide) present7 present24 present41 h
  have absent61 : s 61 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 7 18 (by decide) (by decide) present7 present25 present43 h
  have absent62 : s 62 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 5 19 (by decide) (by decide) present5 present24 present43 h
  have absent64 : s 64 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact free 4 20 (by decide) (by decide) present4 present24 present44 h
  have unit4 : occ s 4 = 1 := by simp [occ, present4]
  have unit5 : occ s 5 = 1 := by simp [occ, present5]
  have unit7 : occ s 7 = 1 := by simp [occ, present7]
  have unit9 : occ s 9 = 1 := by simp [occ, present9]
  have unit20 : occ s 20 = 1 := by simp [occ, present20]
  have unit21 : occ s 21 = 1 := by simp [occ, present21]
  have unit24 : occ s 24 = 1 := by simp [occ, present24]
  have unit25 : occ s 25 = 1 := by simp [occ, present25]
  have unit31 : occ s 31 = 1 := by simp [occ, present31]
  have unit32 : occ s 32 = 1 := by simp [occ, present32]
  have unit33 : occ s 33 = 1 := by simp [occ, present33]
  have unit36 : occ s 36 = 1 := by simp [occ, present36]
  have unit38 : occ s 38 = 1 := by simp [occ, present38]
  have unit41 : occ s 41 = 1 := by simp [occ, present41]
  have unit43 : occ s 43 = 1 := by simp [occ, present43]
  have unit44 : occ s 44 = 1 := by simp [occ, present44]
  have zero45 : occ s 45 = 0 := by simp [occ, absent45]
  have zero46 : occ s 46 = 0 := by simp [occ, absent46]
  have zero47 : occ s 47 = 0 := by simp [occ, absent47]
  have zero48 : occ s 48 = 0 := by simp [occ, absent48]
  have zero49 : occ s 49 = 0 := by simp [occ, absent49]
  have zero50 : occ s 50 = 0 := by simp [occ, absent50]
  have zero51 : occ s 51 = 0 := by simp [occ, absent51]
  have zero52 : occ s 52 = 0 := by simp [occ, absent52]
  have zero54 : occ s 54 = 0 := by simp [occ, absent54]
  have zero55 : occ s 55 = 0 := by simp [occ, absent55]
  have zero56 : occ s 56 = 0 := by simp [occ, absent56]
  have zero57 : occ s 57 = 0 := by simp [occ, absent57]
  have zero58 : occ s 58 = 0 := by simp [occ, absent58]
  have zero61 : occ s 61 = 0 := by simp [occ, absent61]
  have zero62 : occ s 62 = 0 := by simp [occ, absent62]
  have zero64 : occ s 64 = 0 := by simp [occ, absent64]
  have ap0 : occ s 2 + occ s 31 + occ s 60 + occ s 89 ≤ 3 := four_sum free 2 29 (by decide) (by decide)
  have ap1 : occ s 4 + occ s 32 + occ s 60 + occ s 88 ≤ 3 := four_sum free 4 28 (by decide) (by decide)
  have ap2 : occ s 5 + occ s 32 + occ s 59 + occ s 86 ≤ 3 := four_sum free 5 27 (by decide) (by decide)
  have ap3 : occ s 7 + occ s 33 + occ s 59 + occ s 85 ≤ 3 := four_sum free 7 26 (by decide) (by decide)
  have ap4 : occ s 21 + occ s 43 + occ s 65 + occ s 87 ≤ 3 := four_sum free 21 22 (by decide) (by decide)
  have ap5 : occ s 33 + occ s 43 + occ s 53 + occ s 63 ≤ 3 := four_sum free 33 10 (by decide) (by decide)
  have tail20 := Capped.bound_sound cap24 free 65 20 (by decide)
  change count s 65 20 ≤ 12 at tail20
  have tail24 := Capped.bound_sound cap24 free 66 24 (by decide)
  change count s 66 24 ≤ 14 at tail24
  have combined : (occ s 2 + occ s 31 + occ s 60 + occ s 89) + (occ s 4 + occ s 32 + occ s 60 + occ s 88) + (occ s 5 + occ s 32 + occ s 59 + occ s 86) + (occ s 7 + occ s 33 + occ s 59 + occ s 85) + (occ s 21 + occ s 43 + occ s 65 + occ s 87) + 2 * (occ s 33 + occ s 43 + occ s 53 + occ s 63) + count s 65 20 + count s 66 24 ≤ 47 := by omega
  have expandedWhole : count s 45 45 = occ s 45 + (occ s 46 + (occ s 47 + (occ s 48 + (occ s 49 + (occ s 50 + (occ s 51 + (occ s 52 + (occ s 53 + (occ s 54 + (occ s 55 + (occ s 56 + (occ s 57 + (occ s 58 + (occ s 59 + (occ s 60 + (occ s 61 + (occ s 62 + (occ s 63 + (occ s 64 + (occ s 65 + (occ s 66 + (occ s 67 + (occ s 68 + (occ s 69 + (occ s 70 + (occ s 71 + (occ s 72 + (occ s 73 + (occ s 74 + (occ s 75 + (occ s 76 + (occ s 77 + (occ s 78 + (occ s 79 + (occ s 80 + (occ s 81 + (occ s 82 + (occ s 83 + (occ s 84 + (occ s 85 + (occ s 86 + (occ s 87 + (occ s 88 + (occ s 89 + (0))))))))))))))))))))))))))))))))))))))))))))) := rfl
  have expanded20 : count s 65 20 = occ s 65 + (occ s 66 + (occ s 67 + (occ s 68 + (occ s 69 + (occ s 70 + (occ s 71 + (occ s 72 + (occ s 73 + (occ s 74 + (occ s 75 + (occ s 76 + (occ s 77 + (occ s 78 + (occ s 79 + (occ s 80 + (occ s 81 + (occ s 82 + (occ s 83 + (occ s 84 + (0)))))))))))))))))))) := rfl
  have expanded24 : count s 66 24 = occ s 66 + (occ s 67 + (occ s 68 + (occ s 69 + (occ s 70 + (occ s 71 + (occ s 72 + (occ s 73 + (occ s 74 + (occ s 75 + (occ s 76 + (occ s 77 + (occ s 78 + (occ s 79 + (occ s 80 + (occ s 81 + (occ s 82 + (occ s 83 + (occ s 84 + (occ s 85 + (occ s 86 + (occ s 87 + (occ s 88 + (occ s 89 + (0)))))))))))))))))))))))) := rfl
  have balance : (occ s 2 + occ s 31 + occ s 60 + occ s 89) + (occ s 4 + occ s 32 + occ s 60 + occ s 88) + (occ s 5 + occ s 32 + occ s 59 + occ s 86) + (occ s 7 + occ s 33 + occ s 59 + occ s 85) + (occ s 21 + occ s 43 + occ s 65 + occ s 87) + 2 * (occ s 33 + occ s 43 + occ s 53 + occ s 63) + count s 65 20 + count s 66 24 = 13 + 2 * count s 45 45 + occ s 2 := by
    rw [expandedWhole, expanded20, expanded24]
    omega
  omega

end FourTermInterval.Portable23
end OMA.Erdos142P23

#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.sixteen_site_opposite_at_most_seventeen

import Std

/-! Generate all 23-site capacity scores from the physical 4-AP constraints by subset closure. -/
namespace OMA.Erdos142GeneratedCapacity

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

namespace Erdos142Interval90.ImplicitTwelve
def Supports (s : Nat → Bool) (word : Nat) : Prop :=
  ∀ i, i < 90 → s i = true → word.testBit i = true
end Erdos142Interval90.ImplicitTwelve

namespace Erdos142Interval90.SupersetPlanes
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.TruthColumns

/-- Expand one truth plane along coordinate j of its physical word index. -/
def grow (width j plane : Nat) : Nat :=
  plane ||| ((plane <<< 2^j) &&& column width j)

def closure (width source : Nat) : Nat → Nat
  | 0 => source
  | j+1 => grow width j (closure width source j)

private theorem mask_congr (s t : Nat → Bool) (a n : Nat)
    (same : ∀ i < n, s (a+i) = t (a+i)) : mask s a n = mask t a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h := same 0 (by omega)
    simp only [Nat.add_zero] at h
    have tail := ih (a+1) (fun i hi => by
      simpa only [Nat.add_assoc] using same (1+i) (by omega))
    simp only [mask,h,tail]

private theorem mask_insert (s t : Nat → Bool) (a n j : Nat) (room : j < n)
    (same : ∀ i < n, i ≠ j → s (a+i) = t (a+i))
    (off : s (a+j) = false) (on : t (a+j) = true) :
    mask t a n = mask s a n + 2^j := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      simp only [Nat.add_zero] at off on
      have tail := mask_congr s t (a+1) n (fun i hi => by
        simpa only [Nat.add_assoc] using same (1+i) (by omega) (by omega))
      simp [mask,off,on,tail,Nat.add_comm]
    | succ j =>
      have first := same 0 (by omega) (by omega)
      simp only [Nat.add_zero] at first
      have plus (i : Nat) : a+1+i=a+(i+1) := by omega
      have step := ih (a+1) j (by omega) (fun i hi different => by
        simpa only [plus] using same (i+1) (by omega) (by omega))
        (by simpa only [plus] using off) (by simpa only [plus] using on)
      rw [mask,mask,first,step,Nat.pow_succ]
      omega

/-- First k sites of the support, remaining sites of the original witness. -/
private def mix (s : Nat → Bool) (m k i : Nat) : Bool := if i < k then m.testBit i else s i

private theorem partial_hit {s : Nat → Bool} (n m source : Nat)
    (supported : ∀ i < n, s i = true → m.testBit i = true)
    (initial : source.testBit (mask s 0 n) = true) (k : Nat) (room : k ≤ n) :
    (closure n source k).testBit (mask (mix s m k) 0 n) = true := by
  induction k with
  | zero => simpa [closure,mix] using initial
  | succ k ih =>
    have step : k < n := by omega
    have old := ih (by omega)
    have other (i : Nat) (ne : i ≠ k) :
        mix s m k i = mix s m (k+1) i := by
      by_cases lo : i < k
      · simp [mix,lo,show i<k+1 by omega]
      · simp [mix,lo,show ¬i<k+1 by omega]
    simp only [closure,grow,Nat.testBit_or,Bool.or_eq_true]
    by_cases equal : s k = m.testBit k
    · left
      have agrees : mix s m k = mix s m (k+1) := by
        funext i
        by_cases e : i=k
        · subst i
          simpa [mix] using equal
        · exact other i e
      simpa only [agrees] using old
    · right
      have off : s k = false := by
        cases h : s k
        · rfl
        · exact False.elim (equal (h.trans (supported k step h).symm))
      have on : m.testBit k = true := by
        cases h : m.testBit k
        · exact False.elim (equal (off.trans h.symm))
        · rfl
      let a := mask (mix s m k) 0 n
      let b := mask (mix s m (k+1)) 0 n
      have raised : b = a + 2^k := mask_insert _ _ 0 n k step
        (fun i _ ne => by simpa only [Nat.zero_add] using other i ne)
        (by simpa [mix] using off) (by simpa [mix] using on)
      have digit : b.testBit k = true := by
        rw [show b = mask (mix s m (k+1)) 0 n from rfl,mask_testBit _ _ _ _ step]
        simp [mix,on]
      change ((closure n source k <<< 2^k) &&& column n k).testBit b = true
      rw [Nat.testBit_and,Bool.and_eq_true]
      constructor
      · rw [Nat.testBit_shiftLeft,raised]
        simpa only [Nat.add_sub_cancel,show decide (a+2^k ≥ 2^k)=true from
          decide_eq_true (by omega),Bool.true_and] using old
      · rw [column_get n k b step (mask_bounded _ _ _)]
        exact digit

/-- Every physical witness also occurs at its allowed support after the n closure sweeps. -/
theorem closure_contains {s : Nat → Bool} (n m source : Nat) (within : m < 2^n)
    (supported : ∀ i < n, s i = true → m.testBit i = true)
    (initial : source.testBit (mask s 0 n) = true) :
    (closure n source n).testBit m = true := by
  have result := partial_hit n m source supported initial n (by omega)
  have exactMask : mask (mix s m n) 0 n = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases small : i < n
    · rw [mask_testBit _ _ _ _ small]
      simp [mix,small]
    · have le : 2^n ≤ 2^i := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_bounded _ _ _) le),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le within le)]
  simpa only [exactMask] using result

def rankPlane (n k : Nat) := closure n (validMasks n k) n

theorem rank_contains {s : Nat → Bool} (n m k : Nat) (within : m < 2^n)
    (free : Free s n) (size : count s 0 n = k)
    (supported : ∀ i < n, s i = true → m.testBit i = true) :
    (rankPlane n k).testBit m = true :=
  closure_contains n m _ within supported (valid_member free size)

end Erdos142Interval90.SupersetPlanes

namespace Erdos142Interval90.PhysicalScore
open FourTermInterval FourTermInterval.Capped FourTermInterval.GroupedMask
open Erdos142Interval90.SupersetPlanes

/-- Four simultaneous Boolean truth planes store the binary digits of a score. -/
structure Digits where
  one : Nat
  two : Nat
  four : Nat
  eight : Nat

def zero : Digits := ⟨0,0,0,0⟩

def read (p : Digits) (w : Nat) :=
  (if p.one.testBit w then 1 else 0) + 2*((if p.two.testBit w then 1 else 0) +
  2*((if p.four.testBit w then 1 else 0) + 2*(if p.eight.testBit w then 1 else 0)))

private def changeDigit (mark : Nat) (bit : Bool) (previous : Nat) : Nat :=
  if bit then previous ||| mark else previous ^^^ (previous &&& mark)

def write (p : Digits) (mark k : Nat) : Digits :=
  ⟨changeDigit mark (k.testBit 0) p.one,changeDigit mark (k.testBit 1) p.two,
   changeDigit mark (k.testBit 2) p.four,changeDigit mark (k.testBit 3) p.eight⟩

private theorem change_at (mark : Nat) (bit : Bool) (previous w : Nat) :
    (changeDigit mark bit previous).testBit w =
      if mark.testBit w then bit else previous.testBit w := by
  cases bit <;> cases h : mark.testBit w <;> cases q : previous.testBit w <;>
    simp [changeDigit,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,h,q]

private theorem recover (k : Nat) (small : k < 16) :
    (if k.testBit 0 then 1 else 0) + 2*((if k.testBit 1 then 1 else 0) +
    2*((if k.testBit 2 then 1 else 0) + 2*(if k.testBit 3 then 1 else 0))) = k := by
  have options : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨
      k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 := by omega
  rcases options with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> decide

theorem write_at (p : Digits) (mark k w : Nat) (small : k < 16) :
    read (write p mark k) w = if mark.testBit w then k else read p w := by
  cases h : mark.testBit w
  · simp [read,write,change_at,h]
  · simpa [read,write,change_at,h] using recover k small

/-- In increasing order, each marked rank replaces smaller scores. -/
def build (n : Nat) : Nat → Digits
  | 0 => zero
  | k+1 => write (build n k) (rankPlane n (k+1)) (k+1)

theorem reaches (n m limit k : Nat) (fits : limit < 16) (upto : k ≤ limit)
    (hit : (rankPlane n k).testBit m = true) : k ≤ read (build n limit) m := by
  induction limit with
  | zero => omega
  | succ limit ih =>
    rw [build,write_at _ _ _ _ fits]
    cases yes : (rankPlane n (limit+1)).testBit m
    · have different : k ≠ limit+1 := by
        intro same
        subst k
        exact Bool.noConfusion (hit.symm.trans yes)
      exact ih (by omega) (by omega)
    · exact upto

theorem upper23 (m : Nat) (inside : m < 2^23) :
    Local 23 m (read (build 23 14) m) := by
  intro s free support
  have hi : count s 0 23 ≤ 14 := bound_sound ForwardCap44.all free 0 23 (by decide)
  exact reaches 23 m 14 _ (by decide) hi (rank_contains 23 m _ inside free rfl support)

end Erdos142Interval90.PhysicalScore

namespace Erdos142Interval90.PhysicalScore
open FourTermInterval.GroupedMask

def low (p : Digits) (n : Nat) : Digits :=
  ⟨p.one % 2^n,p.two % 2^n,p.four % 2^n,p.eight % 2^n⟩

def high (p : Digits) (n : Nat) : Digits :=
  ⟨p.one >>> n,p.two >>> n,p.four >>> n,p.eight >>> n⟩

theorem low_at (p : Digits) (n i : Nat) (inside : i < n) : read (low p n) i = read p i := by
  simp [read,low,Nat.testBit_mod_two_pow,inside]

theorem high_at (p : Digits) (n i : Nat) : read (high p n) i = read p (n+i) := by
  simp only [read,high,Nat.testBit_shiftRight]

/-- Divide all four planes together, so each input page is copied only at its own tree depth. -/
def pages : Nat → Digits → Array Digits
  | 0,p => #[p]
  | depth+1,p =>
    let stride := 1024*2^depth
    pages depth (low p stride) ++ pages depth (high p stride)

theorem pages_size (depth : Nat) (p : Digits) : (pages depth p).size = 2^depth := by
  induction depth generalizing p with
  | zero => rfl
  | succ depth ih =>
    simp only [pages,Array.size_append,ih,Nat.pow_succ]
    omega

def slot (a : Array Digits) (q : Nat) : Digits := a[q]?.getD zero

theorem pages_at (depth : Nat) (p : Digits) (q r : Nat) (within : q < 2^depth) (lo : r < 1024) :
    read (slot (pages depth p) q) r = read p (1024*q+r) := by
  induction depth generalizing p q with
  | zero =>
    have only : q=0 := by simpa using within
    subst q
    simp [pages,slot]
  | succ depth ih =>
    let stride := 1024*2^depth
    have power : 2^(depth+1) = 2^depth*2 := Nat.pow_succ 2 depth
    change read (slot (pages depth (low p stride) ++ pages depth (high p stride)) q) r =
      read p (1024*q+r)
    by_cases small : q < 2^depth
    · have bound : q < (pages depth (low p stride)).size := by simpa only [pages_size] using small
      rw [slot,Array.getElem?_append_left bound]
      change read (slot (pages depth (low p stride)) q) r = _
      rw [ih _ q small,low_at]
      dsimp [stride]
      omega
    · have large : (pages depth (low p stride)).size ≤ q := by rw [pages_size]; omega
      rw [slot,Array.getElem?_append_right large,pages_size]
      change read (slot (pages depth (high p stride)) (q-2^depth)) r = _
      rw [ih _ (q-2^depth) (by omega),high_at]
      congr 1
      dsimp [stride]
      omega

/-- 8,192 generated pages. Each contains four 1,024-bit score planes. -/
def bank23 := pages 13 (build 23 14)

def cap23 (w : Nat) := read (slot bank23 (w/1024)) (w%1024)

theorem cap23_upper (w : Nat) (inside : w < 2^23) : Local 23 w (cap23 w) := by
  have q : w/1024 < 2^13 := by
    change w/1024 < 8192
    change w < 8388608 at inside
    omega
  have r : w%1024 < 1024 := Nat.mod_lt _ (by decide)
  have readout := pages_at 13 (build 23 14) (w/1024) (w%1024) q r
  have total : 1024*(w/1024)+(w%1024)=w := Nat.div_add_mod _ _
  change Local 23 w (read (slot (pages 13 (build 23 14)) (w/1024)) (w%1024))
  rw [readout,total]
  exact upper23 w inside


end Erdos142Interval90.PhysicalScore

namespace Erdos142Interval90.PhysicalScore
open FourTermInterval FourTermInterval.GroupedMask Erdos142Interval90.ImplicitTwelve

theorem oracle : Oracle 23 cap23 := cap23_upper

def pair (board goal : Nat) : Bool :=
  decide (cap23 (block board 45 22) + cap23 (block board 67 23) ≤ goal)

theorem pair_sound {s : Nat → Bool} {board goal : Nat} (free : Free s 90)
    (support : Supports s board) (yes : pair board goal = true) : count s 45 45 ≤ goal := by
  have a := block_upper (start:=45) (length:=22) (word:=board) oracle free (by decide) (by decide)
    (fun i _ hi on => support i (by omega) on)
  have b := block_upper (start:=67) (length:=23) (word:=board) oracle free (by decide) (by decide)
    (fun i _ hi on => support i (by omega) on)
  have sum := count_append s 45 22 23
  change count s 45 45 = count s 45 22 + count s 67 23 at sum
  have c : cap23 (block board 45 22) + cap23 (block board 67 23) ≤ goal := of_decide_eq_true yes
  omega

end Erdos142Interval90.PhysicalScore

end OMA.Erdos142GeneratedCapacity

#print axioms OMA.Erdos142GeneratedCapacity.Erdos142Interval90.PhysicalScore.pair_sound

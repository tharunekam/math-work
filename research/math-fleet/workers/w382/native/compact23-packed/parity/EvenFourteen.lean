import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-! Classify 23-point left halves with 14 occupied even sites, and bound their right halves. -/

namespace OMA.Erdos142Physical

namespace FourTermInterval

/-- No nonconstant four-term progression of chosen indices in the half-open interval. -/
def Free (chosen : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 3*d < n →
    chosen a = true → chosen (a+d) = true → chosen (a+2*d) = true →
    chosen (a+3*d) = true → False

def count (chosen : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => (if chosen i then 1 else 0) + count chosen (i+1) left

/-- Counting chosen positions over adjacent half-open intervals adds their counts. -/
theorem count_append (chosen : Nat → Bool) (start width tail : Nat) :
    count chosen start (width + tail) =
      count chosen start width + count chosen (start + width) tail := by
  induction width generalizing start with
  | zero => simp [count]
  | succ width ih =>
    rw [Nat.succ_add, count, count, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 width]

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
end OMA.Erdos142Physical

namespace OMA.Erdos142Even14

open OMA.Erdos142Physical.FourTermInterval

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

theorem count_le (chosen : Nat → Bool) (i left : Nat) : count chosen i left ≤ left := by
  induction left generalizing i with
  | zero => simp [count]
  | succ left ih =>
    have h := ih (i+1)
    simp only [count]
    split <;> omega

/-- Search every subset which could still reach the requested size. -/
def search : Nat → Nat → List Nat → Nat → Bool
  | _, _, _, 0 => true
  | 0, _, _, _+1 => false
  | left+1, i, prior, need+1 =>
    decide (need ≤ left) &&
      ((allowed prior i && search left (i+1) (i::prior) need) ||
       search left (i+1) prior (need+1))

theorem search_complete {chosen : Nat → Bool} {n : Nat} (free : Free chosen n)
    (left i : Nat) (prior : List Nat) (need : Nat) (hi : i+left ≤ n)
    (hp : ∀ y ∈ prior, chosen y = true) (hn : need ≤ count chosen i left) :
    search left i prior need = true := by
  induction left generalizing i prior need with
  | zero =>
    have h : need = 0 := by simpa [count] using hn
    simp [h, search]
  | succ left ih =>
    cases need with
    | zero => simp [search]
    | succ k =>
      have bound := count_le chosen i (left+1)
      have enough : k ≤ left := by omega
      simp only [search, enough, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
      cases hc : chosen i with
      | false =>
        right
        apply ih (i+1) prior (k+1) (by omega) hp
        simpa [count, hc] using hn
      | true =>
        left
        refine ⟨allowed_of_free free (by omega) hc hp, ?_⟩
        apply ih (i+1) (i::prior) k (by omega)
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact hc
          · exact hp y hmem
        · simp only [count, hc, if_true] at hn
          omega

theorem upper_of_search {n k : Nat} (checked : search n 0 [] (k+1) = false)
    {chosen : Nat → Bool} (free : Free chosen n) : count chosen 0 n ≤ k := by
  by_cases h : count chosen 0 n ≤ k
  · exact h
  exfalso
  have impossible := search_complete free n 0 [] (k+1) (by omega) (by simp) (by omega)
  simp [checked] at impossible


/-- Little-endian encoding of a translated binary selection. -/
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


def part (s : Nat → Bool) (b i : Nat) : Bool := s (2*i+b)

/-- On an interval starting at 2i and containing 2n positions, the two residue
counts add to the original count. -/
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


theorem restricted {s : Nat → Bool} (free : Free s 45) (p n : Nat)
    (fits : ∀ j < n, 2*j+p < 45) : Free (part s p) n := by
  intro a d pos last h0 h1 h2 h3
  have room := fits _ last
  unfold part at h0 h1 h2 h3
  apply free (2*a+p) (2*d) (by omega) (by omega) h0
  · rwa [show 2*a+p+2*d = 2*(a+d)+p by omega]
  · rwa [show 2*a+p+2*(2*d) = 2*(a+2*d)+p by omega]
  · rwa [show 2*a+p+3*(2*d) = 2*(a+3*d)+p by omega]

theorem count_halves (s : Nat → Bool) :
    count s 0 45 = count (part s 0) 0 23 + count (part s 1) 0 22 := by
  have even : count s 0 44 = count (part s 0) 0 22 + count (part s 1) 0 22 :=
    count_split s 0 22
  have total := count_append s 0 44 1
  change count s 0 45 = count s 0 44 + ((if s 44 then 1 else 0) + 0) at total
  have added := count_append (part s 0) 0 22 1
  change count (part s 0) 0 23 = count (part s 0) 0 22 + ((if s 44 then 1 else 0) + 0) at added
  omega

/-- Points already included in the partial board, with their interval bounds. -/
def Known (s : Nat → Bool) (n word : Nat) : Prop :=
  ∀ i, word.testBit i = true → i < n ∧ s i = true

def aligned (w d : Nat) :=
  ((w &&& (w >>> d)) &&& (w >>> (2*d))) &&& (w >>> (3*d))

def clean (n w : Nat) : Bool :=
  (List.range' 1 ((n-1)/3)).all (fun d => aligned w d == 0)

theorem clean_of_known {n w : Nat} {s : Nat → Bool} (free : Free s n) (known : Known s n w) :
    clean n w = true := by
  apply List.all_eq_true.mpr
  intro d member
  have positive := (List.mem_range'_1.mp member).1
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro bad
  have shift (v j : Nat) : (v >>> j).testBit i = v.testBit (i+j) := by
    simp [Nat.testBit_shiftRight,Nat.add_comm]
  simp only [aligned,Nat.testBit_and,shift,Bool.and_eq_true] at bad
  obtain ⟨⟨⟨x,y⟩,z⟩,t⟩ := bad
  exact free i d (by omega) (known _ t).1 (known _ x).2 (known _ y).2
    (known _ z).2 (known _ t).2

theorem extend_known {s : Nat → Bool} {n w j : Nat}
    (known : Known s n w) (fits : j < n) (on : s j = true) : Known s n (w ||| 2^j) := by
  intro i hit
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
  rcases hit with old | eq
  · exact known _ old
  · subst i
    exact ⟨fits,on⟩

def sites (code : Nat) : List Nat :=
  let a := code/32
  let d := code%32
  [a,a+d,a+2*d,a+3*d]

def residue (w c : Nat) := (sites c).filter (fun x => !w.testBit x)

def group (w code : Nat) : List Nat :=
  if 4096 ≤ code then [code-4096] else residue w code

def validGroup (n w code : Nat) : Bool :=
  if 4096 ≤ code then decide (code-4096<n)
  else decide (0<code%32 ∧ code/32+3*(code%32)<n ∧ (residue w code).length=2)

private theorem drop_one {s : Nat → Bool} {i : Nat} (xs : List Nat)
    (member : i ∈ xs) (off : s i = false) : xs.countP s < xs.length := by
  have upper : xs.countP s ≤ xs.length := List.countP_le_length
  by_contra h
  have equal : xs.countP s = xs.length := by omega
  have selected : s i = true := List.countP_eq_length.mp equal i member
  exact Bool.noConfusion (off.symm.trans selected)

theorem group_capacity {n w : Nat} {s : Nat → Bool} (free : Free s n)
    (fixed : Known s n w) {c : Nat} (valid : validGroup n w c = true) :
    (group w c).countP s ≤ 1 := by
  by_cases single : 4096 ≤ c
  · simp only [group,if_pos single,List.countP_cons,List.countP_nil]
    cases s (c-4096) <;> decide
  · have facts : 0<c%32 ∧ c/32+3*(c%32)<n ∧ (residue w c).length=2 := by
      simpa only [validGroup,if_neg single,decide_eq_true_eq] using valid
    have omission : ∃ i ∈ residue w c, s i = false := by
      by_contra! none
      have on (i : Nat) (member : i ∈ sites c) : s i = true := by
        cases hit : w.testBit i with
        | true => exact (fixed _ hit).2
        | false =>
          have inside : i ∈ residue w c := List.mem_filter.mpr ⟨member,by simp [hit]⟩
          cases h : s i with
          | true => rfl
          | false => exact False.elim (by simpa [h] using none i inside)
      exact free (c/32) (c%32) facts.1 facts.2.1
        (on _ (by simp [sites])) (on _ (by simp [sites])) (on _ (by simp [sites])) (on _ (by simp [sites]))
    obtain ⟨i,mem,off⟩ := omission
    have less := drop_one (residue w c) mem off
    simp only [group,if_neg single]
    omega

def slots (s : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | g::gs => g.countP s + slots s gs

theorem slots_flat (s : Nat → Bool) (gs : List (List Nat)) :
    slots s gs = (gs.flatten).countP s := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [slots,List.flatten_cons,List.countP_append,ih]

theorem slots_length (s : Nat → Bool) (gs : List (List Nat))
    (capacity : ∀ g ∈ gs, g.countP s ≤ 1) : slots s gs ≤ gs.length := by
  induction gs with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    have next := ih (fun t ht => capacity t (List.mem_cons_of_mem g ht))
    have head := capacity g (by simp)
    simp only [slots,List.length_cons]
    omega

/-- A matching edge supplies two exclusive choices. A singleton supplies one.
The count assumption skips a group only when the remaining groups can still
contain the requested population. Every insertion is tested on physical sites. -/
def traverse (n : Nat) (accept : Nat → Bool) : List (List Nat) → Nat → Nat → Bool
  | _, 0, w => accept w
  | [], _+1, _ => true
  | g::gs, k+1, w =>
    decide (gs.length < k) ||
    ((decide (gs.length = k) || traverse n accept gs (k+1) w) &&
     g.all (fun j => let v := w ||| 2^j; !clean n v || traverse n accept gs k v))

theorem traverse_sound {n : Nat} {s : Nat → Bool} (free : Free s n)
    (accept : Nat → Bool) (gs : List (List Nat)) (k w : Nat) (known : Known s n w)
    (capacity : ∀ g ∈ gs, g.countP s ≤ 1)
    (inside : ∀ g ∈ gs, ∀ i ∈ g, i < n)
    (enough : k ≤ slots s gs) (passed : traverse n accept gs k w = true) :
    ∃ v, Known s n v ∧ accept v = true := by
  induction gs generalizing k w with
  | nil =>
    have zero : k=0 := by simpa only [slots,Nat.le_zero] using enough
    subst k
    exact ⟨w,known,passed⟩
  | cons g gs ih =>
    cases k with
    | zero => exact ⟨w,known,passed⟩
    | succ k =>
      have small := capacity g (by simp)
      have remaining (x : List Nat) (hx : x ∈ gs) := capacity x (List.mem_cons_of_mem g hx)
      have within (x : List Nat) (hx : x ∈ gs) := inside x (List.mem_cons_of_mem g hx)
      have tailSize := slots_length s gs remaining
      simp only [slots] at enough
      have fits : ¬ gs.length < k := by omega
      simp only [traverse, fits, decide_false, Bool.false_or, Bool.and_eq_true] at passed
      by_cases any : ∃ j ∈ g, s j = true
      · obtain ⟨j,member,on⟩ := any
        have picked := extend_known known (inside g (by simp) j member) on
        have choice := List.all_eq_true.mp passed.2 j member
        have next : traverse n accept gs k (w ||| 2^j) = true := by
          simpa only [clean_of_known free picked, Bool.not_true, Bool.false_or] using choice
        exact ih k _ picked remaining within (by omega) next
      · have empty : g.countP s = 0 := by
          apply List.countP_eq_zero.mpr
          intro j h
          exact fun yes => any ⟨j,h,yes⟩
        have more : ¬ gs.length = k := by omega
        have next : traverse n accept gs (k+1) w = true := by
          simpa only [more,decide_false,Bool.false_or] using passed.1
        exact ih (k+1) _ known remaining within (by omega) next

def digits : Nat → Nat → List Nat
  | 0,_ => []
  | fuel+1,word => if word=0 then [] else word%8192 :: digits fuel (word/8192)

def evaluate (n fixed target : Nat) (positions : List Nat) (accept : Nat → Bool) (program : Nat) :=
  let cs := digits 90 program
  let gs := cs.map (group fixed)
  cs.all (validGroup n fixed) && decide (gs.flatten.Perm positions) &&
    traverse n accept gs target fixed

theorem evaluate_sound {s : Nat → Bool} {n fixed target : Nat} (free : Free s n)
    (known : Known s n fixed) {positions : List Nat} (inside : ∀ i ∈ positions, i<n)
    (enough : target ≤ positions.countP s) {accept : Nat → Bool} {program : Nat}
    (ok : evaluate n fixed target positions accept program = true) :
    ∃ v, Known s n v ∧ accept v = true := by
  let cs := digits 90 program
  let gs := cs.map (group fixed)
  change ((cs.all (validGroup n fixed) && decide (gs.flatten.Perm positions)) &&
    traverse n accept gs target fixed) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  apply traverse_sound free accept gs target fixed known _ _ _ ok.2
  · intro g member
    obtain ⟨c,belongs,rfl⟩ := List.mem_map.mp member
    exact group_capacity free known (List.all_eq_true.mp ok.1.1 c belongs)
  · intro g member i hit
    exact inside _ (ok.1.2.mem_iff.mp (List.mem_flatten.mpr ⟨g,member,hit⟩))
  · rw [slots_flat, List.Perm.countP_eq s ok.1.2]
    exact enough

def indexed (p start n : Nat) := (List.range' start n).map (fun j => 2*j+p)

theorem indexed_count (s : Nat → Bool) (p start n : Nat) :
    (indexed p start n).countP s = count (part s p) start n := by
  induction n generalizing start with
  | zero => simp [indexed,count]
  | succ n ih =>
    simp only [indexed,List.range'_succ,List.map_cons,List.countP_cons,count,part]
    change (indexed p (start+1) n).countP s + (if s (2*start+p) then 1 else 0) =
      (if s (2*start+p) then 1 else 0) + count (part s p) (start+1) n
    rw [ih]
    exact Nat.add_comm _ _

theorem natural_count (s : Nat → Bool) (start n : Nat) :
    (List.range' start n).countP s = count s start n := by
  induction n generalizing start with
  | zero => simp [count]
  | succ n ih =>
    simp only [List.range'_succ,List.countP_cons,count,ih]
    exact Nat.add_comm _ _

def spread (word p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if word.testBit n then spread word p n ||| 2^(2*n+p) else spread word p n

theorem spread_support {s : Nat → Bool} {word p : Nat} (n length : Nat)
    (points : ∀ j < length, word.testBit j = true → 2*j+p<n ∧ s (2*j+p)=true) :
    Known s n (spread word p length) := by
  induction length with
  | zero => intro i h; simp [spread] at h
  | succ length ih =>
    have earlier := ih (fun j room h => points j (by omega) h)
    cases bit : word.testBit length with
    | false => simpa only [spread,bit,Bool.false_eq_true,if_false] using earlier
    | true =>
      have h := points length (by omega) bit
      simpa only [spread,bit,if_true] using extend_known earlier h.1 h.2

def catalogue : List Nat := [23791524792119, 23791726364471, 23808101451575, 23808101459255, 23833871255351, 25181681030711, 25181681032247, 25181681038391, 28343593207655, 28369363011431, 28369363013063, 31293373961843, 31731460626035, 31731460627571, 32459694611693, 32466137062637, 32491906866413, 32523888385205, 32556067182773, 32556100638389, 32556100639925, 32557074012341]

def shape (w : Nat) : Bool := decide (w ∈ catalogue)

def Classified (s : Nat → Bool) := ∃ w ∈ catalogue, Known s 45 w

structure Profile where
  word : Nat
  program : Nat

def Profile.accepts (p t : Nat) (r : Profile) : Bool :=
  evaluate 45 (spread r.word p (23-p)) t (indexed (1-p) 0 (22+p)) shape r.program

theorem profile_classifies {s : Nat → Bool} (free : Free s 45) {p t : Nat} (parity : p ≤ 1)
    {r : Profile} (actual : mask (part s p) 0 (23-p) = r.word)
    (enough : t ≤ count (part s (1-p)) 0 (22+p)) (ok : r.accepts p t = true) : Classified s := by
  have seed : Known s 45 (spread r.word p (23-p)) := by
    apply spread_support
    intro j within bit
    have src := mask_testBit (part s p) 0 (23-p) j within
    rw [actual, Nat.zero_add] at src
    exact ⟨by omega,src.symm.trans bit⟩
  have inside (i : Nat) (mem : i ∈ indexed (1-p) 0 (22+p)) : i < 45 := by
    obtain ⟨j,belongs,eq⟩ := List.mem_map.mp mem
    have range := List.mem_range'_1.mp belongs
    omega
  obtain ⟨w,known,allowed⟩ := evaluate_sound free seed inside
    (by simpa only [indexed_count] using enough) ok
  exact ⟨w, of_decide_eq_true allowed, known⟩

namespace SparseEnumeration

/-- A finite bitset supported at positions greater than or equal to its offset. -/
structure Piece where
  offset : Nat
  bits : Nat

def Piece.merge (a b : Piece) : Piece :=
  if a.offset ≤ b.offset then ⟨a.offset, a.bits ||| (b.bits <<< (b.offset-a.offset))⟩
  else ⟨b.offset, b.bits ||| (a.bits <<< (a.offset-b.offset))⟩

def Supported (ws : List Nat) (a : Piece) : Prop :=
  ∀ j, a.bits.testBit j = true → a.offset+j ∈ ws

theorem merge_supported {ws : List Nat} {a b : Piece} (ha : Supported ws a) (hb : Supported ws b) :
    Supported ws (a.merge b) := by
  intro j h
  have aux (x y : Piece) (hx : Supported ws x) (hy : Supported ws y) (order : x.offset ≤ y.offset)
      (hit : (x.bits ||| (y.bits <<< (y.offset-x.offset))).testBit j = true) : x.offset+j ∈ ws := by
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with first | shifted
    · exact hx _ first
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at shifted
      have point := hy _ shifted.2
      rwa [show y.offset+(j-(y.offset-x.offset)) = x.offset+j by omega] at point
  by_cases order : a.offset ≤ b.offset
  · simp only [Piece.merge,if_pos order] at h ⊢
    exact aux a b ha hb order h
  · simp only [Piece.merge,if_neg order] at h ⊢
    exact aux b a hb ha (by omega) h

def pairs : List Piece → List Piece
  | [] => []
  | [a] => [a]
  | a::b::rest => a.merge b :: pairs rest

theorem pairs_supported {ws : List Nat} : ∀ xs, (∀ x ∈ xs, Supported ws x) →
    ∀ x ∈ pairs xs, Supported ws x
  | [], _, x, h => by simp [pairs] at h
  | [a], hs, x, h => by simpa only [pairs] using hs x h
  | a::b::rest, hs, x, h => by
    simp only [pairs,List.mem_cons] at h
    rcases h with rfl | found
    · exact merge_supported (hs _ (by simp)) (hs _ (by simp))
    · exact pairs_supported rest (fun y hy => hs y (by simp [hy])) x found

def collect : Nat → List Piece → Piece
  | 0, _ => ⟨0,0⟩
  | _+1, [] => ⟨0,0⟩
  | _+1, [x] => x
  | fuel+1, a::b::rest => collect fuel (pairs (a::b::rest))

theorem collect_supported {ws : List Nat} : ∀ fuel xs, (∀ x ∈ xs, Supported ws x) →
    Supported ws (collect fuel xs) := by
  intro fuel
  induction fuel with
  | zero => intro xs _ j h; simp [collect] at h
  | succ fuel ih =>
    intro xs hs
    cases xs with
    | nil => intro j h; simp [collect] at h
    | cons a rest =>
      cases rest with
      | nil => exact hs a (by simp)
      | cons b rest => exact ih _ (pairs_supported _ hs)

def sparseListed (ws : List Nat) : Nat :=
  let p := collect ws.length (ws.map fun w => ⟨w,1⟩)
  p.bits <<< p.offset

theorem mem_of_sparse {w : Nat} (ws : List Nat) (hit : (sparseListed ws).testBit w = true) : w ∈ ws := by
  let xs : List Piece := ws.map fun u => ⟨u,1⟩
  let p := collect ws.length xs
  have safe : Supported ws p := collect_supported _ _ (by
    intro x hx
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hx
    intro j bit
    change (1 : Nat).testBit j = true at bit
    have atZero : (0 : Nat) = j := by
      rw [show (1 : Nat) = 2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq] at bit
      omega
    subst j
    simpa using mem)
  change (p.bits <<< p.offset).testBit w = true at hit
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  have mem := safe _ hit.2
  rwa [show p.offset+(w-p.offset)=w by omega] at mem

end SparseEnumeration

def Family (p t : Nat) (rows : List Profile) : Prop := ∀ r ∈ rows, r.accepts p t = true

theorem appendFamilies {p t : Nat} {a b : List Profile} (left : Family p t a) (right : Family p t b) :
    Family p t (a++b) := by
  intro r mem
  rcases List.mem_append.mp mem with h | h
  · exact left r h
  · exact right r h

theorem family_classifies {s : Nat → Bool} (free : Free s 45) (p k t : Nat) (parity : p≤1)
    (rows : List Profile) (complete : validMasks (23-p) k = SparseEnumeration.sparseListed (rows.map Profile.word))
    (safe : Family p t rows) (size : count (part s p) 0 (23-p) = k)
    (enough : t ≤ count (part s (1-p)) 0 (22+p)) : Classified s := by
  have half := restricted free p (23-p) (fun j inside => by omega)
  have member := valid_member half size
  rw [complete] at member
  obtain ⟨r,mem,word⟩ := List.mem_map.mp (SparseEnumeration.mem_of_sparse _ member)
  exact profile_classifies free parity word.symm enough (safe r mem)


private def even14Part000 : List Profile := [
  ⟨6003255, 0x421608d021891c5ce009075812c3c63c1⟩,
  ⟨6003259, 0x488610b021891c0960eb0048a84192147⟩,
  ⟨7033703, 0x10404614b0908d9409a24702589144ca147⟩,
  ⟨7220461, 0x148404606b211829c25608b1148a042d21a7⟩,
  ⟨7452855, 0x42960e1006810c2162e70848f0420e301⟩,
  ⟨7461431, 0x411a04d12385241d62a7056802c012105⟩,
  ⟨7562603, 0x138488602b20081140da0a7095859428a1a7⟩,
  ⟨7576119, 0x421608d021891c5ce04b07580243c63c1⟩,
  ⟨7744743, 0x14840d602d211829c00e12b04588a4506161⟩,
  ⟨7744749, 0x14840d602d211829c00e22904584ac506161⟩,
  ⟨7744967, 0x148405a06d05383a411604700685ac4522a5⟩,
  ⟨7769799, 0x1484056441056908c0d600709485843ce221⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even14Part000Safe : Family 0 9 even14Part000 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even14 := even14Part000
private theorem even14Safe : Family 0 9 even14 := even14Part000Safe

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even14Complete : validMasks 23 14 = SparseEnumeration.sparseListed (even14.map Profile.word) := by
  decide +kernel

private theorem no_right_eighteen {s : Nat → Bool} (free : Free s 90) {fixed program : Nat}
    (left : Known s 45 fixed)
    (checked : evaluate 90 fixed 18 (List.range' 45 45) (fun _ => false) program = true) :
    count s 45 45 ≤ 17 := by
  apply Nat.le_of_not_lt
  intro high
  have below : Known s 90 fixed := fun i on => ⟨by have h := (left i on).1; omega, (left i on).2⟩
  have inside (i : Nat) (h : i ∈ List.range' 45 45) : i < 90 := (List.mem_range'_1.mp h).2
  obtain ⟨_,_,bad⟩ := evaluate_sound free below inside
    (by rw [natural_count]; omega : 18 ≤ (List.range' 45 45).countP s) checked
  exact Bool.noConfusion bad


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right0 : evaluate 90 23791524792119 18 (List.range' 45 45) (fun _ => false) 0x1050822c14a0af05405e41460ab041826410e09d04982b413e09104b823411e088234829816013904282040fe07d03b81d40e206f03681ac0d206703181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right1 : evaluate 90 23791726364471 18 (List.range' 45 45) (fun _ => false) 0x2089043829411e0900bc822c13a0af04f11a41420950568234162093054829c1060aa390825c14608504081fc0fa07703a81c40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right2 : evaluate 90 23808101451575 18 (List.range' 45 45) (fun _ => false) 0x1048822412a0af055829c11608c0bc826410c4ef05082b414a08f054827c12609a2b28288c4a08504081fc0fa07703a81c40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right3 : evaluate 90 23808101459255 18 (List.range' 45 45) (fun _ => false) 0x1057824c1284ef055824413208904e82809560a9053827c10e08d04d822c0b608f0568290ac817904282040fe07d03b81d40e206f03681ac0d2067032818c0c205f02e = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right4 : evaluate 90 23833871255351 18 (List.range' 45 45) (fun _ => false) 0x104f826414608705913bc12a089045828415208f05582b41360a613a8230c4a091049159414a08504081fc0fa07703a81c40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right5 : evaluate 90 25181681030711 18 (List.range' 45 45) (fun _ => false) 0x410e0a704c82388e20b104a05dc12609a138825c14042f045821412209e40c82bc15208d04e0ac410207f03d81e40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right6 : evaluate 90 25181681032247 18 (List.range' 45 45) (fun _ => false) 0x410a0a704782188d0471057822c14609304610b82ee0b105082441320a904b825103209f04e0ac410207f03d81e40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right7 : evaluate 90 25181681038391 18 (List.range' 45 45) (fun _ => false) 0x416208f04311c412608904811a4158332215826413a0a304a82ac116085053829415046a38e825c10207f03d81e40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right8 : evaluate 90 28343593207655 18 (List.range' 45 45) (fun _ => false) 0x825c10e08f04a822c156089049826c15c17904682741404e82f482641620a83ce82b09560a5042820c10207d03981c40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right9 : evaluate 90 28369363011431 18 (List.range' 45 45) (fun _ => false) 0x412e08b043824c11209905882341285e1050826c16609c15982a41442b105782408dc4e8236821410608103e81cc0e206d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right10 : evaluate 90 28369363013063 18 (List.range' 45 45) (fun _ => false) 0x412a087044824412608d04b08dc1360ae0fb822c11e0a304e0acc14a0a104c82983684e8237821410608103981c40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right11 : evaluate 90 31293373961843 18 (List.range' 45 45) (fun _ => false) 0x822c1560a1054198c11856d059822414e0860b6826c13a09304b82441442af04a82941603b104282040fe07b03c81d40e606f03681ac0d206703281840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right12 : evaluate 90 31731460626035 18 (List.range' 45 45) (fun _ => false) 0x2089047826c11609504382341220aa2b682b41660a304e82c413e098370829c1520930521a9410a08103f81ec0f207503981c40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right13 : evaluate 90 31731460627571 18 (List.range' 45 45) (fun _ => false) 0x20890478264116095043823412056d05682ac166097051827416209e351829c1520930521a9410a08103f81ec0ee07503981c40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right14 : evaluate 90 32459694611693 18 (List.range' 45 45) (fun _ => false) 0x1054829c15e089058823414852e2968228d4a097051826c13209104f821c12609504e82a85d208303f81ec0f207703a81cc0e206f03681ac0d206503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right15 : evaluate 90 32466137062637 18 (List.range' 45 45) (fun _ => false) 0x1043828c13208d04710c0a5c6a504482bc13609d052824c1160a9056824414e09f05582501e208303f81ec0f207703a81cc0e206f03681ac0d206503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right16 : evaluate 90 32491906866413 18 (List.range' 45 45) (fun _ => false) 0x2093057823c16208704f14bc1460a8296824411609b04a826414e0a5044823415609d04b1a9410607f03d81e40ee07503981c40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right17 : evaluate 90 32523888385205 18 (List.range' 45 45) (fun _ => false) 0x209704f822c1182e9057821c1305e904d828412608905482c41560ad048828c13a0950520ecc10a08303e81ec0f207703a81cc0e206f03681ac0d206503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right18 : evaluate 90 32556067182773 18 (List.range' 45 45) (fun _ => false) 0x4122097052822c1520b02f482bc11209f04a821c13209d049823c11a0b304d82841445ab056821410607d03d81e40ee07503981c40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right19 : evaluate 90 32556100638389 18 (List.range' 45 45) (fun _ => false) 0x2095043823c11609d0498220cce09104f826c15a08d059829c1520a305816ac15e0a104c1b8410a08303e81ec0f207503981c40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right20 : evaluate 90 32556100639925 18 (List.range' 45 45) (fun _ => false) 0x415e0b104c822411a08b05982a41385ab043825c14e08f04f828415a094333826c146091049821410607d03d81e40ee07503981c40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem right21 : evaluate 90 32557074012341 18 (List.range' 45 45) (fun _ => false) 0x416209904682241160b305782741520a42d5821c12e08f04f828415a0942f4826c146091049821410607d03d81e40ee07503981c40de06d03581a40ce06503181840be05d02d = true := by
  decide +kernel

theorem classify_even14 {s : Nat → Bool} (free : Free s 45)
    (left : count s 0 45 = 23) (even : count (part s 0) 0 23 = 14) : Classified s := by
  have split := count_halves s
  exact family_classifies free 0 14 9 (by decide) even14 even14Complete even14Safe even
    (by change 9 ≤ count (part s 1) 0 22; omega)

theorem even14_opposite {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 23) (even : count (part s 0) 0 23 = 14) : count s 45 45 ≤ 17 := by
  have half : Free s 45 := by
    intro a d pos within
    exact free a d pos (by omega)
  obtain ⟨word, member, known⟩ := classify_even14 half left even
  simp only [catalogue, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst word
    exact no_right_eighteen free known right0
  · subst word
    exact no_right_eighteen free known right1
  · subst word
    exact no_right_eighteen free known right2
  · subst word
    exact no_right_eighteen free known right3
  · subst word
    exact no_right_eighteen free known right4
  · subst word
    exact no_right_eighteen free known right5
  · subst word
    exact no_right_eighteen free known right6
  · subst word
    exact no_right_eighteen free known right7
  · subst word
    exact no_right_eighteen free known right8
  · subst word
    exact no_right_eighteen free known right9
  · subst word
    exact no_right_eighteen free known right10
  · subst word
    exact no_right_eighteen free known right11
  · subst word
    exact no_right_eighteen free known right12
  · subst word
    exact no_right_eighteen free known right13
  · subst word
    exact no_right_eighteen free known right14
  · subst word
    exact no_right_eighteen free known right15
  · subst word
    exact no_right_eighteen free known right16
  · subst word
    exact no_right_eighteen free known right17
  · subst word
    exact no_right_eighteen free known right18
  · subst word
    exact no_right_eighteen free known right19
  · subst word
    exact no_right_eighteen free known right20
  · subst word
    exact no_right_eighteen free known right21

theorem even14_total {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 23) (even : count (part s 0) 0 23 = 14) : count s 0 90 ≤ 40 := by
  have right := even14_opposite free left even
  have halves := count_append s 0 45 45
  omega

#print axioms classify_even14
#print axioms even14_opposite
#print axioms even14_total
end OMA.Erdos142Even14

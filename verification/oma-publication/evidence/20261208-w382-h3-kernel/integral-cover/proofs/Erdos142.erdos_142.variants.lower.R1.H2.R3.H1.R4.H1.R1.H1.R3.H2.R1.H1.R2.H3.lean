import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

/-! A 23-point progression-free half of the 90-site interval allows at most 17 points in the other half. The five parity cases replay physical matching witnesses. Each continuation constructs a finite case split and verifies integral covers with the proved width-29 bounds. -/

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

theorem nextCapacity {cs : List Nat} (known : CapsValid cs) (positive : 0<cs.length) :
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

namespace FourTermInterval.AffineCover

/-- A weighted bound on the number of points selected from an affine interval. -/
structure Window where
  start : Nat
  step : Nat
  width : Nat
  cap : Nat
  weight : Nat
  deriving Repr

def points (r : Window) : List Nat :=
  (List.range' 0 r.width).map (fun i => r.start + i*r.step)

def admissible (n : Nat) (bank : List (Nat × Nat)) (r : Window) : Bool :=
  bank.contains (r.width, r.cap) &&
    decide (0 < r.width ∧ 0 < r.step ∧ r.start + (r.width-1)*r.step < n)

def BankSound (bank : List (Nat × Nat)) : Prop :=
  ∀ w b, (w,b) ∈ bank → ∀ s : Nat → Bool, Free s w → count s 0 w ≤ b

private theorem affine_free {s : Nat → Bool} {n : Nat} (h : Free s n) (r : Window)
    (hd : 0 < r.step) (inside : r.start + (r.width-1)*r.step < n) :
    Free (fun i => s (r.start+i*r.step)) r.width := by
  intro x g hg hend h0 h1 h2 h3
  have hp := Nat.mul_le_mul_right r.step (show x+3*g ≤ r.width-1 by omega)
  have finish : r.start + x*r.step + 3*(g*r.step) < n := by
    rw [Nat.add_mul, Nat.mul_assoc] at hp
    omega
  apply h (r.start+x*r.step) (g*r.step) (Nat.mul_pos hg hd) finish h0
  · simpa only [Nat.add_mul, Nat.add_assoc] using h1
  · simpa only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using h2
  · simpa only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using h3

private theorem count_range (s : Nat → Bool) (i n : Nat) :
    (List.range' i n).countP s = count s i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [List.range'_succ, List.countP_cons, count, ih, Nat.add_comm]

theorem window_bound {n : Nat} {s : Nat → Bool} {bank : List (Nat × Nat)}
    (bs : BankSound bank) (h : Free s n) (r : Window) (valid : admissible n bank r = true) :
    (points r).countP s ≤ r.cap := by
  simp only [admissible, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at valid
  have hu := bs _ _ valid.1 _ (affine_free h r valid.2.2.1 valid.2.2.2)
  simpa [points, Function.comp_def, count_range] using hu

def mass (xs : List Nat) (f : Nat → Nat) : Nat := (xs.map f).sum

private theorem mass_add (xs : List Nat) (f g : Nat → Nat) :
    mass xs (fun i => f i+g i) = mass xs f + mass xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a + g a) + mass xs _ = (f a + mass xs f) + (g a + mass xs g)
    rw [ih]; omega

private theorem mass_mul (xs : List Nat) (d : Nat) (f : Nat → Nat) :
    mass xs (fun i => d*f i) = d * mass xs f := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih => simpa [mass, Nat.mul_add] using congrArg (d*f a+·) ih

private theorem mass_le (xs : List Nat) (f g : Nat → Nat) (h : ∀ i, f i ≤ g i) :
    mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.add_le_add (h a) ih

private theorem mass_bit (xs : List Nat) (s : Nat → Bool) :
    mass xs (fun i => if s i then 1 else 0) = xs.countP s := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (if s a then 1 else 0) + mass xs _ = _
    rw [ih, List.countP_cons]; omega

def cost (rs : List Window) : Nat := (rs.map (fun r => r.weight*r.cap)).sum

def coefficient (rs : List Window) (i : Nat) : Nat :=
  (rs.map (fun r => if (points r).contains i then r.weight else 0)).sum

private theorem one_row {u : List Nat} (un : u.Nodup) (s : Nat → Bool) (r : Window) :
    (u.countP (fun i => s i && (points r).contains i)) ≤ (points r).countP s := by
  simp only [List.countP_eq_length_filter]
  apply (List.filter_sublist.nodup un).length_le_of_subset
  intro i hi
  obtain ⟨_, hb⟩ := List.mem_filter.mp hi
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hb
  exact List.mem_filter.mpr ⟨hb.2,hb.1⟩

private theorem rows_bound {s : Nat → Bool} (u : List Nat) (un : u.Nodup) (rs : List Window)
    (h : ∀ r ∈ rs, (points r).countP s ≤ r.cap) :
    mass u (fun i => if s i then coefficient rs i else 0) ≤ cost rs := by
  induction rs with
  | nil =>
    have zero (l : List Nat) : mass l (fun _ => 0) = 0 := by
      induction l with
      | nil => rfl
      | cons x xs ih => simpa [mass] using ih
    simpa [coefficient, cost] using zero u
  | cons r rs ih =>
    have tail := ih (fun r' hr => h r' (List.mem_cons_of_mem _ hr))
    have one := Nat.mul_le_mul_left r.weight (Nat.le_trans (one_row un s r) (h r (by simp)))
    have split : (fun i => if s i then coefficient (r::rs) i else 0) =
        (fun i => r.weight*(if s i && (points r).contains i then 1 else 0) +
          (if s i then coefficient rs i else 0)) := by
      funext i
      cases e : s i <;> by_cases f : i ∈ points r <;> simp [coefficient, f]
    rw [split, mass_add, mass_mul, mass_bit]
    exact Nat.add_le_add one tail

inductive Certificate where
  | split (i : Nat) (on off : Certificate)
  | dual (denominator : Nat) (rows : List Window)

def bonus (yes : List Nat) (rs : List Window) (d i : Nat) :=
  if yes.contains i then coefficient rs i - d else 0

def slack (no : List Nat) (rs : List Window) (d i : Nat) :=
  if no.contains i then 0 else d - coefficient rs i

def check (n b : Nat) (bank : List (Nat × Nat)) : Certificate → List Nat → List Nat → Bool
  | .split i on off, yes, no =>
    check n b bank on (i::yes) no && check n b bank off yes (i::no)
  | .dual d rs, yes, no =>
    rs.all (admissible n bank) && decide
      (cost rs + mass (List.range' 0 n) (slack no rs d) <
        d*(b+1) + mass (List.range' 0 n) (bonus yes rs d))

theorem sound {n b : Nat} {s : Nat → Bool} {bank : List (Nat × Nat)}
    (bs : BankSound bank) (free : Free s n) (t : Certificate) (yes no : List Nat)
    (hy : ∀ i ∈ yes, s i = true) (hn : ∀ i ∈ no, s i = false)
    (hc : check n b bank t yes no = true) : count s 0 n ≤ b := by
  induction t generalizing yes no with
  | split i on off ion ioff =>
    simp only [check, Bool.and_eq_true] at hc
    cases e : s i with
    | true => exact ion (i::yes) no (by simpa [e] using hy) hn hc.1
    | false => exact ioff yes (i::no) hy (by simpa [e] using hn) hc.2
  | dual d rs =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    let u := List.range' 0 n
    have nd : u.Nodup := List.nodup_range' 1
    have rows := rows_bound u nd rs (fun r hr => window_bound bs free r (List.all_eq_true.mp hc.1 r hr))
    have point (i : Nat) : d*(if s i then 1 else 0) + bonus yes rs d i ≤
        (if s i then coefficient rs i else 0) + slack no rs d i := by
      cases e : s i with
      | false =>
        have a : i ∉ yes := fun hm => Bool.noConfusion ((hy i hm).symm.trans e)
        simp [bonus, a]
      | true =>
        have a : i ∉ no := fun hm => Bool.noConfusion ((hn i hm).symm.trans e)
        by_cases z : i ∈ yes <;> simp [bonus, slack, a, z] <;> omega
    have total := mass_le u _ _ point
    rw [mass_add, mass_add, mass_mul, mass_bit, count_range] at total
    by_cases goal : count s 0 n ≤ b
    · exact goal
    have hl := Nat.mul_le_mul_left d (show b+1 ≤ count s 0 n by omega)
    have far : cost rs + mass u (slack no rs d) < d*(b+1) + mass u (bonus yes rs d) := hc.2
    omega

theorem upper {n b : Nat} {bank : List (Nat × Nat)} (bs : BankSound bank)
    (t : Certificate) (verified : check n b bank t [] [] = true)
    {s : Nat → Bool} (free : Free s n) : count s 0 n ≤ b :=
  sound bs free t [] [] (by simp) (by simp) verified

end FourTermInterval.AffineCover

namespace FourTermInterval.AffineCover

/-- Constant-size arithmetic test for membership in a positive-step window. -/
def containsFast (r : Window) (i : Nat) : Bool :=
  if r.step = 0 then (points r).contains i else
    decide (r.start ≤ i ∧ (i-r.start)/r.step < r.width ∧ (i-r.start)%r.step = 0)

theorem containsFast_eq (r : Window) (i : Nat) : containsFast r i = (points r).contains i := by
  by_cases hz : r.step = 0
  · simp [containsFast, hz]
  have hp : 0 < r.step := by omega
  rw [Bool.eq_iff_iff]
  simp only [containsFast, hz, if_false, decide_eq_true_eq, List.contains_iff_mem,
    points, List.mem_map, List.mem_range'_1, Nat.zero_le, true_and, Nat.zero_add]
  constructor
  · rintro ⟨hle, hw, hm⟩
    refine ⟨(i-r.start)/r.step, hw, ?_⟩
    have e := Nat.div_add_mod' (i-r.start) r.step
    rw [hm, Nat.add_zero] at e
    omega
  · rintro ⟨j, hj, rfl⟩
    simp [Nat.mul_div_cancel _ hp, hj]

def coeffFast (rs : List Window) (i : Nat) : Nat :=
  (rs.map (fun r => if containsFast r i then r.weight else 0)).sum

private theorem coeffFast_eq (rs : List Window) (i : Nat) : coeffFast rs i = coefficient rs i := by
  simp [coeffFast, coefficient, containsFast_eq]

/-- Sort-independent affine dual replay with constant-size window membership tests. -/
def fastCheck (n b : Nat) (bank : List (Nat × Nat)) : Certificate → List Nat → List Nat → Bool
  | .split i on off, yes, no =>
    fastCheck n b bank on (i::yes) no && fastCheck n b bank off yes (i::no)
  | .dual d rs, yes, no =>
    rs.all (admissible n bank) && decide
      (cost rs + mass (List.range' 0 n) (fun i => if no.contains i then 0 else d-coeffFast rs i) <
        d*(b+1) + mass (List.range' 0 n) (fun i => if yes.contains i then coeffFast rs i-d else 0))

theorem fastCheck_eq (n b : Nat) (bank : List (Nat × Nat)) (t : Certificate)
    (yes no : List Nat) : fastCheck n b bank t yes no = check n b bank t yes no := by
  induction t generalizing yes no with
  | split i on off ihon ihoff => simp only [fastCheck, check, ihon, ihoff]
  | dual d rs =>
    simp only [fastCheck, check, coeffFast_eq]
    rfl

theorem fastUpper {n b : Nat} {bank : List (Nat × Nat)} (bs : BankSound bank)
    (t : Certificate) (verified : fastCheck n b bank t [] [] = true)
    {s : Nat → Bool} (free : Free s n) : count s 0 n ≤ b :=
  upper bs t ((fastCheck_eq _ _ _ _ _ _).symm.trans verified) free

end FourTermInterval.AffineCover

namespace FourTermInterval.Portable23
open FourTermInterval.AffineCover FourTermInterval.Capped

theorem count_append (chosen : Nat → Bool) (start width tail : Nat) :
    count chosen start (width + tail) =
      count chosen start width + count chosen (start + width) tail := by
  induction width generalizing start with
  | zero => simp [count]
  | succ width ih =>
    rw [Nat.succ_add, count, count, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 width]


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap1 : Capped.CapsValid [0, 1] := Capped.extend Capped.first (Capped.nextCapacity Capped.first (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap2 : Capped.CapsValid [0, 1, 2] := Capped.extend cap1 (Capped.nextCapacity cap1 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap3 : Capped.CapsValid [0, 1, 2, 3] := Capped.extend cap2 (Capped.nextCapacity cap2 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap4 : Capped.CapsValid [0, 1, 2, 3, 3] := Capped.extend cap3 (Capped.upper cap3 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap5 : Capped.CapsValid [0, 1, 2, 3, 3, 4] := Capped.extend cap4 (Capped.nextCapacity cap4 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap6 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5] := Capped.extend cap5 (Capped.nextCapacity cap5 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap7 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5] := Capped.extend cap6 (Capped.upper cap6 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap8 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6] := Capped.extend cap7 (Capped.nextCapacity cap7 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap9 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7] := Capped.extend cap8 (Capped.nextCapacity cap8 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap10 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8] := Capped.extend cap9 (Capped.nextCapacity cap9 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap11 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8] := Capped.extend cap10 (Capped.upper cap10 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap12 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8] := Capped.extend cap11 (Capped.upper cap11 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap13 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9] := Capped.extend cap12 (Capped.nextCapacity cap12 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap14 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9] := Capped.extend cap13 (Capped.upper cap13 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap15 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10] := Capped.extend cap14 (Capped.nextCapacity cap14 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap16 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10] := Capped.extend cap15 (Capped.upper cap15 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap17 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11] := Capped.extend cap16 (Capped.nextCapacity cap16 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap18 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11] := Capped.extend cap17 (Capped.upper cap17 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap19 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12] := Capped.extend cap18 (Capped.nextCapacity cap18 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap20 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12] := Capped.extend cap19 (Capped.upper cap19 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap21 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13] := Capped.extend cap20 (Capped.nextCapacity cap20 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap22 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13] := Capped.extend cap21 (Capped.upper cap21 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap23 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14] := Capped.extend cap22 (Capped.nextCapacity cap22 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap24 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14] := Capped.extend cap23 (Capped.upper cap23 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap25 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15] := Capped.extend cap24 (Capped.nextCapacity cap24 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap26 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15] := Capped.extend cap25 (Capped.upper cap25 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap27 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16] := Capped.extend cap26 (Capped.nextCapacity cap26 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap28 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17] := Capped.extend cap27 (Capped.nextCapacity cap27 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap29 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17] := Capped.extend cap28 (Capped.upper cap28 (by decide +kernel))

abbrev capacities : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17]
def bank : List (Nat × Nat) := [(4,3), (7,5), (12,8), (14,9), (16,10), (18,11), (20,12), (22,13), (24,14), (26,15), (29,17)]

theorem bank_sound : BankSound bank := by
  intro w b member s free
  have fits : bank.all (fun r => decide (bound capacities r.1 = r.2)) = true := by decide +kernel
  have value : bound capacities w = b :=
    of_decide_eq_true (List.all_eq_true.mp fits (w,b) member)
  have caps : CapsValid capacities := cap29
  rw [←value]
  exact bound_sound caps free 0 w (by omega)

/-- The right half is unchanged when the left half is trimmed to its certified occupied sites. -/
def trim (s : Nat → Bool) (word i : Nat) : Bool := if i < 45 then word.testBit i else s i

def Known (s : Nat → Bool) (word : Nat) : Prop :=
  ∀ i, word.testBit i = true → i < 45 ∧ s i = true

def sites (w : Nat) (b : Bool) := (List.range 45).filter (fun i => w.testBit i == b)

theorem at_site {s : Nat → Bool} {w i : Nat} {b : Bool} (mem : i ∈ sites w b) :
    trim s w i = b := by
  obtain ⟨range, bit⟩ := List.mem_filter.mp mem
  simpa only [trim, if_pos (List.mem_range.mp range)] using beq_iff_eq.mp bit

theorem trim_free {s : Nat → Bool} {w : Nat} (free : Free s 90) (known : Known s w) :
    Free (trim s w) 90 := by
  have sub (i : Nat) (on : trim s w i = true) : s i = true := by
    by_cases h : i < 45
    · exact (known _ (by simpa only [trim, if_pos h] using on)).2
    · simpa only [trim, if_neg h] using on
  intro a d hd inside h0 h1 h2 h3
  exact free a d hd inside (sub _ h0) (sub _ h1) (sub _ h2) (sub _ h3)

theorem count_agrees (s t : Nat → Bool) (start width : Nat)
    (agree : ∀ j, start ≤ j → j < start+width → s j = t j) : count s start width = count t start width := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    simp only [count, agree start (Nat.le_refl _) (by omega)]
    rw [ih (start+1) (fun j lo hi => agree j (by omega) (by omega))]

def Continuation (w : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → Known s w → count s 45 45 ≤ 17

def accepts (r : Nat × Certificate) : Bool :=
  decide (count r.1.testBit 0 45 = 23) &&
    fastCheck 90 40 bank r.2 (sites r.1 true) (sites r.1 false)

theorem accepted {w : Nat} {t : Certificate} (h : accepts (w,t) = true) : Continuation w := by
  simp only [accepts, Bool.and_eq_true] at h
  obtain ⟨size, checked⟩ := h
  have size' : count w.testBit 0 45 = 23 := of_decide_eq_true size
  intro s free known
  let cut := trim s w
  have f : Free cut 90 := trim_free free known
  have total : count cut 0 90 ≤ 40 :=
    sound bank_sound f t _ _ (fun _ mem => at_site mem) (fun _ mem => at_site mem)
      ((fastCheck_eq _ _ _ _ _ _).symm.trans checked)
  have left : count cut 0 45 = count w.testBit 0 45 :=
    count_agrees _ _ _ _ (fun j _ h => by simp only [cut, trim, if_pos (show j < 45 by omega)])
  have right : count cut 45 45 = count s 45 45 :=
    count_agrees _ _ _ _ (fun j h _ => by simp only [cut, trim, if_neg (show ¬ j < 45 by omega)])
  have both : count cut 0 90 = count cut 0 45 + count cut 45 45 := count_append cut 0 45 45
  rw [left,size',right] at both
  omega

def Family (rs : List (Nat × Certificate)) : Prop := ∀ r ∈ rs, Continuation r.1

theorem family_of_check {rs : List (Nat × Certificate)} (h : rs.all accepts = true) : Family rs := by
  intro r member
  rcases r with ⟨w,t⟩
  exact accepted (List.all_eq_true.mp h _ member)

theorem join {xs ys : List (Nat × Certificate)} (hx : Family xs) (hy : Family ys) : Family (xs ++ ys) := by
  intro r mem
  rcases List.mem_append.mp mem with left | right
  · exact hx r left
  · exact hy r right

namespace IntegralCover
open OMA.Erdos142P23.FourTermInterval.AffineCover

/-- A progression whose first three sites have already been fixed on. -/
def blocker (yes i : Nat) : Nat → Option Window
  | 0 => none
  | k + 1 =>
    let d := k + 1
    if yes.testBit (i-d) && yes.testBit (i-2*d) && yes.testBit (i-3*d) then
      some ⟨i-3*d, d, 4, 3, 1⟩
    else blocker yes i k

structure Plan where
  price : Nat
  windows : List Window
  deriving Inhabited

/-- A contiguous interval contributes its certified capacity less its fixed occupied sites. -/
def improve (yes i available : Nat) (tails : List Plan) (best : Plan) (bound : Nat × Nat) : Plan :=
  let k := bound.1
  if k = 0 ∨ available < k then best
  else
    let later := tails[k-1]!
    let used := (List.range k).countP (fun j => yes.testBit (i+j))
    let price := bound.2 - used + later.price
    if price < best.price then ⟨price, ⟨i,1,k,bound.2,1⟩ :: later.windows⟩ else best

/-- Best partition of the undecided sites using the already-proved integral interval bank. -/
def plans (yes no : Nat) : Nat → List Plan
  | 0 => [⟨0,[]⟩]
  | r + 1 =>
    let tails := plans yes no r
    let later := tails[0]!
    let i := 89-r
    let singleton : Plan := if yes.testBit i || no.testBit i then later
      else match blocker yes i (i/3) with
        | some window => ⟨later.price, window :: later.windows⟩
        | none => ⟨later.price+1, later.windows⟩
    (bank.foldl (improve yes i (r+1) tails) singleton) :: tails

def pick (yes no : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | i, r + 1 =>
    if yes.testBit i || no.testBit i then pick yes no (i+1) r
    else match blocker yes i (i/3) with
      | some _ => pick yes no (i+1) r
      | none => some i

/-- Construct only ordinary duals and physical splits. Their existing sound checker
independently validates every constructed arithmetic inequality. -/
def build : Nat → Nat → Nat → Certificate
  | 0, yes, no => .dual 1 ((plans yes no 45)[0]!).windows
  | fuel + 1, yes, no =>
    let plan := (plans yes no 45)[0]!
    let fixed := (List.range' 45 45).countP (fun i => yes.testBit i)
    if fixed + plan.price ≤ 17 then .dual 1 plan.windows
    else match pick yes no 45 45 with
      | none => .dual 1 plan.windows
      | some i => .split i (build fuel (yes ||| 2^i) no) (build fuel yes (no ||| 2^i))

def witness (word : Nat) : Certificate :=
  build 45 word ((2^45-1) ^^^ word)

end IntegralCover

def readVarNat : Nat → Nat → Nat × Nat
  | 0, _ => (0,0)
  | fuel+1, s =>
    if s % 64 < 32 then (s % 32, s >>> 6)
    else let t := readVarNat fuel (s >>> 6); (s % 32 + 32*t.1, t.2)

def decode : Nat → Nat → Nat → List (Nat × Certificate)
  | 0, _, _ => []
  | rows+1, prior, stream =>
    let (delta, rest) := readVarNat 10 stream
    let word := prior+delta
    (word, IntegralCover.witness word) :: decode rows word rest


end FourTermInterval.Portable23

namespace FourTermInterval.Portable23

inductive Shelf where
  | leaf (rows : List (Nat × AffineCover.Certificate))
  | fork (pivot : Nat) (low high : Shelf)

def SafeShelf : Shelf → Prop
  | .leaf rows => Family rows
  | .fork _ a b => SafeShelf a ∧ SafeShelf b

def covers (w : Nat) : Shelf → Bool
  | .leaf rows => rows.any (fun r => r.1 == w)
  | .fork cut a b => if w ≤ cut then covers w a else covers w b

theorem shelf_sound (w : Nat) : ∀ shelf : Shelf, SafeShelf shelf → covers w shelf = true → Continuation w
  | .leaf rows, safe, pass => by
    obtain ⟨r, mem, eq⟩ := List.any_eq_true.mp pass
    have same : r.1 = w := beq_iff_eq.mp eq
    exact same ▸ safe r mem
  | .fork cut low high, safe, pass => by
    by_cases left : w ≤ cut
    · exact shelf_sound w low safe.1 (by simpa only [covers, if_pos left] using pass)
    · exact shelf_sound w high safe.2 (by simpa only [covers, if_neg left] using pass)

private def certifiedLeaf (n bits : Nat) (ok : (decode n 0 bits).all accepts = true := by decide +kernel) :
    {s : Shelf // SafeShelf s} :=
  ⟨.leaf (decode n 0 bits), family_of_check ok⟩

private def certifiedFork (pivot : Nat) (a b : {s : Shelf // SafeShelf s}) :
    {s : Shelf // SafeShelf s} :=
  ⟨.fork pivot a.val b.val, a.property, b.property⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup0 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 12760558966967 (certifiedFork 7951136897255 (certifiedLeaf 24 0x1ff4aeac01fe07608bbafc0f8808be4dfc8b40f08208208201b1f66df1c1c8208208078208208200788208208201318f2d6cbb03e0820820802975b6fdeaa8210daefb739ea1eed63822c9fe31abcffdb87bb58e08b212baa7e7497e08407f805d67a3cf20f77) (certifiedFork 12453838391099 (certifiedLeaf 24 0x39ed9aee6c901ffaa2007dda382080482087d820801a78a3ccfea86aa0a2cfb9a91e709b6182934ce2eaaa70069934b3dee6c03f37bb1e8eeeec28ff616fdb5a31c0e803c20720805f7f860c1efb00e9ae08a08200fcdeec7a1eed63822c82970e6da3d906ff7c079ed8ab86eba7) (certifiedLeaf 24 0x6ffe825e2007fca8847fff07affc8200e0820801ffc82006fffb8248201fe960920802fe1df1ebd8049229b6f1f9ebef499fb329fff86ab9c7396a062ea99e886607f820820802cabf67ffdb44203fa01c1b043fdf27f0baaec69ea5c7b))) (certifiedFork 14952066029751 (certifiedFork 14411965511863 (certifiedLeaf 24 0x782082082007fe20820805c3cf26968e90a289e60f1d7cae2901e0feb45a4e3bcfdb01ff683ea07ea0a7f8781e3cfc820809d36bbac6c905b69d37fb6c05efad3ae39c90f7e967ffe4e8d75ab6e206b9efaf56d2dcf307006bff8801e208200b8baffa2905f3de35f0bcf192eaea977) (certifiedLeaf 24 0x7affc8200e0820801ffc82006fffb824820072ea9a201fcca5eb88048efeeb82ec03cf7ca5b01e20122b26d03f200fc82007fb209200fc803f20802bfb82db2c0ee839db180fc20802823cb08b457ff2dbfdb04fa2db1f66d1fff8803fe98689f9b0d8ee9e1bad87b)) (certifiedFork 15148544298439 (certifiedLeaf 24 0x1cebbf1d2c07fda0fa82b5979da62fccf6fc7db2afc9e11bb9be870999e73f6c2f1eaab7006792bc66d640bebf3cb1c01febbf8ffab01876ba8d2447cd35c3db442039f8922ff35ee83bbabd0b879a306b9efaf5882db630beb65db880bfa3829e2007fca884dce59a9aee976) (certifiedLeaf 24 0x780afeb4061b68cf4210060116b038200702eca35ef40eca3a2fccf6fc3ca08209c1ceca3a123eba883f3c9f8f640edcacf7780792cdf296c0788048b08b4361c31a2bf01c0de3cc65d39a7b))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup1 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 16230266246887 (certifiedFork 15900193982263 (certifiedFork 15833613092667 (certifiedLeaf 24 0x7bf8bb01efab3f7d8019f5b76da191c9e1e20803f79f76ab0b03807e21f241eb8a082023ffe3f1c903f7f8fc3fffa8804eacd788ed2bea6eab0dc2970fe4ca907882082080e8208208200e59a9aee9772b9db4c7aa49875b76db49c4f79c63d0f82c0fc80de78ca79a1de7) (certifiedLeaf 24 0xe8bac22c9f1c07bf8bb0070138ee8cb41e7cb1be080e9f3fbaa8e883aada39c6676fce7ffe67c82080682082013aa77d6fa41beaaa6e37376b248bec0382082067dab1e85ae3e31ba607faa8f09cbdfb5de47ec920807be0cfc8201ecff1b2bf0eb3a9b6c39aeb)) (certifiedFork 15902257865063 (certifiedLeaf 24 0xf8201efffc0f7f29c040f8803b22cf0a43fa01fec70847f208058efe81e03fff8200e7e2ec10930901e6a8b382007017fa2ed1fe0d9f5078bc1c05da1078bcebb89b6d21ee7) (certifiedLeaf 24 0x19e73f6c1379eda26aed1bed61a376b9efaf5882db630beb65db880bfa3829e2007fca8847fff07affc8200e0820801ffc8200fdf27e20801b21fb8b20807eb5e62faa0ef9e18760b3872ea9ea90e08cdf2ef4e807d2c8f327ec6010ebba92e931e77))) (certifiedFork 16304085437299 (certifiedFork 16293404289435 (certifiedLeaf 24 0x106ffa7fc8f982008417fff3e8210be82101bfa08417fe8210cebfffd9703f0b248200e0820819f6ac7a3ae976c6e990f6c92080ee698b6da1de7) (certifiedLeaf 24 0x23eaaadf395c8010841bfe41e2080283fc4211bf20b078200f8f7e0fd825ff20641fdefdfea062fc1f7d80587e8e1dcf87ff63e8211be8eea6b699aab3d)) (certifiedFork 16338355096477 (certifiedLeaf 24 0x8407f801c6eb6799082082e3fff018f88288028798278038208200b4f2d620b6d8c1824f6fc04c208201e03b4ab9d38e88fb9828d978238f8e82106822cf890deb6cbaa651e29e292707a835deaa8eeb0af3d22f3d) (certifiedLeaf 24 0xffa0820234eb783ad01f7ebfa07fc208200e4862ef2b2606d9affb39207fc82081082082082080683193b96c17ad7eee5d241ea8208201a082081d83a8eb820804a2de7aafc12fdeeee3d3e1bcc3096e87643fcf1cfdc04b28fe2a508b4864ee9cc28a6d38dbb8ed073a289e1120ab06ffe2488eef0a3dd2ae3b))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup2 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 23880797324215 (certifiedFork 23010318290157 (certifiedLeaf 24 0xa1f20816822c01dfdf66be6066c35c20820066bfac3d83a120fa08a0e2206fa75f7fffe1bcc3096e876079e328e1b09fa7bb0f245f6d3bb2eab0071c31d702ffc26c01ee0dbdbe0815afbeafe8df61fa082006082082007e8a1c2607dfafe8482082081b9b3ae4d723fff20801df7ab3974913c7ba3b920f77) (certifiedFork 23812077852391 (certifiedLeaf 24 0x3db097cb701f081c815afbe76a8e82082082007e820812cb696dd86827c20809fe8c3c805fffffe83a0b09fa82082008417ffffe88d6de7bd7007fc208201e0b3692ac0210bbb29b9f65c0f8208202e5c268fdc07deeefbeb2a94f7687b8279ed) (certifiedLeaf 24 0x1ee6c01bfe92080fffc820070aa2afc06bcbfef88781f7f14e82102f018247205fdfe08203608fffa4e81f207a0802107f7ffffe95b79ef5c02b2692ac02115d66a3cf22f37))) (certifiedFork 24698224759149 (certifiedFork 24681455841646 (certifiedLeaf 24 0x709a8b2ac731efe2ec02cb8fadb28c02ee9c6fae981c90bb7bafc4708a08018769e39e6b42cf0c799fcd0ad77ca6a63329ab99f7a71063ce0b6c30782e828dc8fe8be9b01bfe8ffb82105bf9b37801b25eaef2c0fe805f7691fc15de0de78a4d77) (certifiedLeaf 24 0x7b3b822424c24071d22aafd07c201f5ff986c0703700701eec01c05ff8bb00701eec01c08befffc1efe2ec01c04e3ba32d078f9c65bfa0a6a248200b39e9dabfcff770ff932a56baea22dbcaee)) (certifiedFork 24865743440797 (certifiedLeaf 24 0x210df01b7aa2007cb62fa191c86f9b0e9fc2083880210b82ffff9fa0b2d7a87dd81ba3d01bacea4c36d82107f73a7fd6a3fc820070c208203e0820802d24ee3dbcc89fb18041efe2eb16bba926d39aeb) (certifiedLeaf 24 0x7f96da7bf0dc77ab6f300f6a21f299018f8ee9eb28c8407f20382e087fbe2fe07c205e8cfcb290b4926a761a097f9b00e082080ddeacfabfa622f268f2c08810802107be9ff5a96cf683dca39ed))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup3 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 25179326203691 (certifiedFork 25166649045661 (certifiedFork 25090269329563 (certifiedLeaf 24 0xffa086491af6e872a410847ec0fdffffe0b43afac2ea27841e20814a2ac0210df01b7aa20126fffb86075a63932a88810807deffeed8780aa8e896db48f6d22bbb) (certifiedLeaf 24 0x324af799fbfa8288088ff974801cb2b7fc3d066cec9e9fc2873a7d87406bff6c6e903c0cb01ff0807fa08201e08308028309ff87007bf79e38a8607f9a09f6801e70bb9deaf07c02f207200e0c04eea8f7b838f5d70896ea79699ae93b)) (certifiedFork 25177454414743 (certifiedLeaf 24 0xbc07c90ffa0820335ce4a82a09e06807c260f7eafe8df36802da6b36981c03a61ffea5cf209270e082080197cc60801ff2e63bfa76eaa0801e20801ffe8200fab6beedc81ebac2ef3e0a2871f65d96f2ea728a5de7) (certifiedLeaf 24 0x2a08e0381cc06fef82e3b6d2180680182e9f098faecafc424c24074ce6c7ea82101901e0b801c643f9daa181c20320820813b22eaa096f38ab3d22f3b))) (certifiedFork 25181422028403 (certifiedFork 25181417243575 (certifiedLeaf 24 0x1fe6c04820808820818820801ffe97007ac07db5c1c806d2007ac01db0804c69e3a06ddf8982826820079c30078feae2bf1ff208200b692c8b41ffcfdb14baecae2edc6dc81b7ffb11d6f3a8acdb1ee3) (certifiedLeaf 24 0xcb01da1801fe0171801fe0076d707201b3f01e2ad0df61c86ffc108403ce206082080ab82d21c26278b200701eec01c02c16f3c836f21de7)) (certifiedFork 25181430601787 (certifiedLeaf 24 0x10fc203f082016dd3ad0ff01ff0817ffc801c02c19c01a7dafc075eb61afe01f26d9c8018610cc0706b0070170f1de16f3c83bba1de3) (certifiedLeaf 24 0xcf038040608028200f5b203bc8e3f047201b0e838841a8affffc075eb61afe01ba3d7207caae17e8f5c8407caaa181c203fcbe6816f3c863cf6c67))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup4 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 25441617386733 (certifiedFork 25181681432631 (certifiedLeaf 24 0x6c8981a0802102f04320070803daff83f841ecf038041f8afe1980e01018200a081c816f3ca32baa977) (certifiedFork 25181714725405 (certifiedLeaf 24 0x1ff8843bfc20a48821336b7bd87ff8803df2dfe0fe107b3c0e0101dfff842100842be108403896f3ca32eae87b) (certifiedLeaf 24 0x3f2e879ea65bad2e9f6901ffff1fffe820808ae9ef1af9071df3df5e50ef7baff8cd7ef7cb60063df796da41f78ca0f677a98f497781ffa082006e83082080aaecffebfa07fc20820062fa9e61d81f6082407fffc7fffa08203f7be78b7c048259f1f3cb84216f3ca72caec6d))) (certifiedFork 25521192838455 (certifiedFork 25486560401127 (certifiedLeaf 24 0x7f282081ffa08201f8829e82cf7d62dba7ff82c42ba74b0fbbddb0916f7f8e2f03ce2ebadf412bb3ffafe87f78875c83f249ffeb407bf7fdefe878200ac9a4ab008437c0f49a9f37d01f6fc2082012bf21e20886bf843bef999793caba92bba7) (certifiedLeaf 24 0x1eec01c03dabc078029e9fbbe41e3283d9c3d21f74e82de8a2c803860d36986b27a69c20070807a2fea4ef90ff93088fffe0f5ff88201a0820803ff8820479eb4d64847c7faaca01e0e802ca03208179789e68ade6d)) (certifiedFork 25532111066855 (certifiedLeaf 24 0x2e9da2eaa08437c16e8ed071d6eb628c3fa017dda47f00f8801ee6c01f69872070ebbf9c801b2ffe6c03c2082032ff20803c2082006cea2afc071c0893ccf6bf407007dc179b8bba929ae7) (certifiedLeaf 24 0x3bffef9127179f29e861ffda01ae820803c2082017e8fc801c0ee7cb2a183af8af00fef2007f82081b868b2c0e0827c03e20421ba880186ec2ab84b739fdc2a07fffc7effa08210fffd79e2d36ca1de7))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup5 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 28324479311243 (certifiedFork 27334688386279 (certifiedFork 25538117841565 (certifiedLeaf 24 0xbbc1be180e7d9fc03e20063b223f8a0c807da6777f7a7f18f85b8c2ff8382082007e82007d820c1fff03f0b37a438048463fdffa0a886bfd79e89778a1eee) (certifiedLeaf 24 0x3dff9f181e920f609f90f6ee6c22c370ed87ee20223fb4803d3a8b4806820820220cb396f8ad061efcaafffc236c2bf249c6d21d29c3c81fd339a082fe41bf3df5f4ff01fb0c03c1c8078203feb85f698730ff3e0a1be179e89e78acd75)) (certifiedFork 27935464494823 (certifiedLeaf 24 0x7fbe8fb7c200700679e7868bb007082082012cb60924ef91c7e6fab69e2a9c80fa389e61a0cb3f07c202e8eaab82ee5ae18202efb27e661e04bbebfe60726e8192082080607080fc2082082006fc30dbac607fee98ef1b66a2b9ed) (certifiedLeaf 24 0x1aabfa4873816832974ef407ff7ffe4808bf5ffff019f4ceeb22d06bfe820811f34d6f9aa329aafa70073db5c35c840a092883ff040f7f046708ebc3c807be8820816eeec2ba22060fb1bf4dfe0f0db18af8fc7e1cf2bfed1be7ab26a81b37aaf8f212bbb783a919b62f37825de7))) (certifiedFork 28417061825998 (certifiedFork 28369363043047 (certifiedLeaf 24 0x761808801ce01203be860630e77bba0bfc22ae9d9a82ff6fc1c9ba0ffbe6a760e9fb4fe2c0481f9e7933d02bbbb29c7807880497dfee9a553fe6dfc4bb0a64bb00fcea48fc804805ee7afb8f47e2ffd136e70f2ca59e32bbb8279ed) (certifiedLeaf 24 0xa836f68dc1c78b68816eeec3b9b0131faaf01fe08fdf81cbeff1d3216b8a0aadc0a9aae62cbe662fa612006b839c01e208200bcfe2c0481af6ffa9803fa0820802f3f8bfeb10fc825bca8f99e00700f0d29bb05ff8217d9e7583cf61da7)) (certifiedFork 28804620448110 (certifiedLeaf 24 0x2e1e78b2ac741ff07e820078801f7ea203a0878810c30bad7b1bf1cddfa8807f20824265badeb0073d22a603fdfffe81ee3f758838209f00f881086ea207facaad01f79801ca09ba1afbbfc7dc83f399a2d43c19ee1bae86b8f6) (certifiedLeaf 24 0x37e901ca1f03ffff0422082007fdfbfa9042107c2007beb3f701b092082023f826c10f3fe701a0820803d28def8fc103f7fffc2a29efd6eb410841f081a9aeb22db4ee7))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup6 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 29261959103411 (certifiedFork 29087035043053 (certifiedLeaf 24 0x7b88f0932077c01c07c200a9f2adb991fff88048e2db6f0792b82fdf407fe20801b35cb2ae0b07bf8bb016dee0ab0b761fff83c20820720820806c2282081cf7dafc3f4dbda6e943301c01da431a9bcba2f38ae7) (certifiedFork 29097335367374 (certifiedLeaf 24 0x1bdbee6bcc9fb18041efe2eb03e2193ff87b3b822424c24079aa2ce0801c05ff8bb00701eec01c08befffc1efe2ec01c02bfce2c908fe09b07f9c10f208201a082081d8e08202ffc26c1abb886de70de7) (certifiedLeaf 24 0xeebfedfc0adff88200b78a6c38c05f2dfe01ba1858bfbaaa700edbbee203fff20803bf18b3f0fe32fa2d241e9fe082260799fe200ff82080286082037d878c2880182c860d20f1bfffffea01e0e802c7db35ce0b5abbb827b699ae))) (certifiedFork 29501237112270 (certifiedFork 29495839747351 (certifiedLeaf 24 0xb79f7dbc0aecbc943fcff2007fc20806d2cf62a6c1e0807cb68f8d5f820811a62deeecedaae70903827def9a9066930c21de717ba2afa3c44de6b31e7b13dffff2fae00ffbffc7e0840640782e007191acf4aaee20f77) (certifiedLeaf 24 0x10841f8820815fa9ffc0e18769fd1f8807e20814fbfe74cc47e7f26caa187feca20816e37c6db01fa2dad9601f7a3280abb3aee901fff803f7e8605e480186b80ffa3c603e9ef481aeae931e7b837)) (certifiedFork 29506519466935 (certifiedLeaf 24 0x7208200a182081d8e08202ffc26c04d31e65a39042102f03f8637c879e861b9ce2a710f0808938b68042107df904211aeb396cb23ba7) (certifiedLeaf 24 0x4967de3c10930901e69eb4b2c0641fecb00700b06700e5f208200e7820801e208201208208981760707f8802be082007082080cf2082260799fe2006b82081aeb88bbc60f77))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup7 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 30101776381357 (certifiedFork 29936097236711 (certifiedFork 29867700655847 (certifiedLeaf 24 0x1920820806bfe82081f86afe5f03c20802e6bca89a00728e1a34901fe08208201affa08204a8b3e83c807fe8bfa262d64801dadabc80ffa08200fd9f6db4984820eb9afc725f6edfff43974cb08049cfffc8203f8d2be6be4fff0821061d6cd36d262abb3ffafe9b86eae98a79ed) (certifiedLeaf 24 0x1e37ffdf038209f00f881086ea20061bb0aae178f63bbbfd7f26833c200ff93088fffe3ffc208439a09fffc68208200ffe2080c827c2773fbfad24802cf3cb1c17ea69bea81820820802820820802ca69a9d81b79e76a83e2e8a082019b968bbb8279e7)) (certifiedFork 29936220590446 (certifiedLeaf 24 0x5eb3b77069eeba223feb85f698730ff3e0a1be180bbc1be180e7d9fc03e20063b223f8a0c807da6777f7a7f18f806be39ba80a886bfc49db9e89778a1de7) (certifiedLeaf 24 0x187da0071920820801f6beffa60c428ecf31a280421018f9a6b87acc841cc61527f2bab407cbae828f03fb9f3deb5271ea7a693eeab5b7f89efea868d241f5e6a802e2a9b6807d78ea21fff81ceffa0e5b9e8a72ea6f2e))) (certifiedFork 30178740579607 (certifiedFork 30176518293307 (certifiedLeaf 24 0x10d2ecae062a762ffb38803bb0178ce6d2be53f27c276a0ca9bfc7fc823f89bf4a20988f2bbf5b03db6b7cf88d61dbad879e4aeef01ca6e74fb9c01eb49bdab4070801fbec208200bed68fe5f01feeebca7e0abe7c93098282082012082080deffdfde9bb22bbb82de6d) (certifiedLeaf 24 0x48e5dbda9cbf9c8782fdb4078e6dc2de88fb6985f798aa0f8801ee3c0c807da606d9a4a3907e8271e02fff79e861ffda03fc8fc801c01be9f20b038209f00f881086ea2033ab78c1bba88aeba5e6b)) (certifiedFork 30280514541287 (certifiedLeaf 24 0xaff7182012082f8200f9be1de8b4f1f00f8803fff824df41affa08200f6aa6920802ca4e7abfa0e7bfdef8fc1cf39fae16ead8b5fc99f29612ec9b7d7b1e88f3c6bd0cdfffafe81820820802820820803f20870a83ffebf6370ca08200a692ec72c1bc2bcf4875d3d) (certifiedLeaf 24 0x1c641acb36e200ba8e29ea904921f7cda007fffc16cb64bb00e8ee48260f00782b00edc12fb48b21ec86896e1ebfb6aac0608208200a082082007fc208204b69a9d81a79ee6d03ffebf63f9861d8ffa08200e8d2ab2bf9bc68f75839e79))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup8 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 30325839693259 (certifiedFork 30293637893575 (certifiedLeaf 24 0xa879a3407ffac070072e29bb0070077ffec01c01f23ffec17fe085f7e0761801fe03be860569ef5aed5f99edf8f1f00f8802101901e1bc74abae22e7b) (certifiedFork 30297851988887 (certifiedLeaf 24 0x1901f7c06eb3f9b01a0820811fb9eafe8393a82afc10840bc07c903ff01f9daa181c201fffafe90820820060820820070820805ff8f221e3f988208200e3fe78f3ddbc7593ca63cf6) (certifiedLeaf 24 0x79924c32e068edb74b0ddfeb7bebc2a2f6d930e07e208201e883ffb60840640782e0071906fa1801fe0077fa1802f01f2437e82ef01b78943803301c1bc798aba72c77))) (certifiedFork 30357192444787 (certifiedFork 30348487448245 (certifiedLeaf 24 0x3feb93d63c703fff20810862faa0aaffdba20e0827c03e20421ba880186ec2ab86cebe77e3f2a0dbda371e3da2b70810c2beb007ceed8a8811d70071c208202ffc26c04ef9a29cf10f080896096804211bcb396cb23ba7) (certifiedLeaf 24 0x782e0071903facfb88018fdfb7c01aa1e68c17ce3a6917edc39b2cbd178b6df5a83017ed82ba89e13f8df8fc1e208207acf6fc04c208201e01ef8f3bf5b07968b7ad07da0ea0073bfe8396fe97eddbce8a36f20f77)) (certifiedFork 30357981554806 (certifiedLeaf 24 0x806ce068200e00cc0703f5801901f7c06fc26c01b24c2080ef35bfa2e7c66063a70c06b6efaa534924abf17edc6cb2f57e67b7e0fffc211bcf0abae22f37) (certifiedLeaf 24 0x1f0b172f0707bea860a1efc07df3d042103de8820120e20806e8606aeeac200703fde6006407df0fde6db140181bcf18aba7a976))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup9 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 31276710627175 (certifiedFork 31226789371117 (certifiedFork 30358382849486 (certifiedLeaf 24 0x7fca88a30a0960c3816e8ff96c376eb2f05de007e8038189257df804e621fe5ffe4108407ee86178e41084668d1bcf192eaea973) (certifiedLeaf 24 0x33bd6dc87bf8bb006fe309f1c03f68db98bf0a2de99bd841e3792c8b47b8bf48a8e848f8fa2ff21b4ba6d20c01ff88208202e8f39a61b83ba0d368af99cf7dafc3e8de48b49048fefff9203a9c3f96ea51d7cd36d273e0820803f61d2d82b4a3abb936a290600a07fce1bcf1baaa22bbb)) (certifiedFork 31259014223475 (certifiedLeaf 24 0x1e0feb42fffafe81920870983ef48a9803e35faadeb230dffd41c0ff3fc0f820820071decf2ee81c261afa70f20072c76be4804bf2b60ac1fad8e3a41e0feb40708208200f4828939c12be8cef8fc06dffee0297ff3ff1cb3ac26db4ee7) (certifiedLeaf 24 0x1c0fff9cfacaa0fe871981fff80382082013fcfdb06fac8f40708b40783fad01bfc8fc801c03f22c09fb08aa175cf9bc7c21cc1c62b22d07bf3f241f0b23f01bfc920818820803820820337b3c81cb78c26db4ee7))) (certifiedFork 31293373961843 (certifiedFork 31293353627251 (certifiedLeaf 24 0x301c1690182c07016fbfff07bf8bb007033cd7bd078068fc8f117c876a47fb19f6225caac01c01a7ffabc07818b01e27fe0d0dcb2de01f2cf8969801f7fe34c6b5f28a1d5cbaec22db4ee7) (certifiedLeaf 24 0x3fcb0ab23f20070063fa3c02c43301c03c0780ac019018251c1b040b067013bdf2c01c07bb00700bffa685cbb89b3d23cf6)) (certifiedFork 31293873719095 (certifiedLeaf 24 0xfb26901e01a20cf6d01c10a6ec601fdf27801fe6d6881c801a27fe6d03c0cb01fec801c02c19c07f7f9b0265f708243fbd4706c102c19c1cbb89edc20f77) (certifiedLeaf 24 0x27ec60102daae3a0f8803f24803e20135aa1c81e7e9f2801fa2f6df83970fb0127aa1c90930901a6ccb38200701bff20846803e2f07023fbfff06bb086407ff691c1b1cbb8da3d21e7b))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup10 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 31719851866567 (certifiedFork 31563839048155 (certifiedLeaf 24 0x1fbfdc35c1fe2fe2e80bea1e36bb04a1bf187f9981e6778e82101fe00ff820813c71ebb9b00f3cee8efe866bce21a7036e92ffa0e8282bfa1fe6635e22db88029aad7b8bea82ce9b62979988decce0276ca386c1efe2ec1cbba9a4d39aeb) (certifiedFork 31671151103431 (certifiedLeaf 24 0xf4baac37c50e2f8e03bfc3d803c2cca0fcada293d9fe0fe3efe200788049629baf654bef61bf5a479f2c7fee2066f3bd24bf00e01f2fffa200fbb37b6c90a930babae90a19a0d7107e8849bffee181d698e5aaa7f3a22bc6dfcdfdc5cdb48f6d22f3d) (certifiedLeaf 24 0xe0808e78868c018208200a0820801ffc8200a092081eca5df1801a7592ff02ffe93ffe4760977c643a0823bed99bef8fc1fb8a2080108417ffffe9bfa08702b78e7d60c87820125f21efdf43da48a32e1be28fe91ce78979b23ba7))) (certifiedFork 31731412766151 (certifiedFork 31731280645575 (certifiedLeaf 24 0x13082080780ad2ae38e367ffe01f81fa0760d87f81c201a08189f9042102f01c02b8662c0f98e2e18ff81e0804c2fd5cee5b68876f36) (certifiedLeaf 24 0x7e082006982080780aa8e889dff82d042105fffff9042102f03f862a6ff1802820a2007882080dfe086a7fed97ef58ed620b6d8dcef08bbc60f77)) (certifiedFork 31760819299694 (certifiedLeaf 24 0x1fdefcf7ec1e03e200acd2beb4d03b3efb0ff007bf79e38a861aeefbcec1f392acae071920870990d3a8e587006feedfe47e380cb2617fc23e908018200a080cb26181c202ff8a980187486081cef0979b62ba7) (certifiedLeaf 24 0x73e837d03820820629fa980dcb2de00f8c3cc21c02a74baa3e0820802870ce582033bd6dc81df2d2ef6406407df0ef6fc1c9ba063fe18267bfe860708028ec8baa81eb9aec8212fa9a2a41ff0e2fcec0bbee1c1cf2cc3aea6977))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup11 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 31800113368427 (certifiedFork 31778494154467 (certifiedFork 31774417110755 (certifiedLeaf 24 0xfef51c1b040b06706efcac070420beed01c018bbf2ca81fe61e006be449fc9271f7d68b0b86e0f1fc7fadd77225caac01c01a7ffabc0781cf388f3d239e7) (certifiedLeaf 24 0x3fc07fc205fff200700b067006dfa8f01cff8e02ae0be8a9d8197f9b00a7df1c01e7aba2faa33bd6dc83c64ab2b8cef5b7206dffec470783a00a1a2dfae127aa1c9093091cf3a826db4ee7)) (certifiedFork 31783537349558 (certifiedLeaf 24 0x5fe7bc1c22d01e0feb406fff08f4078103dfc322d02827faaf03fa00e037ed741fefb00b9c25b0c9afeb406be7096c103dfc2ae97b960125cf2bedb85f218321bed39f9cf3c86cd71b3d) (certifiedLeaf 24 0x1e7bb24c91f75e2b0609be82713082080780ae62860d6c7f7fa1f240b59acf67a4108439c0720700ae198b049f0d6057da2c8b4620820804825ff1c01d7282bf5cf60de7a25e7a))) (certifiedFork 31800387750614 (certifiedFork 31800186395881 (certifiedLeaf 24 0x100600f2981e0caae17fc23e8840180ea01e1ea01e01fa807832ab8607080bfe2a60726e8192082080607081cf70977825de7) (certifiedLeaf 24 0x1aefa4fee3db6061de00be8f072ee978f3dceff0f600e0060a6bb29073ae6ab07a080cbba8203f0923c03ef8607995f3c1fbf82101fe05e0a200e7ff881cf70a39d60f77)) (certifiedFork 31800433843437 (certifiedLeaf 24 0xbfe3c6672ee93e208a00eefc380c8461e0ab06f5a84820820181c201f6ce1841ff06afa83c3e0e02ec881fc3bbf0e032119cf70b6da239e7) (certifiedLeaf 24 0x1e0b801c64064fabf046f07e00707bec18fa3c468e0dbb0e02fff60426942a30fd2fbea8b870fc71a0801e77bba2228760f1caa9afc0881cf70bb9863ba7))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup12 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 31804279670173 (certifiedFork 31804263105463 (certifiedLeaf 24 0x7ddaa33fc667b9c6c07e805ca0078ba0162820339d62320060ab3f8ab8cff19908b8c01d78dbc17290380c801bb00702b6aa41eed8211cf74836f22f37) (certifiedFork 31804263892711 (certifiedLeaf 24 0x7ebfa2bac331c1e0e802930d0887f85f0b15a1605d81c158e41fcb08811a8210df13d01c02c1cf7483cf21de7) (certifiedLeaf 24 0xfdf481c80ebb79ba3fc3e4247060601a01e0ab8630191dc3c7783fc7f181f801c158e41fcb1cf7483dd23da7))) (certifiedFork 31804531278775 (certifiedFork 31804515323421 (certifiedLeaf 24 0x847207fa7e6760e82c3e9cf82f3238300e9d2ea9e8200f8d23dc81f0806b29aec842f24ab03a27ff9f407ff60b05ffacff07f1fa841fdcf7486dd23d3d) (certifiedLeaf 24 0x1bda62383c1c801fe00fcff00b1203b22f771ffe200f7fabf0407c804872cfc127c20102f75ee93ff9c1c0dfe90f28371fd86239cf74a2db63d27)) (certifiedFork 31804547572637 (certifiedLeaf 24 0x3e8a279c108c282102f04320770e82101fe00bffb00700ffe22607995f3c1fbf8211cf74a3cd22f37) (certifiedLeaf 24 0x1beb7e8ed227a28fb1661a3ffb67a2e30d62f02c7bca8d243e0820801bfc92080aa6e8fabfa4b7dfde398838019369278fe12083aebc8038a5870aeec1e8202eeea881d9201fc802abe846826067be96b1bb17203e3fdcf74a6c969e3d))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup13 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 32483149683949 (certifiedFork 32135187604381 (certifiedFork 32103155315054 (certifiedLeaf 24 0x3d7fe208068208200ffe20807ef8bf0820534a72fa08c1b67ca78fe0b2cedebc887c240ffdaff1bd34a349069be82080f8208203e08208201aec6ddebf0186eca8d245a8b21fafe98a73d23e603bdaa8970068c74dfad8693bdaf8b93b5ef297d8c381fbffffcc5d8bacf192ebba) (certifiedLeaf 24 0x39f67f00f88018ec88fe283201f699ddfde9fc63e01af8e6ea02a21aff1273fff20801e37ffdf038209f00f881086ea207facaad01f79801ca09ba178f63bbbfd7f26833c200ff93089d9aab32dbcaec)) (certifiedFork 32451104677101 (certifiedLeaf 24 0x608208200a0820820120820820370ca08200b2c21ffb8898b0badc2fbc3ff88eb841e201bffa8801e20820801e201f2c22d019ee9701f5dff9a906fd7ed793feb85f698730ff3e0a1be180bbc1be1d9e89e78a8f75) (certifiedLeaf 24 0x283082081fde18760b3be2cb3f01e20565a2c8b43f3f2dc08b23cb0177fa08201be9f1debf01876ba8d240effbd8a9818fe2f26e819e087182063082f8207a08203e0820803ba28208038f2efbe3f073ce7eb85bab60db907f991879daa0ffba282081dc32bbb8279ed))) (certifiedFork 32555909647591 (certifiedFork 32496051297517 (certifiedLeaf 24 0x2b2fc71e18073d329b60fe8208200bdb60e68d01ffff01cb8a6ec01c1fff8801f3c826c12d32e6fe85c259a9d84ab1db8802ef4ca9a2017ea208200ea8e0e76a92be5861e81ffff09a2782ec03a31fafe8bbee82080182082080282082081dc6cae98a79ed) (certifiedLeaf 24 0x3bda72d61c0df65962de97fb8f4a393fea18a64d76067abf8e9042105fffffa6fe821c0eda2ffc8320608208200a0820820120820820278fed92fd01901f7c7f0839daa7a08203e08208108a08201f3ffaa9dc78b71b27b63)) (certifiedFork 32556044126683 (certifiedLeaf 24 0x277fe0b4108417ffffe410840bc0fe18a9bfc600a0828801e208200a6868c0182ec08eb7c700bd9b8e9ffb65fbd63b5882db6306093dbf013082081dcf0876f23ba7) (certifiedLeaf 24 0x6b5a3207ecf8881ffa86ff01fa79b8812d3cdb9c03ffe803fec8b1a9fffffe606beeaa627ef801c203aea06820820181c202ff8a980df6da324f6cf7b9f8207e082006982080780aa9dcf0977922f3d))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup14 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 32588159015836 (certifiedFork 32584656623406 (certifiedFork 32584248663277 (certifiedLeaf 24 0x3ba2820801b7df25b760fc8b00a9cfef7c0ffc0bffd8300ffc0ecffeace02839824c26320820816dfc82e881eff8341e00e4e73effe81c64821c261affa08203f2e348aaf02e66e01ffff0383ab01f7cf4109dcf192e92bbab) (certifiedLeaf 24 0x10841ec103dfc11c803ee6c07c79c63d01ff8b03f7007ff22c048208201fffe7d01e045b00e1b040f592acaa19dfffe9dd2abb88a79ed)) (certifiedFork 32586297546983 (certifiedLeaf 24 0x7efbfe81fe6c260b09bfe705a0eef8fc10292c8eeb15defe71c44213ef70f9daa07098bef096d1085f41080bfd0420bff411dd2aeae925e76) (certifiedLeaf 24 0x7c82884a8a097bb4fff0bfc9c3dffc87ffe3fee2088dd2ccabec4201df410837fd0f1f0103dfc1feffca207f0820107925da4a838fc9a019dd2caeb8e49e7))) (certifiedFork 32607990728507 (certifiedFork 32588897059767 (certifiedLeaf 24 0x4820820220820805dffc208428c51c1b043fc801ff0820077eace88875d8dfa3f70075e208e4174aadf7607f987dfe83a12887f985879daa1eed70db00748c297e3f9fddd2e8bab22f3d) (certifiedLeaf 24 0x2ae97bcae3e0806821c2646cd35be6ac1e2008420dff23c7c03e200ec821121fe210847cc41fe607792584e8201f1efc2a0eff8c1aa082081dd2ee3c920f77)) (certifiedFork 32608170874471 (certifiedLeaf 24 0x3204200700bac04819c01ee6c1e8208018208200a0820806fafc221a1c2ff8f820820420920801f2081e82080f820820070aa2afc57dd240b9c25b0c9afeb406be7096c11dd60c7ba35c77) (certifiedLeaf 24 0x1c3bff9c981e6778e82101fe00ff820802c23a32d2c0fffa01fff208204e0d28d245ffeadb05cb40ffbf7afc076a278a006fc42baf17dd2504270181dd60de78a5d67))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def shelfGroup15 : {s : Shelf // SafeShelf s} :=
  (certifiedFork 32676359970211 (certifiedFork 32676259346615 (certifiedFork 32676226271035 (certifiedLeaf 24 0x7241ea9f03a0c30078c33f03e2007082080ec6ea2006ec2081eb22ab407de60072826e82f7fe661e0766fb79aab51f72831b01ba09a7c74108320967c281f2ee9f7b6edeaaab4bce8ffc6fbcecb8fddd64ae8cf4bae) (certifiedLeaf 24 0x682081882081d863f040e2f20720807820801e208200a8820810ae7a690ee8c3801c7072422dee4b11fad80ff410843790e08c381dde08ede23aeb)) (certifiedFork 32676353678755 (certifiedLeaf 24 0x60381af438230e0166d775e0b5fc03e20079daa181c202ff8a9801877826e82a21aff12727feafe85da3f2227dd242ffaa5b8cdf1b2272080782081dde092e8ee977) (certifiedLeaf 24 0x180e06bd0e08c3805b65d8f828190b0380c903a3c0e006bd2607080eba8181c2057ea7e1980e0161ffc89dde09e7a27b69))) (certifiedFork 32676710254195 (certifiedFork 32676593899687 (certifiedLeaf 24 0x13ffee617ffe049617f998c9758227ffe07803de6ee6077c60bf91308208c3803bfff60720820813f65fee6fffffa181e6778e82101fe00ff820801af4e70b9dde09eda27b69) (certifiedLeaf 24 0x6c87d0f88c7f1690b8791080ae8c1bfd1c1b0416ea2407e801fa0818879f10baeb159f7e8dea687a42087ff01e20239fa8901ea3b24d5dde0bb8ae7b62)) (certifiedFork 32676886091495 (certifiedLeaf 24 0x8feeeab066fb59753fff20809fb2836065ced9f70e0bd20ae0706e01fcd610aebc1c70170a2407dfa4230a28060820807b71c783f2baea01c0fbf8801e201bffa881dde0cb3a33c7b) (certifiedLeaf 12 0x1fd82482007ff20801fa3e243608e39280fe805f75d8e0f07200bc81c81dde0de38a0f77))))

private def checkedShelf : {s : Shelf // SafeShelf s} :=
  (certifiedFork 30292767934939 (certifiedFork 25181681032247 (certifiedFork 21499555256891 (certifiedFork 15179025897075 shelfGroup0 shelfGroup1) (certifiedFork 24966766136551 shelfGroup2 shelfGroup3)) (certifiedFork 28823998325047 (certifiedFork 25538067498727 shelfGroup4 shelfGroup5) (certifiedFork 29508720083419 shelfGroup6 shelfGroup7))) (certifiedFork 31804256815987 (certifiedFork 31295428575579 (certifiedFork 30358051794150 shelfGroup8 shelfGroup9) (certifiedFork 31774289299931 shelfGroup10 shelfGroup11)) (certifiedFork 32557074886087 (certifiedFork 31983129471451 shelfGroup12 shelfGroup13) (certifiedFork 32612036674279 shelfGroup14 shelfGroup15))))

private def verifiedShelf : Shelf := checkedShelf.val
private theorem shelf_ok : SafeShelf verifiedShelf := checkedShelf.property

def covered (w : Nat) := covers w verifiedShelf
theorem continuation_of_covered {w : Nat} (ok : covered w = true) : Continuation w := shelf_sound w verifiedShelf shelf_ok ok

theorem even_cap {s : Nat → Bool} (h : Free s 23) : count s 0 23 ≤ 14 := cap29 23 (by decide) s h
theorem odd_cap {s : Nat → Bool} (h : Free s 22) : count s 0 22 ≤ 13 := cap29 22 (by decide) s h

end FourTermInterval.Portable23

namespace FourTermInterval.PortableLeft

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
  have total := Portable23.count_append s 0 44 1
  change count s 0 45 = count s 0 44 + ((if s 44 then 1 else 0) + 0) at total
  have added := Portable23.count_append (part s 0) 0 22 1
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
  apply Classical.byContradiction
  intro h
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
      apply Classical.byContradiction
      intro none
      have on (i : Nat) (member : i ∈ sites c) : s i = true := by
        cases hit : w.testBit i with
        | true => exact (fixed _ hit).2
        | false =>
          have inside : i ∈ residue w c := List.mem_filter.mpr ⟨member,by simp [hit]⟩
          cases h : s i with
          | true => rfl
          | false => exact False.elim (none ⟨i,inside,h⟩)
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
    have continuation := ih (fun t ht => capacity t (List.mem_cons_of_mem g ht))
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
        have continuation : traverse n accept gs k (w ||| 2^j) = true := by
          simpa only [clean_of_known free picked, Bool.not_true, Bool.false_or] using choice
        exact ih k _ picked remaining within (by omega) continuation
      · have empty : g.countP s = 0 := by
          apply List.countP_eq_zero.mpr
          intro j h
          exact fun yes => any ⟨j,h,yes⟩
        have more : ¬ gs.length = k := by omega
        have continuation : traverse n accept gs (k+1) w = true := by
          simpa only [more,decide_false,Bool.false_or] using passed.1
        exact ih (k+1) _ known remaining within (by omega) continuation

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

def shape := Portable23.covered

def Classified (s : Nat → Bool) := ∃ w, Known s 45 w ∧ shape w = true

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
  exact ⟨w, known, allowed⟩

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


/-- Test the two possible progressions through a moving matching pair. -/
def edge (fixed q u v : Nat) : Option Nat :=
  let x := 4*u+q
  let y := 4*v+2+q
  let lo := min x y
  let hi := max x y
  let d := (hi-lo)/2
  if !fixed.testBit (lo+d) then none
  else if d ≤ lo ∧ fixed.testBit (lo-d) = true then some (32*(lo-d)+d)
  else if hi+d < 45 ∧ fixed.testBit (hi+d) = true then some (32*lo+d)
  else none

def crossGraph (fixed q l r : Nat) : List (List (Nat × Nat)) :=
  (List.range l).map fun u => (List.range r).filterMap fun v =>
    (edge fixed q u v).map fun witness => (v,witness)

def matchingGroups (q r : Nat) (oddDegree : Nat → Nat) :
    List (List (Nat × Nat)) → Nat → Nat → Nat → Nat → List (Nat × Nat)
  | [], _, _, used, _ =>
    ((List.range r).filter fun v => !used.testBit v).map fun v => (2*oddDegree v,4096+4*v+2+q)
  | row :: tail, u, missing, used, rank =>
    if missing.testBit u then
      (2*row.length,4096+4*u+q) :: matchingGroups q r oddDegree tail (u+1) missing used rank
    else
      let available := row.filter (fun v => !used.testBit v.1)
      let n := available.length
      let (v,witness) := available[rank%n]!
      (row.length+oddDegree v,witness) ::
        matchingGroups q r oddDegree tail (u+1) missing (used ||| 2^v) (rank/n)

def packedProgram (p word missing rank : Nat) : Nat :=
  let q := 1-p
  let m := 22+p
  let g := crossGraph (spread word p (23-p)) q ((m+1)/2) (m/2)
  let degrees := (List.range (m/2)).map fun v =>
    g.countP (fun row => row.any (fun pair => pair.1 == v))
  let groups := matchingGroups q (m/2) (fun v => degrees[v]!) g 0 missing 0 rank
  (groups.mergeSort (fun a b => decide (b.1 ≤ a.1))).foldr (fun entry more => entry.2 + 8192*more) 0

def trailingZeros : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, w => if w % 2 = 1 then 0 else trailingZeros fuel (w >>> 1) + 1

def gamma (s : Nat) : Nat × Nat :=
  let k := trailingZeros 48 s
  let rest := s >>> (k+1)
  (2^k + rest%2^k, rest >>> k)

/-- Recover missing matching vertices from their rank among subsets of equal size. -/
def missingBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, k, rank =>
    if k=0 then 0
    else let pivot := Nat.choose n k
         if pivot ≤ rank then 2^n + missingBits n (k-1) (rank-pivot)
         else missingBits n k rank

def unpackProfiles (p : Nat) : Nat → Nat → Nat → List Profile
  | 0, _, _ => []
  | rows+1, prior, s =>
    let l := (23+p)/2
    let r := (22+p)/2
    let (delta, s₁) := gamma s
    let after := prior+delta
    let word := after-1
    let (extra, s₂) := gamma s₁
    let missingCount := extra-1+(l-r)
    let choices := Nat.choose l missingCount
    let width := if choices ≤ 1 then 0 else (choices-1).log2+1
    let missing := missingBits l missingCount (s₂ % 2^width)
    let (encoded, rest) := gamma (s₂ >>> width)
    ⟨word, packedProgram p word missing (encoded-1)⟩ :: unpackProfiles p rows after rest

structure Checked (p t : Nat) where
  rows : List Profile
  safe : Family p t rows

def packet {p t : Nat} (rows : List Profile) (pass : rows.all (Profile.accepts p t) = true) : Checked p t :=
  ⟨rows, List.all_eq_true.mp pass⟩

def collectPackets {p t : Nat} : List (Checked p t) → List Profile
  | [] => []
  | h :: rest => h.rows ++ collectPackets rest

theorem checkedPackets {p t : Nat} : ∀ packs : List (Checked p t), Family p t (collectPackets packs)
  | [] => by intro r mem; cases mem
  | h :: rest => appendFamilies h.safe (checkedPackets rest)

private def checkedBlock {p t : Nat} (rows prior bits : Nat)
    (ok : (unpackProfiles p rows prior bits).all (Profile.accepts p t) = true := by decide +kernel) : Checked p t :=
  packet _ ok

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group0 : List (Checked 0 11) := [
    checkedBlock 64 0 0x8f80499300bd2a0001d4017afe0004e8088c028880140e8024120527a6001ce800c8c01681f68004a00e600e6800799d600202004c043200a409202c804be40033600929300520a0005a400c3d4002070079b0001c03b78020201aca800701800da8400168801821a0002f02928f6400021201e1002b8024326006130020780094fce001610079b000aa00ede00808041c200013e003b300b5b400198600aeb080049ec60021ea00374c00561a001875000ee19000036a00108b48000255800a4658a8000027a0015edc00910c052dc8052f00240d980069500539800da0053001a080220a5c10062c01a080633003c100af100131a80040600c5022100481e8037e4009fc01256600e02004b400e9ca080003a400e02003aa0078200637000f004001aa01f04100000c80297c10004f005804003acc002dc5c40000,
    checkedBlock 64 941116 0x215801d410016f00b903ae01e12005b4021c90003fe007106e80e040027c004e04004c361001510018413a0341005701c0805d035410003b3001a008004d4400231040007f015080696008430803b601c0800c70020e89000027b0017200d4800907b40060201ff00a500400012006802001bec00b71f600009720049e980223768004860220281f80124700968600a080444b9800ce02fc0121cc032ec003e68006c801d80340800340781000ac03c7a806730032d0032300fc1f6805d200e6097200791ac008080128043201fc0920808048fb0001340294480064011058c00df8800d640110af400bee00c414b107a80a5cd800758014b6f0003c01d77c800c7401201c03c5400de07281260240d3001a5400d7c00eda0005c010fd0014b00a5f40,
    checkedBlock 64 1284664 0xbe8040200ed008c20039012402500e20a101e12007c80754b20037a002ae816e800121680486603b90013401213600ce400c201c608000f60093781df9001bb8032e90008301b500940d0d81d0c6000463c0035aa005440800c869401084cec002e403540120de00f0100053c00741004b80a5648017e400720cea003820053005c200383083f06c500006800f402b40078201f3e00240200117801a410018b802e404e401e120069601000060a0013b920001c480095b203ca8014a101d80a4001000aec0100040004a3000af080031401ef5500003280012c740124640379000d01c0803f403810001100131b00067400a5cee401540b7c00a3de0049a100dea00f8a0057a90024e22006f2001620024836fc0077c801408024,
    checkedBlock 64 1478344 0x7d8049f700eb70030f007f064c03140b90125a200d5006814920cc0a5904c14a2800580291d007405250801f80a0fc0126c2e40514b9b00051003c8f805904c80911c0508018400cc2000ee0072920002216025a018e0ae402882880354037800243a02471014240062020406380778156a00294b0048737000e5a8058dbf000f05bc005505280a52048d100c480c30104084802040020434070e00d223d000642d02483a814b6ec007bf800abf8001c1fa004402ea8014e01881b028823e01c4136802a409501840b7200d06a52001e700c205880498042803c2760040201a5008c2009a200782008e400745e1000,
    checkedBlock 64 1513020 0x147007cd002e403be4009f2007848008b4008694002368014be2009ac00e29002d4c0076402b18008004000b601b40a3c00ba10011a019fa8004f30038010007f200606800f0c008499c8002d201840bae80030201438018040110400d008000a700117840004f40074fe9d0000c480507880090bc057a0007e00345dd0018842f0030402840127f600f0c01b201cc05d0004b4486c0d0c024f004441a00ce07a0495900ce403d043f8006680297e001401420a00243f401c901a5e00390fe055402310032803300481780241000a059200f6400e4087005540544036803e0170802c3083c6c2002203082740682010900f04000fc004fe8011c0fd03220122b403390005c018206102910b052e0c00f8c00ee0,
    checkedBlock 64 1676958 0xc68002b080e0802e200b30052880d1800c1038c80151800984003e1e5006080458024202dd005884000b4029392001d010c801b025808003b812180647003e3de01e10068246c199003f8037e20019e801c401a802170900114047b6740046700296d00280a8424100150433402a04093400544266002a664009c2003002002458014a106c80e58800286e7200150803b90012b8005cf40005b800a51402d20052840ad80274053401092bf800049380009430518906406ea0048e0032800b0049a602c84003d01ba8045034ac190a08024804e01ce40028c00ea1000ac05272400e219000a04b740025c03280d500494f00b0500148400620a700d84003d007b2800b3802c34003bc800621b34009628008e804918c00e6a00,
    checkedBlock 64 1758412 0x2b04881fac00f201da006e4002e00a45033a004e813c0c201c12a401d280219008bb0014bbe800e28448497402e81080ef80082090e004c81283280581229300346a0032c052e600928c04fa009f400c833e005214b80390bb2006280bb009d03080c950800d68035a4004480421eb802081a8132007a00ca02c4012614033900cde006081fa024de06a9006dc036c0cc1c12400c8b3401640558024f5b801e3f80a18a046a0090a8801aa06a42a1c868c502ab004e80af00a84017815670093305c810900f36000901e15200b200cc01241c02840cc198400ae02d2c80026b000ab28035200e8,
    checkedBlock 64 1787692 0xa30068db80220e1d0e900a32e0049a8155c805901244200fc80a701ed80420f0940550160a96048f0ee01c200740580f1181541e33e000098001900e000ab414898de002a82481e78025403e415e40c8b380541880a460483202483b500591e400f2840590710245414203c8800c20167001b900bb009207de007b8400742bd00fb401087f50020809404380e603b0405958c00d1c051420093ba01916700540801601256e00e5e80099804100d9002340260443a58008414100c2009d039601c15000701000f9032818c80768097180052c01e2aa00e20,
    checkedBlock 64 1805114 0x31401255c03054009b0180807b600e503f2012459800d2a0069c01869000a70090040446a40340c805425031402ac012670292c80f1401b1805404002470054804210005403332002510073ba0001940090918000041d88322fa0184010ade0483e0096ec03c818c80e4960065e029b81628256508a442c151ca7c121a403550098650060917067a009f00e8b606e80940048f4048c9f402240742aa00e100a1a8805980c42e4060811091e15c8061809fe00e0807f054402862012220ca8057401841b2029ac048c2034d006c401bc1c7803,
    checkedBlock 64 1864764 0x3cf00577f0024ab40172077e00f360094a0042e057002132061c010881780212100fa010a61002b8084d49000fc14bb4007402823801204e0024c4800c601bb002a80385601607a00ca680145c092a100645f020805c049d300d5403e1d44016202e50033010d005602684008414af8024fe0125ec00b2c00e4807301102a5000ce02480480c0e6a0004069870040a0091c03f07390063402ad8008e01e50402190049019d2003c8086403e810d30019d803f2023d004410e00ce014120780af080075018415e0293c80250174401d38022c801081840ec0d8a00bc40184280004c03880aa01e12007c807544a00370620bc0c1013406020007803940,
    checkedBlock 64 1903518 0xff01489d8248364058b603c9e0590390245414202430809b901f094483c4743800058216e0ba0484602211042090a708048f82915c00d48010840100238177c0048960223c81086eb003140f880494e02c140001a006207900a5964004b805a803e0290aa002a4014e2001740364c00139001083a9002381ea01255c0223e40686900a81dc018a03540246b8066a01f500a150120bd002e40fd01488fd00a501005a80746012240085183d4042d0bc084a1b0523c081c0085b831814887b802160200d18042edc00d50085f8224c006280ea802473401aa01a90029098e0072118400c50032c004e81ba802a100,
    checkedBlock 64 1934236 0xdf00490089c000148841280e0a52144a0e1400f4361941e8260fc4004f007900310cf01d101fa802140f680645c30815c04a81ca0248c00841fc0882b78126e025dc8000201214c035b801c40740f403183206bcd003b025b80121fc08829ea012220ca80c1c018413900a6b012320a54d004c806f046600d5e01a2ac0220e300744280a2f0123b0155c805213f201881ed807903c24801a541ff00a31014898e03b807100743903cfa055078cf80cf6006f2200296d8832802a829079e017203e41428322f5005404a00a,
    checkedBlock 64 1942422 0x3eb801488de200290c80160526db0016900e4e001080490160f010030b007504006880fc1001212498005f530003aa2005247e100090fd100052c8003880240c0c001b32006b5800c2092804813c00afc80040e800483e3000da10027c8014b20031f0024a4a006fc801b2c0090e58019fc80003200a487040005a052124015930008000400006340043010000b8c0020021c00002f900111e680210b70148500880ee1dcc0c3f0051ae00b2412920a48a17e21320024a2105550241d004b2b80089008401a8011c1f40917e400447480a41017013c14408861019c098241c806c680000400fa05980721ac0a4aa01e1940a4fc120e0073a00e636006410c0210,
    checkedBlock 64 2339180 0x3690048f26003fc8021814885d80297f90008300499a037e40003a0048308032e10002101b5018500d02d005eb1800155400fc19a014bd4002200a1dc01278a5030025a0052fe03080a58200b480180c00363000fc2e12ac3004ec021c093014a42ba00c207c8058820013c0a564800f900720bd400e08001c01708054294201414ac50001a00f428c0782005100b1040004814be080028292bf4001418012136c00220ee40042162802816c00489e02900402e14ae4021880092b4c00482001f00a5e2803507a16836dc10087805bf20000a300090e74006fc800352002913dc052d0100060d00097410001de014a008009500a59508003fc07c4cc000039002e20369c00440cf4002709414921003384002ec09310014a83a00292,
    checkedBlock 64 2513468 0xd414a080c40a44201040608170a44b414a1300074800de40524d240090230058c03d6800ee07b40127c600f35000618a02140240ec01fa01de00e41950062802c0a53d00b149409345c80a2973600001001e6502c82840488700a1003e01984009203c23000e3a0070805f803f091b0c01a500870148191162003082fc04c06000acc00fc094052a0c004f00c103cf00704c0320a5006101e80c06007b401f87703618037810e047c032209006102480eb840003a010420041025e100027200518056400af80f9011840102029120d852ef2006f8075df20008e01488a180297f9003788012576800e01001be011f90003820024aa3001c1805cc800ee0,
    checkedBlock 64 2562956 0x208400640c00a6cb001674403b0e0053e0a44a02005454200a9b80494a5b9007340126c600fe400d404962802fd803f1006678038e5801bac029cd005814a00314a005734024394015100802b081218757203f40494100fc80d2048b601140c032c8010e01af002c591001e6080a4c8262012572009948005ac01d501ff00d27d00620b4803040aa0487700c420075c016301d140088b190019c0de80242160070480102803902bd001b90049c0092dd80142400a4c00e40f40704000c035080371006106080e020012040e8005c0d17b0062118304054600728015803f4068522392800ac80]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group1 : List (Checked 0 11) := [
    checkedBlock 64 2575927 0x1d180124a0063e800f0801e1001d100cba002081f5a001fc06f400fd10051a500240ac01ea04e7003d94007205868005a40097e800e3401a420071029708078401e0100039008294003df007a09360035042a006fe0147600318a00539e80092b5400576600035400827800d0200790100077100299c8002694005d045d800a94200499f00a4f201ee012a010074200d0080085804a1784001aa036c9a6300009380528bf4003ab4c0075700a4bd5801631a00f6b0052e0a443a2005454d002bf70049382958600d2807b80be0245cc0180c002f80377900142c0c87c80421b5d7201bc048d300a0600644010e0420c86620061001c02537000e1401d04602a409c401c0600e,
    checkedBlock 64 2734136 0xbe805a100288099500294a28014092d81fa06680a590114a281e254f402452462911452720720f360026401e52c8068127702840e6100123d1200015f004453a0084392010403340091a780164c01249000d232001494b4400241530013d2004ac0222340420b2c008208d200495b400d990004ec006107f402405a0046240055300220ad004204a2002080f680121f1800e8400394007008002cd000cfe40028b006d9cf4006d200a5140a4804a8415ac0094740adc01b6479a0005209582004201ec801360091cc0522460006c0297f027814966009c40065040fd8032f8a0064a53800c883cc00642540010900158ac0091b406d8d84003e4028f200124052e100198024,
    checkedBlock 64 2823736 0xa48007ac2002abd4007200e0294c31d801b040292d400483560030200e9007cc05380d590057e08009096016cc01b0407207b1e002bf052200200f6401cd00498c0a466c00416800787760035832e8018cb6000a730126aa00de4007e01840fe024b5008b260033c00f06580137d000e9803f40ec1ca0160fd01081279c0364c006c1001ae200a218048df00f5d003c81c80f80c501ac052725000c880340c2006204c0c1009a01ca04d8095f4006805224d40292c80f18060816d009080a414a080aa0247d8061300229003fe05240d009086011206580db02eb00714403212a016417e024,
    checkedBlock 64 2839399 0xd201111e8027093805d1000208b2000c8052841bc0a5628005d0054fe001db00c0e00ee052ef2003f807562a002e1f2805dd00249ec0182a003d90022d003b014ae406250024ada0078407f200c210025a011f90004a80248c1494c027a800da401f1c006465e800b38600009c017703000090400a00e800665c00ea2b001c1200a0390015829d0036415bf80241560066177400ce6015c5e00248e40163003300ea24016563003578050c10024ada00644f808201d804823803fe400e6048b300d8900121648b00341880055d40249a600646c2083640480b80384c001a70004af700a2e05223b403d90041c0120d300268c00,
    checkedBlock 64 2927735 0x1040540ac0011e094807700e809214045402903484100400b203c20248106a007f600c50158121503f4011401c802600c503218019e805f200a4dc014895500b901c52e6c012202972140526409202419014201280cc200090149a86000ee029748149204029488414a6c057029106180111a1008c15500508c0241f014989006380c8478061026c029218015401c2202c15401914028704938c00c89c1041f09173004c200882968c0078801f84425594000c07a027803a900330190d500c200f80506a0018900a1520049b0a5a1006901c1017d0086400b6017d20001b002c41000728061015c0292180,
    checkedBlock 64 2954920 0x245007181740a638048b40a57200290048a300a9802bd001182000da00fbb40050b600928c07b2012c093608b2601760297110520c10006e0294e8086052263029087c148215a0292ea05227d036cbd00314012250221d0421fd00c500f05226b80a44940062078401c600c41630002e1a0006c0296c50019c060c800ae03412c0158313003b1015770092f405c81da0394096049d822321a2102a0de018a012a0090cf801530191803f9805738093a81720014023a002d005760922817201e0a44ed014a020152031300b3401de0a488c052219a00830342018c15c0e8,
    checkedBlock 64 2968975 0x3bd8000a432c0250de052904829142307a01085282506100840201001c4010a05e806520480ca101f01915001c04ade00104803f0da052bb003d00ec0f201564802462052e48027c039022400ab0401903f2016e01d58024a00fc26860d8a003f01e0528c10a03f02b40146009402a2005120018a2800aed894d00aa01c17c0b7100b3806882afc06449402100e04901ac032250610654028406d018404e0372020812890742d610001852b500aa022d002c14ae401fc024e30134a000e0f40ee01d4802303236c0610750255300077806081d100deb0053e0a448a40117008cd000e8,
    checkedBlock 64 2990962 0x7d8071d00ef852f292d85263e80f0700521029104529b00ae02910c60110c8230068050c24bc06842002296080f410a8023402818120d0295c80e601a24c223000d807e150a50c0a7a00774009980091afc00447934003403d001518c0e85901520054024d101107d80230d85689041a71801cc0204005e006b82a21c87290205b0106074600ff025046c02a0c8ae900188708087024e00c9946598325581911380ca45412c083080c8854065009000e98072198295c8050c891819107000990072050001488f010801f0001120,
    checkedBlock 64 3001627 0xdc1a0e0c40dc0524605f80f89301ca0030290702ed00446980ce0ba04866027601290052f10100a53017a0052c40e38029780f0148840184029160e34014b7002402912ec05276000c800a4a0802870048ba8022139c007b82928c127180b1802430014b704a80a44d2052d6e0050403a20201e2280aa08a04f0279003b0e01637403c0b805900702910b0698010400d020144100a441d01d1283900e0650060c2048223a0150345414a8038200a4abc052211029120208052c40d202930403fa0148db00734800f00e801640090090f5005081f100a530802a601a6ac8c0009900fc3f00ad7016a400a,
    checkedBlock 64 3022250 0x2705224c295180929001c409d803660525ed0091a5c00536011ed000d900f9005c10009030403a806740aec14890a03d900008049830044d30003a0060807603ce9019cc0014c00cde80150900916407b201ce0243d008b260041803cf7804fac0061402e60190e07fe0088cd8067028a443b014a0300075003e3c4058c04f600a422338014a705b029117a014a728003c0c503c721282902d807206202b818a01c3c091f40620360208146f058e9380585c0c6a014491f40642ae006408038121f02c480062010d00fa03868028c06105a80950176014b358019c0f8,
    checkedBlock 64 3036220 0x248019c06602401c01c5c016500e5005c05299a00e7a6006f40a48cb0058c08033480578a44ac805479402adc04878294ae00849001084dc400334057d001cd602c11900195200af2048232003207b004107c24e60603004fc0376053d600c806804214a5720364048d602c48006b006431200c20fe047f801a700a5f40299001cf02960b18007c8282cc0059c500e4a014b0a44820545a0a4ce0049b601158c031e801c419900ed81497c2912440536001a400c9021e011070c00ce0f852206e00a40980295007d6029305221f5003d900,
    checkedBlock 64 3043439 0x2cc0170804e0c207206c5007b5003d0de401bc8068c02481d1c0072080112c00c1002300602009680300400e4807208009603f04006b8043860011900944ec00096004925b000888e200420560286c0497c0fc802a9001c10167200246be80047201086003e2802e201e86e3003610052a104d5002c02001afc00495cc00bfc8003c804800c00df9002b7007424000e0a000b7c800bb401654800393800a6720009fe0061032e00c08017c012a01001ac03402001bb004a124002340081c2000c205c813a40084805b2006102e3002bc20029a8011cc6c00016900d70707f003fc80526600b11601b2b9489e202a0f40024fa02431494b0001d0032062c0061003a00f8094016300210088,
    checkedBlock 64 3254456 0xed007bc8001d0085d1200324801115a0210108041043c0246ae004bb005e6800df01d06004000cc0308244076440002b003882af00498900efc80003a006b0c00211003e2f0608102024200a60161b0003dc00950b40149169002910c580149c81b500a5080938013a03780a54f44014a19001cf0027a2c00035f0018200f3003e3f00155d6003204201087702530c015601ee00d780091cc05818018ac00ff021404208003100fc807d805c900730362400130157b0013ca003204014d36003209d8010861d800b900d500494f00882000a806f200240d340247801e839b0035500f980692ae003215f801240538039a80138801407c0090fa014ac9002fc800e419d4005c8199c008480,
    checkedBlock 64 3312500 0x20500672006d00c102e81254c03548000b006d80c77000ea2500190737000b200ea0048582003cd400a86280490093e9007e8107803904e06281018033d00ab4014190090f05c809f00f3600141001e2880b202080497700a101430066100077003bdb00088c010bf81d4085080e18100360281800cd006780a4088ca40108060820341649001e37900588054c037600bdc026a0176051f800df00e81bf1000e48037a20004a002a04015a00e1005c0503006cc03e0bc05d812620032e054bc024b160046403980b0d8004b8077b00a2604222480fb2006204901080ab90005c04490048c0332013e015490007e8020100110861004f80920,
    checkedBlock 64 3349560 0x841109a0210504090ec580066074780c80f2005901520092d8159b001e603c98805303f200fc70068ed80221260108420a88011c01c413a024a08066404b03083481c8804e900388168150500121c00d24a801880f7003040708049e5803c1801c700737a00b3c2801a59002a0700497cc00c806c00a8100aa0092e3006b90002e00e8600c41e99003466b0011162803a1bc8014353000931a01b901c38024e0c013f4007f00d1ec801683150028e5004843802e407d01090128195260047806fe02aa100492a02c83bb00480900d72000a04903a809fd00121fa0634024,
    checkedBlock 64 3367284 0x381c2078808280a8744a0d503c500809021818013c0154960146c0c855200b200e4389002a0101fc0c100710042402e429720284800c17080143082f81420473003e6021300722802861489a46002a82a81e780557003b5015840c8d08260920a1200640e0c2001014203180c203206e4061024815043760001d400c900310072d200b031801b5402b4100493120032134041000600928700566c00046800cc9c00690d00c43a1183c600f39c0068bb00887cc0108342a203a40443f40210f204106780900b004bb0015033c0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group2 : List (Checked 0 11) := [
    checkedBlock 64 3378824 0x4c8058f83428053424fac0190f408207e0492202ba600192018ec02b3180124880aa0da050a09397900540a060011401ed0340ec01639a00c3c80145180249ee007435c03b881b350028290069f40d318151732002b510049b340092060805870d61422024d190840820b101267809500981a460c8cf012416e024d4003a050b8093d05284804a80bb03db006d58029b8190d0843481648009403c40a040124f2008820079013e801280e860807081240d44024c07c80eb00ae40358123401440e8,
    checkedBlock 64 3387508 0x242004a008064808c200ad01241de03de400d5014a94c007fa00ab0142012880e60022073004202480012b0804a25903b900cf01222c02c3000d4012760007380091c580111ac802102a04a52f009445e077201b6a002442d001c901a70095c6200365004918291d802c940012a24024d80095040ad6007705620093cd005d8145400959f8001601213c03fe400db200496a0255f9002b700742400614031080268801f82007c40295a80104014a81c400a5c45c0001101493680d9052c840e330167ec0313014926a00927a015403a00127849640a52e801081a4f3002612a8019503495c01101f00942d81a16c0310d412c12c0e,
    checkedBlock 64 3444424 0x11052720070297360053806db8235cc82e81489540a48400d4014a61003a4036cd490001f014bb4009402527604a20980a4458019404afe011e00956c0288052084f0290209c148080aa029612401498aa02954601493ac029112405290de0250203414887300a449007c1f9001f00a9a00141e800200fb02b60163804158009ae4003b04af9003b803910016c01f60290254100f9801cd300c87b4018404c0dc8095017a2005b02b5b00044a007a6028a201e406820402e06102780a4840fea006c8036802522200b1804a908202903901c82090024835e0119010d00a5080020149c200e83081e814207f40201005e401094018e803d0708078201068025e1000,
    checkedBlock 64 3476376 0x349640d0c003100447f200ce0a2049940b0c00e3004302f4800c4284054b80907e01e0805b4027e8018c048a602206c04210a02b85004858392008601c80f40295c80a780482b009040178164807d80e409a01c1001f00a9402b814ba0a21142181e8020d840310610130305005e807a0fa03c1006e804fe8007300a444d014843f029537815170a51404d0122780cd402f0524a900a44290149c81420291296014a0200da03a3002cb0018c12b00a5a33601506251e0364014b700f80a442e8052c040022020d4007e0528a018a00a44514014be81078029641f0528a06ee00953d00860525bc0a44,
    checkedBlock 64 3487260 0xf5012228004b80e8e607080310082804280746e80d503c81526024e414a0600b7005576c0142e03235054819b00e42880a80406c80c100c81282403d0390ab805c81c82120358170804c04d0816142024c03e600db6001cf3800a741288b40aa012079e014c944c848520803024801201904c20d9014201a403080a406e404c25120f11dfa0002a80930c0445e0841a15590091f815e80767003be81b70299b400687c803440c0150cb400a42600492b802e40b101205e00e1c023d007a12f00ec2e00884c0880101083240012,
    checkedBlock 64 3514552 0xa38049b82919600d501d4a00e881804ab1a300a573d0014aa03212a015204ce00e4370528601180f7c050980c8d8421de02e4051289f83c6009e006b404a616c1bc0e8f000196c32020298c01bc03834064125420d60684058c20d49e40729e03110076a600c8c9807c0940307c014ec0c8d416839300014851284432092828c03d0f194190f805c01c138032012012811a00f40ec062403d80c88e804613c8039340140d8032146010845a0092028c0191483081dc04a81ca034b701917b00920,
    checkedBlock 64 3517468 0xa82000a46008f82728123008700504429600ce0d90125cc027600b81f1ac015300501c41c203e39048402b02581ea01dc1e82437017605680a82009848d088dea0a4bbc049f300b180418077027024b6075b8017f803a07f0079ca02a826e013c09e400ec5805807400f177005903b0246e069811f803a7c014a960005110e01d19c0e426c06503c403082c223a04180d36814a803d80ae2049c82481de01c402c0b040238136c01c203c2ac01640ba0248901420104033080264056a180006c0a58700290f029484e00ad500f40a,
    checkedBlock 64 3546508 0x50b8004c400e380086011d001a1ae800c41d6012c1afc0088bec019c0e880249cc014a4004e036c09ac01f1f82c6005700447dc03380f8125340338c00c501f2805004107e0e42b90049023e00e42a1487780e43f057013c03af075d80f98149d00ac19c077c0a1e048f83501868fc0c604901c340b2f201b4402824048fa03219e00c8102f0243e04c9007c100320bd0052184400e408980124080b0008680672006885c00c8007001240840a4f08016c04103a08100f406102a809503f81a560cc20035401ffc00a1803e3cc0680e0310,
    checkedBlock 64 3553651 0x17818404407572020404900480d7d800e901acc03a5f006cac180588b00c6814932913c40546804b6126a4458027404105b4020409a04c4025403240610110a4803380cc04803802c12001307c4024809087005890048b39800998071c0e9ac01f29750058f900c9550a44910151a0129d0122c3b900da05221d02905804b4018871402881c9007101b0800f8dc16b00c900ee06b0123f80bb01d815410001e8032701a3ac0222e810819038200a8120303f201d81c8807a4038821404b4c006b900208084801f032400c60,
    checkedBlock 64 3572456 0x7418c17e803846444403080c8146035403106000a4e6200053a08d01d0a83982950060100a4a800a21502a820815098011100405081440d90112018b0164055a414340c8a560dd00e907452106e064442903602ac8620540c02e071c3225c06101218047343218c052840c405524024191d0a403a01c829024824811122105604101f0112903c6100c80a4e10091840360284049807cc052f0034e20054be001443a805503103cf00dd802ab280a5a0644208400812408900c8ec806100e8054840,
    checkedBlock 64 3575432 0xb9a00445cd800c43b052020578800ed656c800cce8014350092ac80190640820ce88b8294924000881f900383f203698065020409d01a8e8a680420420208016013600fa00840df004103608103bc074280c802806102bb03219e00b80882d80421380d020e606dd600069803eb80506c03c81904081440c20b83a2602ec034280513024c206c8188288800f300641c40230028066f00a0080646c210f0804903e80c81e06103a09500a80ea81e01d485b00e8906a0743c70002501da2e25f006de00522a40029d07980e8,
    checkedBlock 64 3596503 0x1230071300a7701e543a18e01e1f8094096801d0e700a80c148f03f600e548058fd803c00c01640ae0244f01a603de00c690054080a447501d1be80249340110ca8034bac0150d202f83990065f0044b9c048c602c82680889240445403b803aa1c402630002401ac4028f40643380a81c40148300928404900a402c8080793202c82040488a028400c0ea1032c0372002200e89055200e52400342c06b038c0de80024e2491488b007240208188102011030a5001d1840840b81040a23c037e00694c802a246c0051b024,
    checkedBlock 64 3606247 0x1b20122d4026c03101a9c034c780445103a2e1458240a05e804a024bd01114a034a080543ac031405e05222b0291b80abc014e700c730076c1545055102c9901820adc125426c05101a780d14811010e85a056b8092aba81ac0a114880202e40c8522250297d016201a4980b406f0054e40244c172007021201a14b802b4028c8122880f105620ac2981e48d8b207ca03aee01ae0abd0164ba00ca14919024fe054044029820120780c60,
    checkedBlock 64 3607948 0x17e01a0680c4175006080040921055601340c608a0740502a39d1782f039401544c00c839b800421020390a3f0000a30e000162c100196c02952016210296a14908a4442052504a0012541268af401868381910088c9c019c0229134528480450310d12c1f83b802126e6e0091caf00929e33d7245360114038501df48032180511402c87807e202948c700a8850151100928817e03de00f2e201113a0348d01e04500380700483a03c6940189200a,
    checkedBlock 64 3610810 0x6b0072148c0c407340aca80645a08433a430131803bec0590300e3c0525200900201913601902019012398099200ce8064546008c0be01c280a3c806400808403d004907903217c06101702540ef008a9a203226812409203ff803950078064008831a135002a0d1801d050a301b5007d60384740068b00a6d40161880e452a44310150d0a5848d0a4fb002501e080d08a01102c0a3012819c387201cf02bc580830852a44e854529449444bd00,
    checkedBlock 64 3614052 0x3c48160150817014830900017598000b4a600d4e014fd802cf41fc292d4886a02a1d002434090a0aa7b0019a00860ab01a29500310c84b02880887c19c0f091420182c000d00e0a8002b45440360b5007920052c901916d001536015a00ca970065bef006cb006499300594d3814681910b40541540192f5400c891a01919600128062100e8656006c73036852380c86a05480af00e41a17a02380e2861a029081a3b034120547b80a610123b402e40d40c89ac064d180002019780a]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group3 : List (Checked 0 11) := [
    checkedBlock 64 3617883 0x54041025a0090a580166400058033e8019c5004900c209740151002b0088bb80420c8204e8049eb400b7200041f84017f803080d201191000d90088fe042036020836500485c0a5a10054c011b00ab1000f49c003e405ea00ed00951404501fa0328095810038401288807080251c401ba012a040002009590400882004a8a057e00950804bc004e817a80250004002b4042a574030040093401bc5f000078803466073a02227c0686d0098d207c3803411a004463019230248185200e8e600609c00a008058f2009524057700910c3001250440aad0121b8025a38001640057fc034d210014b9400931c80150992,
    checkedBlock 64 3699804 0x26601fd30006e400889c8066a80348500e8c3c600c88520071d400a9640121c1d58ee07c7d02d600190071b02ca2400eaf7801d2440e88f201d48ac104170935c0486000203e3a1e1014408a80e480604018d0039403414f017a03e07f0078404d0216880a3a004100ae800fe078a00685400a0240122e200f50092b3f00004800d528014c880240c80550569002906400492f80293c80066005d1006e80880880420fe02081f407d2001900c206f014a805020086200b501d6a001d80892007f0199007202536b0038a01f03a03c200f0744801840f790003a010ac5400195003750032c0110db80210,
    checkedBlock 64 3721564 0x6042984003084cdb0002a807a9400d1e2014c00c0c0f4006982029081501498c00b1003fd8069382508341740c500a46048260292f6008980617400d11e0111f500c202b8052c00f3003877005956803968050b0248580640a08200501236600f4800b6007e2004500c2031018101740ba200a84424c021024804106b40270c00308073834d6044228014e82f40506700242852f0800080cd803578007c3e4035600a100726c02c81806bf00a9c122a200c8cb804106580924c07b9000c252060081401be05c6008410027406103ce00c080c701f48009021900,
    checkedBlock 64 3737320 0xc8048b82bd00296004854400887701087a80c50304049d300aa5001f500528413d400c40be01b0800a600b69002cc0720ad802b3e0122d80af4002700721548031406b0161a005310286e4801e500904500443a4034df805450c03140d70122d80cd4022601444802460805c81fa0291236014a02014a03a3005e300190e00acbc01c80dc025075807412e00a8184f050c039bc0640f40293201f0124980a54002810a8ec08400801b406103680835001818018a06f0241d01fa0193800e430b8018a01f30033d00c7c014db80244d0172039600f36003f010b944084c8021088ec084840,
    checkedBlock 64 3750428 0x11079e00bc0d1500511403214e80108058092066c0190140c20ca8050801603082e406e404702512088769c0047a00a5fc070e0052e82480d4258141807d40210a6680b8385f0058a6030b015d602912b300642102502041804837c00a59002e1bd009822500b901c1014e0241e6006c48008c0888c108294081c6ad8016a0304099c004a3a802b48e40b8c01784007b80b500908c0551800bb00ff007201ecc00ac0c100f071f00a384890864026601c101e28024e3013360052403cff01c40ca0381004d018412c0b028008501248c022370420d0a,
    checkedBlock 64 3769758 0x1106503430809406e403680c83b80521c4802401a00446140210d64015410d00b046782a040492320281040310064459804a80e409a1003a155824a52e1803590036ac014d680321d05208143b90054120780d1401481d1a83840a4ee01640e65c19600ce14d60248d015404e00d050366a58009403bb40154c0c8d8420f830405d4014a80150340980640ce00920e10150400640fa80110153f0090a14b9200db803902900ab0401903f201881f48030d420f14200d403e6035a801e0e00a841289ad00aa0,
    checkedBlock 64 3777304 0xd2bc40443ec0eb401fe02d0236019067819c08866042124034080081203001240e61c2e03118051ae00b064012820a48a17e24c09288414fc0907401258e0009c0382b80191d98021038c018206b80f43612b80114039381216600984a80743403203d005216c09445580446480a4101bc013c090ef859383bc1548242c191b082078498837ec0091401e680d1660110183a2aa015140907c052b900a4d20e005a900396300645b0210df012403ba0001483f01280e0c81c12867403d0,
    checkedBlock 64 3785820 0x3d6010a834802125403b81095580a44ab0148904680a58808810982005700846d8019042e44a0084c80481089ea02121014dc0042984010408499180008fe0004bd0a38721a0566c01d10061d8039d0801d080aa2c016322002545015640a44d04947428fc048960092e30026c07f812602770021401a65e00a867014a100914404437100310ef80408031803b38161e5003044014aa02417806422064080f03223a40230801c0adb004c0dbd006950a423d052dd000d00a6dc0121e035e100d10c804b0382005c04930f4805205e6000e0297f032806a1068c080,
    checkedBlock 64 3804398 0xd3010a055029538c0546ac0296833800a284080a41c03280706402c33806240a4b7048ce03219404104502427013b019e03e1340661ea03e35c07200e03604e01f0be02c401f3001c41588025818c801d52803209d005904e809097005d80296003e19a8018201d08009080aa20068601270090348011042803dc1b65ee4009100801120322d6c0aa8073e80852076016409c0844d205268400fb00917001050042d0810085c0880425403580211e01c4010b3dc02133690042e0bc021320fc108822021530170429d40292ae05223c2968e020052c8270294a075014a105260044740,
    checkedBlock 64 3808556 0x11e00aa4170150204202a20cc015326008820062b80292097001239e00e6e0030c014b0e600a44bf014b207a029641a20148706080a5da8052a090292c0ca014a2c80292d880522442958a0807b40d1f40443a085a368146ec0090790057026a0085b240422420d7443d90032040c8295e0f28071f02133b40429fc02921c10887b00a522de00c8100b80928c04bd0071f003207300524804200a590a5805254115008895805208481002081e5004e8075006f48200db0148100d40297e0bb014a1a802920f014895e029320920497c09501de014b35801db80297829014a941803100c60051808b00f8,
    checkedBlock 64 3814504 0x708042098208004052cc005b03fc091ac07500e420149829114a01b48073808850817020813a0125e80d48045a0071006d0031201f90046c05910037c052c014030013c803c49807100303810097806107380b638000bf001f098290c133007c64295e00204427200d5052a60402617a019129c00e4814900b0024ae06c335003e03c04280040a41038a0041073021c06d01d0300b03407f829278484a03224201041f824ec147400d700a57c0e60489280220dc063f00a48ac0480203e830814b3808e0156bf802a661401549402a55c0544,
    checkedBlock 64 3826028 0x201e52c8350496828400c184090dc807b0148907f808ccf800008e0052da03540348807844803628052a5a402608c07ca5405804403808c3a407ce37e007ca31805805803ac1430a448880541e8004b61218a43f802440410690234003a004440c800ecf0068f1802631c07c086008c06f801f033c00b5800c20076902c092006428029040481e80320be01040660240bc0159b0009f00f640686e200310ea04613500f54801a0480881980421440a880470111f40843c810401c0902b0058900058088,
    checkedBlock 64 3867503 0x23814e824dc80ac08480d8324b80766800abd01225403b50156a02b02f80792836334067b00e348067602b9201636d003685244d00935a01504f00a850124580c6069807bc0a488601e07200e83878625070401d00202a1523c013400e3a401604d003cd8c01640770090de01a607d80cf051502913307454243d011170d0d05428be0890194a00449bc0490202c83040222448044540b868b4098c0347882ae819150a8390157c092a1240282c,
    checkedBlock 64 3869086 0x1c81497c2911b0523600503098073010038605047002c4701ac402a926380a88501592024a205f80de03c310110b48b80786e039c49a3c886a81a01229b0128198d29114e814151e024e5017a01d40249b01484050342a05428651405e04222b0211b802d0145700cba01dd40552852702ce41860a4c122a09b02c7ac0d221100e03a12814d2024140aba80b0a66052232e40a8522220a5f40da6d0,
    checkedBlock 64 3870350 0x448d0a4bd003a0689a03103b018201424460556011a037501082503a383004a1c500e80a0541f03a27817873a00a39e0074a02e32f801b4a00a4a806c6080eba0646080d87c20002be70001698c0188200a32c0160d0297d0525a441d014941ca0004b64049509740184069fa802a05032d037006450230068381fe038a8167680ee8148d00644be0640a4014c0815222a4a900c2062082e40621a25824708c8b41641a24a8572013c0643f80261da24a79a5,
    checkedBlock 64 3873308 0x9b807408090d404409029c011a280d3fc0440d03a25057f8090217a0141913d03211619040cc0328a028644983297a0014321dd00520b4091444a0840f900550320b2081c4112841274320210401090c4a806404f06b001281e15022290688e02a13700742301923003a018980e08a006d6028aa0167d0388548a44d1015068292a01234293ec02281b280d28811130a30321f43910698297816509421422910e15010a]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group4 : List (Checked 0 11) := [
    checkedBlock 64 3877277 0x3bf006b01e0d8080145d0093d05d80d602914271004e815e03fa80680a0310cc06861140ecc0696c0442370420a25288038445d0210d204078242c08a6c00a200f0eb801c40db008b015e0188020c103381e05c0236005c0529e04302223c0420480d02098441c0047c03c64c0110c840718017e02d03f1df9803385360b284a10a21226824a0453424704b2e801840840b4041061c0aa0708b376c0a320484c0c8f0a8103248f019fe002f250446b80d8,
    checkedBlock 64 3884644 0x2b9001251d004b9049280963f800b3010409602340e86840f0a4064500d06c04c7700d7c684e022370460af00e3e01a688837010828be0d6c01082280cd01881c040b37201fe80a441224403211041036091b81aab00136803e40920602029b40721483306b80128a80a8a8049a40a6c02da019203c3b458af00d7055d0245c191705408161244233e003c6c00687e400f9d005e1c603c1c1985dc030860068f380310e5307a0a51025012403100c40581240d603c,
    checkedBlock 64 3895336 0x2660101aa80003330029f8002fc00603001f8400295d0800ad804b14004fc024044013784001ad2003b300bea60007e4c00a496ba00124e540021ea00281006d00130034c8006a2001ce801f1800a96d00124c7800de4022f004906ca00ef9002af200120c7400368400969001f61000c3802e4d40003fe00701003aa00e85000788014841004990029138cc007fd0400003f002e4064d0012175800c040266014a008009c600340100032600647cf80000ddc008415a80104114034240e414d40e505811c00a468075a02961a806c100a19401e1500d2eb00aba58860066dd6009312200aa22923852256802563d06783aa81f780a5580588500257a0524e836c4,
    checkedBlock 64 4503736 0xfd801884280b680614018406839060023dc004442b800da0800e120078af8029460038e0110bae00369e0022080146000ce000882508004b0300066ec003410640019011c009206d01492080031803c1007f2007418012680296e03be00489280293404001f057c2000940da807b200687700c2a500011e014b8802080290680d28052720330291194a02004c0a05001a38018830c02da01b406103e0a01800a58066e600286b006455500210c0c8005c803b009293007930020200ede00758040040000e00a0500112015fd001e4802da0800076014a02012fc00aa806818006d0212c00281400e1401e83780a5c100cc804261a800459002b7a01254297c1003503a6010014ba0027e840004308006101f402814001b580057f4003c6008002000,
    checkedBlock 64 4637622 0xaa048770098402452e0805e80b98021c01003001e62002ad004aa0059200af803903d0155000b803680060170800c3c100b901d0805680f0403d81488c8003300802003320052e100382910e814a13004ff0038205258e02483012b50007c0e080830150801080a5604850b900ca014b9b0012200f162010101ae033080204040450004640013980d7b80053b80a4401f001c8580293002f00078aae002a81a500024b40b310da01c5019e032200450068ae400c85852241e500841800fa8044339800ce014c0123cc0358600144c00768c03237080184016021814d40077d80b146801e29600b209202a26b01528403320184018281400,
    checkedBlock 64 4667452 0xb30149c0904f0055005ee000ca05f0122e600943003584007f4e00012c4a00646a0a5482fc06436200c2002052dc07b00a4ba7c0052225e00a58d05264480a5c64c0149500d700012b16620b0294480bf806407a8008c0bf006f2029370064573002106a4012400d00c8662006103b809501716001a6c600c8da052240dc0aedc000d7007f0214029bc048a300b900aa0122580a54011601b41860280c0035a00684c00abac01915b400a8e980544402465012412900b11300783da002c826d80120da00a10079c006101b037201306d89043029561002fc052d501f0a4bf052239036db900,
    checkedBlock 64 4679838 0x43401c02000c2800c1040010a801dc8074c02539e80026a0062806540095081d60128e8184802523c10001654006fc02d400952900538a442501b500a780382002e019404d80247301489280045c00a510b3c01820686008680d94014ad40654019020523000c8080a60190080b9c00ca924801948008032241d4064898036480049a3c0019028ac8001f201246c03c0400b6401b94c000c2400c31c00552d0024f14aea009300e08099401b41f300a488400e4e00520203aa00808010401afd40012700a5034007a80599395000053c0030a00e7c0040020006ee002e3ff000070e8007f07e80a491e012060a457009fb001dcb0091bc8013119803aa300644640290e501c2d8030a0507f00346e0690500a8,
    checkedBlock 64 4872808 0xf4801242300220fa8004861520291f0048ff0025d3002e80128b80a786d8815803630050a00738c02c63e007ee802b8a0120f500323a10041020e009073004130009b80025a70077012e804bf00381006f6006070041200f20d812d3805c3db001301e18995003ac056d00368099c6000f1c0110f7c009c27201484100008094466805e0c002dd800888ba0067ee000140542120800a820bd005408126800a88df0055c200ca801d9801322000c594005270800901d20011fa000a2800f200c1d414300880bc010803a00820030123f30034a8031ec006810010c021403da006100d02405c011890002980221640421b88020829c0482603a100,
    checkedBlock 64 4906043 0x9d001810005400f980a7c01d080a5ec0120ec02d98019b1a0004b904a22b3031012e5f0028f814896a027d0031807907ce00d0c81dd40182036825b0053600311000f2ff006b00d2800c7740051b024a2804480afc00f2035a006e4044c0297423e801a05d003c82781c480285c0039806740079263000808004e004320051a0029120374012464000d602fa02e81490a0022400f080fd0120ea00c26008e804aa9025211289a5009502009812a01005253350036601c100cb802a100e280537e0091ca017205b03cd801b2012b99500940203212a61006680947458001ae01102d4008419e40074c0d3aa0048431a001430,
    checkedBlock 64 4936488 0xf1014300fd803f09d01f809200240b00b380720968034e00c201ab80ed101b380a7580591c025b14e2913981514900a16805220b0292e809f01c83c80e0806e06505040249e4010b800f8400257c03406fc02a200258100950141803d03ca01d8120580ca80a206030002f003e81f6004b0c019600ee4003b2001c417b00e40b4801c500e824310165c0013008680f9806219c0f01b8016602680a18033010c400e20310f205b400102942025014294000d700de073004b4f00a5c14885700dd4027e0194083802414c0134600299400359015d8600390228052987e30035b8053eb0024,
    checkedBlock 64 4955406 0x190801007217080a423aa00690216080ae805420082400a2c1001232200b900db801e6c00219400085ca66004201000f00853080334042b418000aa00e3501637a00f76801570927d00642f02080c8126980925003b0408052e00202002780130803ce00c8808720043bc00660889fa006700040240c1a2a000fe4003da02706498016b00f2e40780800f2029c60004f004456403381440499f00d2e00ae20076800500881aa007f8801568022283004e069008a68002b803acfe005422227006fc4000d022138801ac98007c217a000fb8012d4008a0357e00061500065d80280ba0012284035b002f700190aae0022f002e052442003ac027320016c073ba001d3008fe08000,
    checkedBlock 64 5051816 0x5a049700653800fa020e0070c060e00ee402f900710013003902720071403a090c405970034c021a01b48018843c03c97401660060a180354010c4012310f205b403280c20db94c00013400d090050c300248b806ba016a0322cc06103680ab90125380aa80e901b404c0a210034a01cc15d803cf6804040344021900841b6241c829103a0007a80694300ac33900702029d90048a900b9005e01fc086803f82a81a4e808cc0170c006778029ae0123c80b90073c00474022e00a48c01278a00b90042014883a802940400120189807d5002943e014910e00a446220042060508085f835042f5006a034,
    checkedBlock 64 5083320 0x9a052a01a21000a6c5001206b002480832001c400a02930401060148db000d4800f326016404300933c05081640a530801ac06db0d70006e5003c32002c410e801521808f01e4703782281f2ac522390154e80bc190b603081820161001c0ca00e01a246092500170528819f0021830b0079f83883940478095400da500510402b00180798d00820941cc0f83ca3011d00a83227900520df80242f0110452002105c18400406402022c801a4703214322410823aa8002a143012d00fa0438012f9c0002024f90145c0108c00fc0e601430017400d01c8018869c030409414983000c200f680,
    checkedBlock 64 5115112 0x3a5007150241901887102081906f06d80e9b0162980cc100561024320646540190209c122e0e480c30190d40c200d401a4800c4021a01f4069a005d803082214ac201840c208a04a80c8297670015a014bc160b580be0445b80ce02a0494c0c58044d001c40671000f858e005ac002c0296e0c414893a0293f60076401204a0088454019f02928c127180b18005e0052dc158291354052d6e007c403a0e4078840aa09204f02ab00393500590d00f2e405904fc0246e069812c0db4056b02913a1d132029641d406501380a508188088e8122034,
    checkedBlock 64 5123309 0xf601b180050221ef8019c1f0a44be052346004950038832b0070b00a5cc01204a00dcc02bd801a82004c9003c304016602c3caec017a8053d0034aa0644702481d052442004e80e605ae007893008080178043200d82912077019960011a00c82b50018411a803e21816300b6803983a814958a447901b64b0050fc80ffc01119b00ce051489182910c000814bc44293180c2052cc11e800122501488b6d86008a01f1a40b1808f0148407700294e0141488240a4edc00a1014c644008071cc0193164078dc0aa02d014a406443c14928042031401580721ac0a40981c85a80ae0,
    checkedBlock 64 5134888 0x91c80a80a780587264c514b810a4c814111089054cb8029e8013e0444037828980151640e8e52e060800aa02023c12e0222630050c02e0a50803814ba200a15442216d0010c205e052ee30006a803f80fc065600a100c870a006106e80f82e4016300c20222648019c096024eb017a6003e3003c1920056e00e22003ad040049b2026088d000775440032159005207090305211629040aa013c08a20039ac0590120039101488249c2006423a00820f849cc09e1001670064a0090a4140560646180c20da04a818d80343c000fa0071032403ce055e0a44]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group5 : List (Checked 0 11) := [
    checkedBlock 64 5147450 0x5580560c100f10201040540e60fa0786823a01581915300a401980125ac0220ca801080780c209a8040404f40346c8064389200a046ff000490296435e801f05d00998032401496034bc90015382911f38015008291e0124d60024235201484a0a440b01105a0090c0452b8091b012d0c009822191006702a091581e0c00a29088c149fa8019500abf01a768800a74a00484a2002a154053fc0249dc01c6e02cc7a007885400d8cc121640220c40460bc0ae2048140a52a02b2018400829e01d0440cc02707414b54013200e20,
    checkedBlock 64 5161700 0x2b405225302928402b94006105d80a41a8026814bcd0006600a53a10000f4014a101c600a4576400042a004af84012930009522cf0000f468000a40f00d045005178014407a00540f80a5120048a9002421f2014854403f3c006b6ec031b8050b80b284012fe0a085227a024a010507c0243e012aae0005200fe02a05bc0410221cc067006090e172e002e0aa20498d00fe141900ac28a01e6e0cc2280abc54b8a880201558c009076b02c0bc01b780acc126a0c89201a041f03711302a24a003f80a510bf010c16a803c4d807103e2008f035a01ba0a,
    checkedBlock 64 5298748 0x1ddc005628800c885e0042142c00aa0b780529406a802402e0058280198a00310444015d900a4466e006aa006a600341aa00645a80a4481b3801b540123802912d000b300502800b2280031027d00120d0003e802e40a980495100c04003b00528020046c03fa500032c8007c4a90029657f0012a405600a45020c800621e900a48b88012883c0a55500a2b001a082800c88a06d8900730028a8028c0528940106c00a485000b90014bd04cb00292e803b6006d016d40034c800d06db4200914009581000204acfa0017600a48248014887300a4e4043401255600a54000b0052b414100a4e8400152006107c4038e40017b00148aba0007c3000da01828006f2a0011100db40d00196801665464001e7400a5748006f400610327003172000e10052c48056200a4e40,
    checkedBlock 64 5355702 0x2b81c0801702da200029007103ee0091b4077e400550293f48002ee0052dc803a80a4e7600141801ecf0028c700499602e40f24018413080274029c01a67a00c32003d600523d160000d900319c014b5c00a520fc04d8074a0031cf001d5d8039c80525b700b19a004b182927c1254c02a02812968c029104601328044c800a4f8156014aa100a48530052903300a410a30149502b80a52806bc0048e602930300184801d3c800a32c0191f602928b50145900a44ce05c801f0090bc052a00a480340ac0190f700a4480c60148610020403f0803ec05c81540939814a02019b00a4e840096061003c0274a0019d8017c0a2c00a5,
    checkedBlock 64 5399452 0x2b78016c10d00f28201b405c00482a0123f809d03e10bf4039021610008185001ca002f601c10056180920fe001c3e02c3e080079cb400aa077014640907e017d01ca4080ad8014a64041e00a54c480645d02483181535000b00485e01278a579000480441003640246a805cd4001780eda00f184003802e6e000b7c007c5fa00f08071d000090cb00242852bc800780a4ee8021fa00149284001b809f01dc079be803ea00c811840190a5a1400ee04410062091ed005b840025b0030e90001dc01b41180129f40123480d24006a00a843820054103d00a810096005446f802a66401e202925080089a00542004900850409a4018401a034100,
    checkedBlock 64 5432968 0x35201c4136c00a90197c006104d037201888014bbe801d0a49fa01488f0a55500904014a503840291296014bc201140ecc015a01a2402ac9004906037f400eca0072052022826e017d0060802a100a8c01492c402910360148fa0019400c898c014819a00d231801684ca00a932004843802e407d0148e8091006568250326980074029704c0766019c0d13005690f072a0022802b57004810a0037900e4401241c3802a54006d01194009a02912f052e84002a0226a002dc0704041e00a8400820152a0246d0172024a00a5cd8000900785e020201bb006610069600e4f40019b8013e034e00f14a801ac07d8034605248824,
    checkedBlock 64 5456756 0x652a1802c40381201606300345805241da0024ff40191fe015020058048238023b6000a4078f700e203e0686007c20035c1a7ed0031071040d0c08004401a301e100f0c801a66088fd8063035c03c0c1c41b700fe01c900150b009366801c1602cdbc01e2ed800aa076052524091f817b00540cce01a34223a812838b00344a0620a2882481117e80210504157009d00e5801a09e00c8490124046039060031c070c600c82d401640ba8024fd0159b0019c803c4f401c41ed009101db007907ca00dc80dc8052820160dc402c700621f40a20,
    checkedBlock 64 5468696 0x239001c204a20083001720015f20244bc01c8f00b0b7007970a002a814405620a4417017d0191f000c8303c001485668009228148438b400210b99001840658029008011401a12403233c04905b808d5000b8109c011a035a070f40395014082cc85fba49e1488e829285c80522090f06aa005e0294a0ca048d700bf9003a120be00dca0090401f41740c280468052e200150037100b78049041100388061c845021a01f405c81b4090a2018080260f4c033fc00780b9000fa80bc98004310026e800c43cd005b40298800c207b0106180054296fe05290840a4a835e016e5ce024,
    checkedBlock 64 5481358 0xca80625002a9002bfa0021813e100010a57e30002901b60c06b00a5109f01496c402511f052e0803180a4b24000ac012a0201ed00959a0039c0052a3b4029480ee004a2418e02951d800d618004af0bca00253580e64012b303880db24250012889a02506016052dc03ac009128149d80156002511c02190052802001b200db63900289004ac0806e60094249000f3200621003f200a5f0400c0806d403d900348ac012b6d98000d700250c0092a44914ae60088379014965024e81215401b780012120489834300eb01c0f6002c08c014bf300a4bd81489b0a523081040fc093a2011d7000da400a5ced807105dc02fe01d2014b85c0fa801101b1800cb4003af480126a480088,
    checkedBlock 64 5547720 0x3812698090d0009d00520205940290c80826004c2d9002b505226e7003a1201499502003c43e004a14300c4062014640944a4806aa012a03445401919a0291203a807d1800124008400e01041d6c00e4440051a403216814821a821836c044214800ce014c0125980f01003f05e18003f400e72806424200c2017010c0c3400eff8059506003ca3c01640c405448100a94200f500c20585d08005c8030812813a300004802104a8041038c0341200519900320e20108188086013c011056400ce04501216e00da6009680417801c40bca002301fd006500d9034201ba401a3083881e9805503c,
    checkedBlock 64 5564476 0xd40526b000b00a5b81c814893a0293f6009c12242209e92c9ac602f201dc04c0919d6e006a0e8641e260aa0be04f038ebf01676403c2c8059006091c6981bc4144c0144187404390e65028c20560223a0160d1a14a807380a4a84052278a44812c052c40a60293040238148db0044200f3081640224250813603308005e0148679a000006c0095ae0160801bc4028a1006c0af003b548004a461402301301fa1002898191f500840dd0043031b003964058843000e7d0057b80906100643780820,
    checkedBlock 64 5643052 0x1d4054501913c405180340ec1259c08202c1c872402482fe01c82c29011c01c82502b80e1cb83bc6b82b6815800c035e05260931032a818d25818c0b0ee59cc105124264728064083f049d8392030a400642ac800c20312005120130400c8d360052184400e439300490202c0021a03dc801a2170032001c004902102938401b406101d024c018793080402904101c2040261015025403869e2a100d1e0804d023ec0011f04b580f1105c0ce0084863160274052c41282978,
    checkedBlock 64 5647902 0x4b0127580ca4800ea04080ae03bc04b80543024f68070f200b350801e3d402a83c814979024bc189014820db804080a21a00bb801a3d032149058a5516000a9007102a7003e1038016b005700ee0e30121703a12000c620bf00a2062052c40bb00a9000a018404837200106ba89800fe80321320184198803e2c81498c02da00e6023015bb009124052c010f003f2035f801117d803381d100493980243002d01f17c0b18011cc104872012260e180387c6b18077804435c033811049a2edc00e540c019139dc64c287950aa0,
    checkedBlock 64 5664828 0xd15e81113d012d0c01882480529c0b090b04b1c00624038de01715560039f01435400ba07c1d1a4b80460148a024f78076902c76a00781d400aa00b0152a024d414a01ae00150809220020c20d15a02a80d9037818d011a02482210071008a590c9011e03e0e66458a50807810c136039960d029705c052640103b11c2a5080760a50807066a004d0083028f007442e00f01d0055078d08028401840640f4401d2018878402da01ac052840ec0f65800c607e4075039811600094b0241c14b00683f2010811012400ce0,
    checkedBlock 64 5676062 0xc8410004033201f052a63c0322581241e316e0017c0524fe024c1004840103182a8009320915c012d0c00c30088c690019c0224da804794004d80c200f40008981a5c00ad2244030f01589803580614aa2945227b02b80d8801515009002801dda02cd9401e45c02a808600091440243f014a0020f780041ac2ad81224200d900d063402f80b98010a00503c02492401d0500b0540782a02a823c053429103c071402c200c8809d01a6780c8d901241b40e6e0012807c3e80b180a414020249ac004843d80c60,
    checkedBlock 64 5685722 0x48900102002e8008580ba780076c80e732007460297e01e48d800a360607803b5e01d6b0024c41f001ac5002949af00e8ca052cd20306200528a5462052a7d80a4a028149087440f010c0e4400e5858292003d2580053a40242e401908820833a22e0fc18005101102603380c52238c868003088006216f00a205220071018a00a49c0ef40199e00a4af40783b00a71012320ed41627e00f1c4612c0dfa014cc0c8550b900a48210899408601a073680b334079ca02c83502a225e0054f40]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group6 : List (Checked 0 11) := [
    checkedBlock 64 5693874 0xa421d08202d804938292c802f4018900ae0304095011b00ab1000f833401bd00138034c9019135400920cc401d480560f203680781000190028e400c207e1007980e94800b080527a8048d002945016f003afa01a80a58100f6f0014888005009471009390014a04026a0095904006650014a280a8c00a50804580148e8022400a400100059010a8c4085004000da004233568000610204052401e600920090fe8015983698058975000a8c123190032b4014c827819c053c3f414b67403d6056c76806282a8e887d00ae0414015b4093dd007320b3db00789d802a83700243091e11a04a80820,
    checkedBlock 64 5790828 0xe0524f0050803e204052316203e02406080172003c40c9018801034203e380104158600204039803a01004900a5a08023a018403820030a025300524fa006780a840179004310006d0031065401d0a0034290820024227e80e6a00e901f340082037ad000a12007902d80c43160182015e00a2402fa01e41c100ea0ec0a8475c015041e402a040568015105600a94a00d82f50002c01fa06b402c080361920143f40d8417e03283a500790543a809e011019802104c1041b6024fe6004bd003b0297d003b006e80d500a582801260184141008528009206922a290744c5000514144049510088e8681900a8f855052088,
    checkedBlock 64 5813340 0x313002aaa806d80c48047a005ba01d602ed0007010c8038e00820c830019901cb00927000aa019434e7004845b0053a034141b80246f004ba601120097c53c29128c06c6006b00ea2c0166ba00c5c0528a00924f006412e00820cb012130353003d807ac50120980d74003e01d02640014e8041a0a018da402e81ba802df003416a006435402483f045c801b700f6c004c0795300f01001c4bf4001701d6414e800eabc06f200e16c014992c40075a700e9788074451803a910b00a4083b81489ae02370078807c30402020053801c205450001235805224422a006201810060c00a5940,
    checkedBlock 64 5826616 0xd48057406080da06e053600edc00f1cf801c4181009102be801e40f6037200c67a080ca48480376010c800d033c4ef8001fa801c8a0247e06218e029020f901a1a403a81d052d08075c0292824014880e80293901f2014883b802925402481b414a03a30092a00428884a210b21740840811a0108081bc084f5002842a05021002002a042840a20211d50006d0052c101ba802a10010e005256d802912e4052720179003cd8019d0042e17c02100806d010a6100558084cdd0000ff001841baa002fe0185006c78034818012102602e8194056b80929f00125f400778038e00730076b80b06b007dc0a870121e200c8cb804105c80544,
    checkedBlock 64 5851548 0x3ac0721da038a01640497100da6004c9001e339003ea01d5004310058a00c4131005b401b50030804b004fe50001c295e02280630a27012588a0086f03980251b40143c0913813b804d80e2d401238c026063801d49803232c05216603b0b006b202839801a3d03494150920283c8012160aa0eb01941d500911815460034c03714015eb80390108041025020403205ea011406542329174064480d200c85300260ea149089366062025ed015b090217a05b80fa05145011500f20c4806852023900c606ca004300fa0,
    checkedBlock 64 5868346 0xb8650070240c16d8051403c43c01ac0a8332050891217d01f8297e80252e58074344a0051b3002b07207828208173038f0a811d01482080e300664019c034fd019008248024048d50001d00104e000301e90387a01b680a378058f8094e1493c29134814940a4028381288783550015014a502a0903c06a6006a032300692e0a44d901b98000a00d5814e40a4426804230022c031480535200c8578054420a49014887c0b9017048b2029500d480693500c86e052240a300daa005b01dc8025e00e20,
    checkedBlock 64 5884014 0xd4054ac02c32012e5028881489a09288851f809370125c6002c3229001562b0be07628c81278b303f2004bd0af20485c09dc01a500711403a618b402a1078ae80294201c24038d0712c97401a380a6d0125d03a00c8006b4f80c8d005160654f3014a80c0a4a248069220644ac0c83038c0391c05879400e51005150246f0190a8190203c0c88a408a60043004a984000494a252fa00ec05bb002f1003c641bc010253c14e24482a9d01d40ec80,
    checkedBlock 64 5888054 0x36201084414033e04a4998024141098c0710216bd010a4194021320260422321342009c1088b8006d0085a07042e5884a827c0423c140c00ed4805951400f0b98016407c09224069808bc00d570054b8093507410200e41f601940de03083b40223a04940347c8052a011f00ae6048ba02480cc0710538084c100d0804db003920085cc98042640310084424242015808530800b81093170007a400926404bbb00e62012b280a22056188094e00952910464e00ad6000562ca00582700e90c0121d80986a071294882383a200eac076b03,
    checkedBlock 64 5904183 0x181bc0c900e9380592500d52014e211094064128064083f049d8376028b00798700b00b00793500aa09580517e00933c04fa0167c00c8a0c014809600a59098c01495006a00886b8042189008204ca004e807500653f00de39402a839815929814a8028202901fc0283e6055f024d16406409392a03780a4a100486638009900f8d605ac039c038620164dc0332056844710a451020802812470316008201f063901c1b1c40f88e05ac041600e3e6006414600b203480490e8033200620118c01708024,
    checkedBlock 64 5909678 0xcc8049e40884a80745400a2b80485a02c60304070e0c81f015403700048340492376017048af00882a06320286c048b40b18077802aca70054c56802af280549380a8906015489c0a8102205444202ae1005a803b3000a4018d200aa848518030b80308147201911881ca601931481e1b80aa075015210064438804b802980382140048ee029640cc0720bb80238239007e280344ec01580aa00f120154980243e06c79402948a01a0a60088a60745a80a3be0048240ae0cc80765c024020428843019020,
    checkedBlock 64 5912347 0xe2e005454000480d6025c004b182be14880c0da402a0a84254109c0a8106280544540aaa4041c038824f80189004700fc80c4200500c003503c8c1c41c9009100f601e406837200b8148a049d02906101701d152005c8043200cb00a544c008680640380f8405244e027820b00510b0024f60445980ea30054b024f2058c02903be1907c0aa0ac142680244852c023700220c40792034e2804c74a00c85301c5028a4049383635407c0080b5802f807620b1c68c0af124303213c0410620929811b807e600a,
    checkedBlock 64 5923054 0x3e02aec1550ac0198416805430cc802ab15689c00ab45494c02a627b80033542a4a15132280066508402b25900a895033548055c01c41b0400c480d86ac02b2008883d00188d29c04c2f200f810c01185d80f848805ac0198055aa0a996180156cc02a44900544ca802a910700540836c02a26580543b6002f40795b00e20141fa03a0c480836004106b80fe0f607e834aa06205408c3fc05288200d3981118408401819404c0f203875025015082d00a820f4054081680a89ab00545e8032a01041fb802340560446c2104c10400202740,
    checkedBlock 64 5928027 0x7857400103905a06bc018eb858520307014309098190220208350498dc003201f1983c20034002402024642bc801425d00941e5011824d865402d0311803b2015250092c4072702c288078ea02a8056015e8246a065400340308272018500ec0ea802c401c414821640ba01093c05e403b38166180a5c62052641103b10780aa3500460840c0b2042d0f085c4c10950788542028810a10342174402442880884da00e10a102c214748005e06b025b00096ca00092a4414195806c156e402ae11200557a802aa0101518,
    checkedBlock 64 5937688 0xd876b1cc0633802b48a322e1040b091c4b6c0013a00f04c06b0543cc155090e17d002202942071018100b500e81c800a74114034140bc175807e0f451b402b072807853008209c1cc05a03ce5011d012a02081c8c0066401f403409019010920f11cdc0007d400f8ea058c05880a4a07d0e9ac004b448024cd101fa0aa200a2610092a07415e8240d004afc013d003e3c6c0d8800f8f41a70170ec70a0c95982c381292bc3221c2a1a146824,
    checkedBlock 64 5951607 0xf2e0050aa0090b5006f2029293805613a03c94198220f0814900c0244501060760e440524a2b038780d008205cc0e300f28601330046c00fa15dc0a44c86a170d3730120e3d00225f09247a8170d3d04c600ae032a05190320d81510a0289c048a480da0160b9003c3f805906d8091dc05081e480308195006e403f600a44805f8015d4c0019b002568a0002510a4411ad803840311a37009080a800a740a0ac810482096e8077807dc02d40097b056a4425f4003200f380,
    checkedBlock 64 5965677 0x3b814af00b80a54a0525d0a44ec14ae0b8a003cc1014af046e0025288053245a05b808b803ad2012320a590b501a34600ac0158019280ac180490a03d02ea00721fa0228061fc007e0038f20120e80a510228032041540d3f407506540346031500576403c6600718805555014c5802c57019502a0a012260b40aa01bc1320309a0068fe0222381d0c500a658048b055b8021007f04c2b481488cb900d0522450293d0243006448a00a42dc069b4027005394024b605c80ac09d01d032b41b0649700]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group7 : List (Checked 0 11) := [
    checkedBlock 64 5967558 0x1781e05020825022cc0629720e011b0172400a524a0052a06a00a4216e0148a05e80344e806200e80292200b01114843f01a040227405c8068320321a814890290244b80003d0072bc01911b81880e065f0a44004b10a6a012252200256700c41dd40c8a20570660e907520cd056880b2e04af0af1488582a2214a240414aaa0170ca028488c0e8c01d819480a11c8550330dc04be82922522230295cc036a8a80c89be300f1c10c8f16405093a1b5c00bc,
    checkedBlock 64 5980879 0x5004ba828c8122436300e4ac282932b052ae0a494522342948b82a040b0944a85219f0004c0d3a814a520293c121e2e0cc03814bc500d05e018838a60f414bee0293c2481e6d03b09206fa0292a415835034a0524224341d84703caa06b05c0972405789145d811100a5048052a3340295410d801a40c0310050148301b03d1a220c43c1a040308502f601a7b0310314ba18900d3d07902c880602006212f8021839407878400e20bb0116040a00c2300225e602b0,
    checkedBlock 64 5984815 0x34401a225c0398347850f701ff6001c2100a4411c413e802040d2fe07ff0030c10014629124b80113804e2800e185001905a029185ad001c268024344011019400e413e0162c403cb520059023024ba0444080840f80aaf000040030450015240a5cea0521402463a0071880b317801e040400230f9014b240a2419053801528260525108442414830018095a1c0597c0db717052641ec0444d0a9e8102032324c0052064091c8148408b800840c818407b8020200c814a98c80320cc0490470293946000bc1b90287c072138330,
    checkedBlock 64 5998220 0xa40c810086449e07ae018d00f2e1bc07e00977200092344a1a77005ba003b2125c096209640181013a037601ad004405403c28e004c349003cc4162503c66c5dc03ce844320d8da8070890024140a8440c0151980e6072f02ccb014b92c0a46018114170c907320e505020b1c5fba292622246054a0e80a92c8054422a4d00674008812804212e0322e81482580e41e405840470294a0526eb800280780500e204c10606850029390049fc200326200569a00d60bfc00aa55800d2,
    checkedBlock 64 6000732 0xe4188b1c124c077c02d3025b14f0a5c0e05150302077825d450b0604a08012d0888ca527008add40b1f075209193190e590482700206e3b9c60a6c162825115891290125110af412309026000812ac012c22615cc0194ba292da00a23100903600e802e805bc67c0a7858e094c1a58442544804861273430046052c9202c6a07482894049cc8,
    checkedBlock 64 6003251 0x7205224e80a4ec0c9c01910d008bc0081005f60159008441760042107f00a5be047947021128601081802080214608c8042d06602128620423c0c30085b83481088fe0210a80ee047a93202178c01310042f1aa0217080714010bb7005e1003a1910078a100aa0dbe004f04ef00399f00582d803c73805902f8091da01a6063d003654014ce802450807448500390f7806503fc030802b400223a00b200d2c2014a80058800a8c401213200920fd8071027a0084c100436004db0003280085c63011e641ab008441f80424201fe00853080112011e9dae0005f403b2400a21ca000b5e099004b88012150016238c002d9f00912220a,
    checkedBlock 64 6036028 0x23404100c80de0818070cc02c268063500a508988322f40320419824f8528d01740a5d0db01906300c20ab014a9200e38021a03e405288801080db741f8148a0740a5d0a8529405a0293f4007c052840fc0a4540b205238802740293fb0000e801f1820346901e4dc03a1b90079a02b3201254809b00d5007c6703f80590068dc802a14500741d200ac184048950088da0682900a811804f0678088a9019c04a024fc148dc00ea00ad2900120780a42052018280aef012620ac1ae01c4138803e02e0156009500398032015e480243d80520c1120296e0,
    checkedBlock 64 6040782 0x78524b01da021a02f20108274023833a01205a00881901080e402783881110e0338021266081c039052f14a5e2452f008290e0594014bf02f02944316014a61f8297414814b6187000449148456c0290405600096b029107814b2802215f037814bc0c80a5b80150052fc03100a5783c52116d00a5383c522510290380d9014bc742170801880528853c029053003bc0703019324c079cd00a4600c0513401911381d481933b078a40e8e60322258088da0421fc0a58803223e0a49400a0128a053909a05218e0390ae0525c1128038120120340310,
    checkedBlock 64 6044184 0xe053c29128c04f81948034fa044713003083ea801f04be0031833406e807260034c70150b480284a01229c0223c81582e403b3406f88029a4068bf00d0481506a0280c0482c0860090111320338168148870a44a40051014a207100c1020b00321602c403f83d066c04e8091c00240524b200420bd80568078840b30021e56808d803a401b84034620444b03080f3004080c40dd023a01a4a0c80204904a0ba1002bc03a0c803e0d34d70008601e814403207a01841a100a5e2c40522700a2803d0f8760ec09398110e210d8549024,
    checkedBlock 64 6052398 0x9206840050294206414ba20121d44122016d019700c207603ae2d000e82f601b81fc1a40c405c06081a82ee030d01e8210ba04705244844720a410bc13c1d088fb019c1ac093ac04f48002b8035e008601e50c0293c06601e3380d422817203e025f40e60678028400e42048309896401dda0321505204824f080440b029040e13c1b60386201648c030d015b8241cc0191f820805c049e602a9400d1728018741a01305258e006903bd01a1103c40e301160044038801201db02b2126d02182be01c400a03,
    checkedBlock 64 6063774 0x287000243c0a44160528030f880120728122927805a8073f029481d010868809204e4000a45875082280e908068261fe013c002803105701d100b0801d4880ea03ae8c0126803e0458c0120a884842421b40630542bc48e0968600fa0442080a5383104986029b800d052f190a4c6009814b47c80a51802069e10052976808e0522dc005c0a8101248ec4166f288069500502bf8122a0ca80486105080c2800875404903882507203500a7800d80712c4e052e27029320081d88e1546a004204181e40e88d01e0080aa0,
    checkedBlock 64 6071838 0x8128902922417e24c8024a048143a0249500492500214e602b0801fc1183182f002518011118048438c607200252291108048c7005703e3b05cc039402106f011c0f0a44dc110040a410584f03901d087900ea703e07440e400e9e5005a8005080306d9cc073028d4066603932004b0060024c050190c001226048d024a828814540907e00494d0018403ee01f070a0b246e291048a3204410286445c1e500405080620008980fd00f0c710620c60b8a0002504800111440748a4c6e07890aa0,
    checkedBlock 64 6076463 0x369005600e800d67c1d5402a681a1080a547414940500d222048108607180441e500338160c89c40b970016a8014c60245b8079202b240561083c341980a055e2a59511a0aa7403780e38058758b26406b828b04808320704107c1512302a546004080cf052780ac3e81e020820d1cc0383c2a04740120820d8c019900660346c8064320920641d1e007680fc80c90144c0d1d500510c00111a20150a294490a009082520240f77e0d9c051c2c,
    checkedBlock 64 6082767 0x3f81f604f80e0d015853600f11c04100f029440504300be00f00b005e11603c6f01a873402e402e0410444020402e042c00cf003bcc049df802621d0071a80c897014808a00904880111f0a4100a04f03f600e5165670031d20054e0904c0640302080c3a237036fc0070401c900056000526080683c0ace00a203b002a1a15140909804841b0290184018b0383062e02a781646025714082912501251a281c04830251fc00088041050200f80a4017b01ecc00d05e0150028029ac0495088,
    checkedBlock 64 6087522 0x3bc01808020200a50040029401f29800261800a601fe007a1aa0350fa10015e008080084401f20182022600f9e015f480248c50019d40180c00c420096050ba009019004af540147a003850003804a3bb00183802a70029e0048f280368400c46006ac20014ba003150040c01023400092a0029ca80001220018501244008004003a112400498029054200032a006102702573d9a0000541bb017d802b219e80b3d580156600554c070b4036ec0141f00f2c5450371c0300258d80499e640024a455004ac410157b077b200d105253c0b2070012f8a252238400928915f091b8048768001e02040,
    checkedBlock 64 6396472 0x9e0108624001eb00220dd00420a5008203740121c3003830056f001cc980320c5005904f9002492e007890015b800e20030121ad002d0802aec004f480118400e20968048aa037e4003f500124ca00dcc80017804a73b000d9c00e3480142c802512fa017204fe00950813280128e80b5009545c4012a190023200947a2c00079c018200cb00340200556f800c89780421882530c00118014bb8034c0091cc0526060047e00ff003e01950098801966d002560118180024d002971980154b00c89c401084eb002e40ab0123a3003c9803550064c0791003c201f54007a0fa032a00794004104b94002040cd401010026e00341ca8006402a00920a5804004007f019205000870048f40027c03040]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group8 : List (Checked 0 11) := [
    checkedBlock 64 6448440 0x9204479c0050c05b00483b4008842401183d4029925c2970c010cc0078e400a9980643d0210f414a8600a1400e3205957c00c2a80142b0091ca80190908208c12766008060075d001f8670295e400f0449003aa00ca80f8805f70035200fc0ac0760f9400fc06a014af2019c0c2c028404a8205439cc0644e80c203d015c1800296800883c804e01c0bba000868005d040006d00255e000cd00443b500270a7011240116802dc2002f7005180b76003407000ac40111b100842f810413c090dc05930045be000d8880143b009066d0004f48005eb0008893e00421988020836500480b400d99002628018410100844,
    checkedBlock 64 6478932 0xd6c0124840379009606d6014c087004980160ba800f32e01641b8802416401419000f0f080c414899f00c260017a0066900a2c1278a00b980ae2007f58028948928802f980160801f0d002808120db0021e4008f01b94001500d23e01684140288e0121e80b90044042401a065498009201a2b002a9271038c802504902d4024640068401002c80f0801c121d0309803381c880a4a38123e4030203a180400483e54007d01532024ea05c80483cd800c201e3ba0080805d80661000c80f05c00004e001087c06c21428023805dd00089f7002a900443b40210d861834,
    checkedBlock 64 6506284 0x56048b300b36008fd001a69c0034ce806207203b03cf0019e80a78a800482a802f20065005230071403219c4006205c8021c084161bcc003bf0149d00936d00642420802a0123b80dfb00024a001d1e00e19d001f480aadf00165d8025e30145602910610054410291e01264116e4009b004814c009a3003f1006340a7b200720b095309d401bf028d10048356002c6029601ca4400c877a0059056600902a0193000d803b205390242dc016cc01a500950400101c09800ad605223f80fb20001401202c02cd8011c40078ed80358387007143000a,
    checkedBlock 64 6514748 0xad806fc00eb00295801ac064327002908e049e221a28010838c20cf01010041801952c600ca4370191204cb5500324037e033c07e2015100d9c051bc0320c4042018296e402820124f200f2600908046f003580ca80a85cd002bca00ce07f4048c10046020165a30000b001f8037003ea002f00431006ce80338061068a5c002b020014b3c00eebc007084800c920154e400ac031007dc0a9140120ae00cc0df8018ec028d8121d4800b1800c401cb4802c0c6007f300a5a20048631000c8584102dd002403e00409800f203558050f80a44d8401b8c002d803dc0,
    checkedBlock 64 6530382 0x145801c1f00c86a4018408c0e3940017e000afc00ae00fc16146056d002201404e1b900dd2000680610143e1005f01894010b00a774001f814600d035850000dc01e86e4030203d60120800f80cc7002718012a466600c207b014bbdc00588094a40e001288abe00250815d400129c402ab80095040416007703d60090f28017606bc02548682004a8620079a00d7fc0014a018840023400fc1001180cad40614034564014b7bb800002400fc072014301eab000a4140123c0400310ec18cc0292f8481d00cc0506d985002580e660493100c400f004100f200b780a301c1f00b0230067c8028181246a00c811804100f80918100565c0004b003f0,
    checkedBlock 64 6605431 0x32070404b02a500958052e8643c1003101b2802e200f40881e08012081d000e814a830ac1d819292e204922e40a52fa06f02951081198061c0296e1491209045c804480290e8058524c4091105c81382910e1005280800980c4c00c406e100db29c401488144008300d1007f05480fa808852a0080802005901e10062038d4001a05247202911a149c81e28029736009260052e2280a40200130052984019900a55a30003bc01084580820ba040806d8038081653d800ff40505c0249ac0190bc082044127e600907002ee010e0430320570061001c02fc03a06002000db803040,
    checkedBlock 64 6629784 0x37e0191482504b01e822085b83e500024154000448d0111fb008c4033810e02580c8b86101a0acdc0018480148b0092a14844930038c0a5014990090c52b901bd00931601a060057e0087009058f83c1c16403c092b810610019e0294e80c852270e00a42338148214e02921cc01488e40db6900707210833a017601da9e0034a056b4034a101a1ca00a87e8050f200903b005c807829135c05212804e80f43a12ad403bc020d00154017300a6400c98093a007a0c500b18006c010c141803104d0009090245101e1002100f0805901454019e03168003601499200d60390,
    checkedBlock 64 6644564 0x33c06540041929fc002a13ec00220390d3806fc07a0c06015d0c8a2804213a802e4030c8918195380d2e007e02e0017e80641d9801ae800ba803b20072050001489680420ef0004483bd8000a45b030822814202f403e1381cb60320bd801285a80f40081c5011300c880038068e900c8ba0322413409184003f817940190a5fa025052820610254040194b4601dbc00fc3dd007d404f500218803d0529d01282942008527a18003d80a5984a44b8029489a0529d01db0092f044349002103c40148f00903052030115803fc038528607180f7004601271809070023c4007a108258230640ec0250,
    checkedBlock 64 6668856 0x96017ec013f802457500111ff00f705258e024f8c016301062003b80360121a80eb7001d0801d17900f304055064809e082b001cfd400b0b6801e7e402c819812154034c0ec401d1402923000a24903a2040720fe0328114061057700111d00d90068dd00a54020405588092c812418603880ec80160801040291b6007348007818400b20bc8048e08028405f200661002780958238000950052fe004297f034a014a0801b00cd20142b00c80101086a0a5ea02e19e0460f700ec01a24c241c00ede0043803900c8224018401d8027c08301085c80820084081a8386190540c20,
    checkedBlock 64 6691384 0x144876030180041007c4b80b1809ec01112bc00ce0b6048bd00ce30001a01b20a49010405500e433c00a2416b803902a0520498039026805703a500393c0712a00c450056d02b0f08069500a4d0124103505901a6480c60bd80749c02c70401b91002ad20125a403215700320401c092fc04c9000e0c84501486fe00a5903780522414e021a01f4068bcc00c8076004900f036cf0800d041010c02040c20610248095029068d833080010521f6007880f88c16b01768022153006704a092e6018b00c4400e20b3c01f028802d6012500770424024,
    checkedBlock 64 6699068 0x17a001cb60293057200190d002869004931200321bf0041068a4432052a0600184021c05b40191b6803081dc06c3801cc0ab1d0019037d0008407d801c86f1003c18073c9800f740555f002c58806ac0abc148911802a1e14c78024fb008a86006f00889610019c0b40a440dc0148c580125400c86010016417ac0090b8c00446fa00f4506a009064058c07580ee08e0487a0326038814a928019c8028c100480580221148016203fa00e8d805853400f115005902b024448022a06000e087014b0058cc803cbd805902c402406804e2c00597003f2020d801102ac00ce0,
    checkedBlock 64 6711415 0x3c64400340342f806435024828e878e0007900e9f01708b8034c144300ba08874670ca8055f80c8251001082c600e40806471d0023062807e0140a49407402a10089101681841d0de01ed001f81f4028c07c11147009c19818d019092024401370063b61906203082104302c39329010a508120a94200d203082214b460144c00fc17e014604b80a980238052841f83d100c40aa7400bc0308178148516001da03224d4006103e200f8828058c0210222d2019c19824cf01d2e00388800d28a40054291a000ae2804946c0088ab500188360a4040,
    checkedBlock 64 6726070 0x2f5004408b003107d8040803220039f50059492003a3401519c00933201908c0820d1e20d1002ac7000bd20051b4032370801840160228004c005474038f805c15a00cd900514200d8988072f80c86e04615832780537011480101081902918c024404213f8020806102018c03b2c058a78032701598245480646100d02044068830907001438010e05b1003212e8018401d8027c0d680421008020806810203570039a191140c20cf01950010dd440000b006cc0450346e600620640e5057241a051810280221ae01383780a9a00,
    checkedBlock 64 6742231 0xf85220a0a5f4011a2b405052c24d17205208480f14b8059f0028a50048a2032a051502b002807950cc1bb0078829269804846020c0f206e28958643c11040b982c700788b8026603f81cc29a1489e83500501a020e604a401dfc01124b0122f03d40ec1a26098c03081b20a46064142a39055a09161240740b090794a02c82f04970a48408606103a0a5720199624110a40038003ee010e0052800c84861036093018e801a19200a878f00156824,
    checkedBlock 64 6752828 0x9414b043003714924a00ac2e1ec292b127286000510007100c80a55149136c419014bcc03540388525540925817301d30084401d407100103220524b8243416301083b8148b2602c8170400a328025f0939660053003738055c29118b007e81d8349f015868c03514f6024985c80cfd01706928217002220052f1003071001c9055257102cfec0198a188048509b0190668349148418e88850a0908aba8162845226502e40,
    checkedBlock 64 6756138 0x44151f40a841489540b902a0c88bc064d1801a819102833801c85208228173012720038d60056120093d100529001c320b404606203c8515032110420582483c64324030809c04a809603443019022482e81c6c010c0fba01a3702b0b41cc2a60288b0156600464a528823f60181007ac8034d15865c03114f9009399b01983241c640c8e01530b0212a6c0aca21180a88852892a08b6407c20010522420a41700950149465003]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group9 : List (Checked 0 11) := [
    checkedBlock 64 6760616 0xf089d800829484a0620f4087003816210312053891b8190a80d0204849f044052003d0720560054d805a076386201e380aae058c8097215a0910180494042ba12570093c60030e006b500a7d401c8220146e02c28014f540092a9c00621040820ea052ae0a4b6d88ca02930600841fc0b40b180510110f83381e12320c52002d401c828200156600281f702a280c890d009d6002301dc3a0c6c1180ce140280320952027f003902e805e8018296dc1ff02b214a89834,
    checkedBlock 64 6767160 0x3d01908c08203127c2b37000a9014a4091460110b82a407501f3bec06abd4059483e56911b40225130afc127301130c00ac07b80ac0344ae05220e0072200a330190b202a38c055f0248a80443f50039053807482cdc14a4090ce01ea0a60804c00c03c51652600f192ac1780ca1d3b00f94e700b0e7006040a590121902a0d0524b409392a301cf002a15054c25136111b0c403810200ec03804058cb00f1bc059018744,
    checkedBlock 64 6774888 0x8404afa03e0958100476004a22031809471003ec012a0404bd0015641003840428a01bf0025420a7804a3a003a00940010000859a83f009500400ff0129717c00008344b5014490035458680e02a0cc0521803446b80444d02a407201aec38d81ba0a4b38160b80251d01410a44c480125022a922e02522c0095004a408a00941a157203224e01080302480106e82e2aa01860a520421183202c0461e40f949460c8790108612e0cd401a59200a8a85260925044074031092040809100e74163b4800d6c400579024,
    checkedBlock 64 6830444 0xb014f01fe02578f28078404d02568801fa0041055900204066a0040402895a08005d006105690029e00cbc00442040270641a3a006540218802be010b3f8003300881a052383d809424800c2012b80800b60290830018d4004a8498000b4800dd400cb00447ec021022804a041df00927b0069402f600f436b006a0b2400dfc020d801c0a00af8c0123a50033a8032601c500b480253a015c01459e002511d81492401e280088eac01086b80940821201255a00e9803301e16c03d900a301285d0005f0038500d4c01840ec802496804624006e80a423f81482196025020d9401217036ca601bd004a1e01480af6080ca803a1b00aff0009521b7004a99e003e40294104003cf003a7a80348095140,
    checkedBlock 64 6861916 0x2aa0184096029e016601d6c0b01a801f2402a70484b803209c04106101511660145c0036c008f804a0614010403da00c5801f88007809f7000fa80110ad80210ad8063c0d0360110d90014305b01489e829081540118334029360121436de1004e052b501a100d7803160071e600b1048019780ae2804850400c87dc010401300929814a460159802912e008c1774010a80190a10004240061407b03e90059010fe8006b025642be801af0074803a76016151001d7380e93c8074451803a901b00820f16622e0b301c01f780148760027c00a55c01aa80052f82f40286007e801f861500012f01ea0110320270,
    checkedBlock 64 6875470 0x8e8052a0ac0292c0b18012ac40949578012880a8025390186014be819a02953d405219805303a9015508024ee05c80288023a01be0140d00905e017207e80a441d4014a02005602944c0200801a8200a48d480121a60083001d4007e60280f007215a0208015004081dc0a4ea02610a814084ea017042a4a08481008c401480811880202029406101880e35001b10052fe00906a01720149003cd803ea010b82a0210080510a61004a084cdd000172005b016ca000e84d00122102908cd804dc044200a422cf004201180362c01a4c600886901186b0291242014844740230a740143980241f01497d0031a00c8,
    checkedBlock 64 6888874 0xc81aa06ea0064083c50032020641900805d8032a29200652310322405a019501000c406a300315003f0d701f50185008620015019d012500c200e04e5700009e00a7a049c40f100e601b5028c8148824095cc0c4182000c0094e1470a44b5013301fa8036200430052ee01e09018148918003900a51028401440bac00dd4057da00e416da60e500f34054cb0024c5014818137803fc0204013301960194102d600cbc6019249803225d0193660026080683758051e0a4485804cc0628080200c20424800a6803c1b6006b05d03241455c00918d006f2009a03fb003420078b70096fa000,
    checkedBlock 64 6918712 0x14d40032040ac500064040c120032d781910f032883f012c082ed00320607f5001952ea800c9411d000fc803c001f89ad0064214e00ca2002019010020cb028064c5c0cb6192b2803224a065215032040781910e0c8230054c03f0e84af5018300df80cd0103c0188215003e8071407300d12b814956019500f2011a007d40234c00247801381fe063c03fc02a07d404c1911820007c14afc04a0a5f1002dc018680a7d8064690290404812b7200509445e04a9180395003f02a806dc05e40297c0281490c01e700343a2006202d80332a0002478243416606a0a526011814b7c07280c020154a03225052080d03040,
    checkedBlock 64 6934989 0x394012a6c094ad9004a25550025318098804ad7a02cd22aa0129905d02cc4350129a10028402511700084059b4442cdcfa0599505d02cc782818012b49c025324b8012b8190094c819812881500954c0fe4012ac080252db012896a025680e804ac80aa009528386012a1040c028c740c6804aa04e00949500f6804a485009440d804a240590095881d816660801640251b600af20059b99300b33201416624880b32102dc059a61003580b322ca000b2002bf01b40255301498296419b6f500e40d38007014a7300359d814a220292ec1498640256e05120a440d0049428a7f80489e02fc39c0007014bf80f8297f0336014bf80540a4dc0,
    checkedBlock 64 6952751 0x241b0c8256b404aa4eb0025086d804ad1b4094b82012886f00ae04d4012b3280944d1012a20a500640801812af07d809589e01298bf009532804a40e02513d404a901900ab02017012894602517a00e0804a90e100a414404ac83840252a03c804a106a02504298128102b0251d0294032904003500820428042fc0e2036f014b202510f40590620b313140422a06a095d9c009d012bc398094d600ca012b0640253036012a24094b704a2338095219404a041e825109c04a8b004d0095e2b812b21c82558e204af09c094d60127004ac5b0095210c04a6418825127404a99009409431800f3004a21cd002508,
    checkedBlock 64 6958408 0xc206081f40f0a817ec0026a003ca82006b004c03c7805028091106f200b40c20e7012128045930019d001e42c027d600133004a117900954d4012a8ee02518474012a43280cc4050c2512706c7c402578084a6b00d603afc04a61b0353015e2512440646c25020512897094fd801581288d50094216c04a8702523101288f20253180f1802ad7f00a732b8800aa3dc00548dc05388f9c005520b814e041e829c496053993002610033760055e402512f201cdc0172400ea7a004a21e0e427059b21d8210e04e4012b3e802550d78012960fa8035240147fc00944,
    checkedBlock 64 6965967 0x39c7c6003e4147cc00b0ea01e5029614894602a145027002446051ac600f4803548051d5003907419851c00961814f094473806c6019e0398c0581fc00ede014582913940645c80820f85222dc0296a401f1006b04bc036d8052e0a446c401b48029c022148108170250209c124c34600ff4007ff00ae15001c82a530f4c019180a77c0123ae800c08099401f3007c803704014a580242b014ec00e25720184904480f2e406b00080cab00578a445b4804c2212c0420b0820c849830044d300,
    checkedBlock 64 6970426 0x44602e0297f81cf4c00de814952c02c5a07d82be14883900a874146e024785295c004202108d019a02be800e26059f4803b70154920900647980820f82a23180548b802830042818f00df201a4a80c415404613500f9b00727403430148b00b153801ba0a08484900a8720524ee025129492403dc0222340421d0820720484602c4800ec0582780316200508909580190db00820c4127f0262c00a4e006fb00f3ea01a9403490804c1c9003b1a730250846800a183d9003,
    checkedBlock 64 6974540 0xc81205028402c184010dc801e804a2402b008d4580008d401a4403c8240182a00a54224013046025792a80b009423a81187280f9c1fc00ee40518c02ced806ca652271402a0f4002494090c5252c0007400d2408015032003b2070c5800d52015e4802601100640010038d0145dc00908601b03700901d00447fb00341014f3c0093e8801630018400ed20591a400ecc056880902e80191ba02080cc048af00d3e00145001e401603a82040529430029702406483430804c3640366069a82508,
    checkedBlock 64 7013180 0xa3018380ae101243809b0321ee0d2a11023a0ca015af00909200aba814a4204a22b9034a2295f409a0689300b429055b0241417204a0941201a0c92e01e1400a1125354ab002804ae1a095303192921124a08300950069900a4b30560bca4104b03983581e710266024c07e82b381488940d414c0680500e608901941126f0121703d40ba0688c098c009e821913c0a887015220243204900a0b110794b20,
    checkedBlock 64 7015311 0xbc14b10c03441494dc02b0ec18b40252b848b09486012a01aa4028110052c81e80cc330528a09489b625480a5e602dc06c8292ca048a93980d4aa924c89a900c013601de80a9c600720b8254c155006c82925501234c02c600e81c940c83a05900a0902819301d2032e05018091d816cc0004095b280025f09446c1299811c0cdc055c25102c07e816c0d1640560058033b01486024985c81495f40ce0699a0217006e401462803b78070340156481417802c]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group10 : List (Checked 0 11) := [
    checkedBlock 64 7018282 0x2f818b006280310bd011409602bd480125d3003f4153a02b02b01e6a5301c1cd5800a4c8049270083026e0188020c103b81e47c02360034052905b00c417a010e04902c5e063b00a8f0120780c83c068104c24a822206c0015832701a2b02b08607882861288309566031071094844a2620fd80ea073700d016015822c03fa80561024d19b01ac0ec81cbf00d0815fe02c2404af094992893094a221295c240412b6401d03c20010522420a41700460524f7803,
    checkedBlock 64 7029868 0xdc12622b5014c05660db55052d883eb01497580a4b0318090001211288a52dc01be01a4a80c40104a820243b15c944b84a998033040c812afc0299489881138c003b007b800a00d135c067c03a940034de2006da400bc2381e58e00bc2905030385580070bd003cc14948c02b0f873ca002b21208945812814a21c9202e80621a481ae01e3640358121ea90029305223f80bb039814ba100c00d07e80188075002482bc07f500d25a01880a8035b027019a0adc126c40113c80,
    checkedBlock 64 7032459 0x16012b2004a44a26428d9b00e901a6803586b007f82a960160580257c14a2913a804940429f8127c091670009080143ea003b1a006e1ca5a6197293c1f012413803b4a0072cd00301c0148b400ac2fc074e802b1c0494a486015e01f20a31401c818a530dd004bf828b05222c402ee02010053e900312071180fe8144b00ac024061034bb812332d309b806840aeb012220a4c601e1da2c57806b82ae8122e0c8b82a040b09221ab8008300012,
    checkedBlock 64 7035407 0xb50048a2180452dc0040a446527604f200c80b8045e0108293ec01360127c2008833e006d81d27480491f008303bc06303480e83c150930004783ac07701b0245a804540584034fe07c6006d00f8a6078404e0f6e00ef200740d03ca52540c0802782b1c0070db002c1ba007833802c806601252a00d300d9c0062a02ab300485f00e808200720c080328273006100e7400111d02ba01a5640295000e10014f3400937a012400bc00e20bc1498200fc0a46d8001f0078bc074c801c03a231028400fc0198400d601d298b80008e01258809694b1580256f0146c0a4b0,
    checkedBlock 64 7084700 0xb872500112f06209300040809bc1d8384e0161d039c14a4ba06409c019020d23e0a51a01e1e81d80c8dc18400700a549003843405c29444006601e85a09416c07a1040852820405fa0146030825812a05a09c401de017f600551003e08d00693d00f381400741e1800ec4050ce00920404d8070400f80b807f078403422c01502c803a3fc0560030090e14843a80d352515c09e00bc01108f00ce0e501218a46e02348014e44009388148450b003a940157602457015838c0388028801f027802ac02f401cc0ad00a,
    checkedBlock 64 7089389 0x17052083292d488f2036c9601bc043400421003011c0c90910f0840e13c1c4088c48067028a44bc1480e01e300f84901f01202578810128703d200fe0c86215005303b401e80b200ec2d800883100881780421d20012d21102565019201be00ab003e03d007700de00fe0e606f06f808833a006701d809449d01281c021b003e1d201e1000a0310820a6007398c994c0f39a0148c460a632253a60c98bc520740606446446b80841d051501912e14928068014502681c84880a419c80fc0292e0,
    checkedBlock 64 7092782 0x96a0053302910948181b2038822405104ec03881c406dc0a785223f809f026d0068c2034b7c014618024f85501e100297700484f802202c4006904bc0320ec06280e3400d1981508e028e300480f0088b41883780a4040a604474a00ce07c14886e02912300197006214880288323801c4141400c07400565a00644a1804180b50086402e406404200c419812204c40193c1001830040808e803c0880798112030402580798408d8013806427c039c04f017b600700800f3e1007f78001500f419903d00c2073c014bc2580a44e0145007a063b04852205c02908,
    checkedBlock 64 7101198 0x507dc02c80e232903821420782aa8c003500fc028146034200a980b5014a10720f44025c02a9d0014075081d80eb89c0021808102cf007a046c008600e07a02d00a4380a3005bc00c9003cc027010a03d03224a0184073803e2f407702a0843ac0029a07d0223ec067066090bc04f18009a803940094e600f20090148dc058600f37c0527808200f3dc06a0c500da802f01908f00c20b1497021021016066808c0e110160da00ccd0054e0907300644e0820f849cc09a50019c07a02500ea40121909203081305ab80034400a4ec012642008101ba01c4032e003,
    checkedBlock 64 7113586 0x9b01c99003589405830ff7000245824a6c38a4476044288c0281598244c1494d002fb8072032de19309032b864b20c88a19484c8102644f832a700e603f0a10008610700fc190028c0dc0fc0f8009180b9c00f41740738c8641841f8292501390002b300e40fc3d8009780ea02202d004e1e29e029a01d3405748a3010820c001120d0c007e915f00c209b01420687508120e802019d48804603a279800142a46411e0084247620c89a1805403f00a05295014d00c2069014f012221a13848ea80,
    checkedBlock 64 7122010 0xd606e82928c164f0097e14a91259001250082970481f80090e70018c04080be03acc07206280010202c1060260ff031b007a01f0093806b804380dc0c817018414c093015100421ca0014d001601ca2c22c01ae402a70482603201810419d117053ca0016480015f807b806b82bdc0720a82080a819d01540c85280610314029e02b072c80b08d007a900a5a048840c84e01a041f0344984d28017900ff03d81fe04b03ea0260c90a200165000508221490c046c029680c0ae02239c02a19814883,
    checkedBlock 64 7137335 0x86a61b831a05241409044180e6035853c2b07878282083e1cc0982973c5233017065b84a4e82512c32a84c348101cc13829558089642913e14ba8022953a148c6003203bc14ac0c8e545e0ac412220920a2058aa03cc41641ec0a449414200303081d052b900fc0ab120c8528668002c80c8a0284122921804cc0155c0cc8167cb0028b00a9a0e16806dd80285e01e042ad401ad8ee18012d18093247900482122d40095881006ab0e,
    checkedBlock 64 7145288 0xa85442004a9261823052dc02829102814a98070641805068c829660160326f00d08a6007a062012f848d82cc0e9806e700a5c14889603f407501a0a402b026c01f102a78121d02e409ac01fa007034f410b806aa00a6d401b9200e0a400aa020280201630c0325014ea0240413606c3fc1a5a08891d02202b7a0121d8055d4057014c2029119405c81f0a441414be814a54652680e80a760522242e4078520900ca5c006201496b024b1019429205805600c095c,
    checkedBlock 64 7148200 0x2905c80b0a44e8520b801302929b80726029634c01a8a4a4c05601900fd04a4709446c128706a0a7400b20f082012806880d2cc15806403860025e824e84304e0a588064052b429291b62090297702d0718e841c8a31582b0197954928c9980740e4524c829117700a0d250620e14c1809a08e605b69101340f614882b0030188a720498606a1001c410d00cf05257900924810605d02108841075033a05760c8,
    checkedBlock 64 7149720 0x1c326e06439600b210358512b00380620122a03220b01933008e01c9028452243026e02860152294f40748a518025d40b303d06bb400d00c0560b98033a80524402913452ae05d4028530075900efc14a7e02bd05870e091a090d04d80140a56414b6ec029528149160a4c0852ec29266d89182928e41491e0a44041b6ba02880d2f40561a40d0814520245205c81683940a406b6e0f3052a0d1e1a220a8dc142824,
    checkedBlock 64 7150856 0x840488700f1032f00628289488a97300106080040ce15a912440221700da0287c048c7008845401c600902921208a50c02b01ee00280344984918000700c438201141540a641202403dc15f40ac0452e1d0294c1660195c0280e01267020c00e80621383040c301e0e808d80886da43a0a510ae0520e02e064c1a032b60649303220501948509604130644a827871f0006503481000bda0012c2b40578a5b207650296900257a02cc046071c0d0b05610b00cea014b0a44,
    checkedBlock 64 7162763 0x682abd01b901d01c50092c4cca9c00c3f0608007a180c8802bd50002c86a0d33400024440ec12601f85d00d060d87e15035dc0145001db825102140002985d3003f053010c04fc0614a180e38034754018838c03ff100009125102c05981ca4ea019c814868804209300044803400291c20d13e03b40305014d0a563c72c2548368046010a5d41468322cc02a081c29060a7060c8d4a105153d01502291ea02909124888048042010c20583201003e0347d019110644814e00caa570005c200a]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group11 : List (Checked 0 11) := [
    checkedBlock 64 7178776 0x8601a634094e1420d1120494128f01a27090e7000618010205e0e8701c85fa0004080c2010605e9002a8201c86340208390200c3e50480e4361481029f015064575002906d80498c088a5600421b82b808e009e60419663225a806520e09691e9004b24117003222a0cf08b48032081604b460e5a00694a02a17400241200113e80c844e0651022040808c06582e009e65e8065c0803255406443c0ca4684b020c962050194846000a87e08d7a800a806fc02fd800d01c87155f80d60750a2864085410,
    checkedBlock 64 7194676 0x134052640243606307c200f02014a203c8a401d064803c40804a07700e80c80542040011e0365001df100b273c00786ba002c82902a23980554c04120052d6200a4ac405223c80a5a0c4048310054225a01a4980a8160527c00c8034d400894380902402a6415828c40900762a0050255268128c6003b400551f400a97c36d20304a515e0292ad014889094483608016300800f230801641982512fa00a9081f8254203c156b901540db120dc1b6b594000240057e03d07a923c08b20a96b80f501c54091521002034e020806b5600d6d86a292,
    checkedBlock 64 7210782 0x4420078be802611040079a900b3dd400788900d8c0401a8200d19a00a847e0a5a3e2015f080244f400ab706f4800af9014881380296090149818400f199005507902922101488d40a4180b2014b08e0064cc3014b87d00a4c82fc0111087a00ecec0e1c014b8602952905265ed0036c900141829114201d110db52b8149a04202921a052233e0092079802a108a029043f052041f10044740b0401a10200c809019e24036033c97005c08005548092498018a40290201586ea00f2681b18603c301d98803be055480b23a801b480a4b24048db00a8,
    checkedBlock 64 7211883 0x344056880b83879e220b81a1c3c6c1c84091c78340e4815ef0092240760d0da1a68ac35e019d402a24048b40d848bc45471802210d045a1422418111310225c01500ef1c4203541490f1781c582e00406040aa0a2119681f012142205068c82a1504f00c4038f814996e03250155064476064790190200f802225e0446e03bc801518400f98400763e800557a4015f0802cf5806fc0a4994889f00ac110801a21003c,
    checkedBlock 64 7212486 0x1e149644a98c077015084b00aa70541512502a8b01b1400c89f9001640c5c0093b48011003400fc524af8024458058c01dc03b8294032217032602d90052d000140242901d640b0e8149090c81a42aa13c0520385812143cfc19a0049080962789c0a8157900ca2016224028940497203f101497380a5c2c80531912e40711930f201e6680d8d832e41961101a42a8e016060f614f819116150bc0a90c88e40a45c00c4014c4400d88801dba03,
    checkedBlock 64 7214382 0x3f4015af009164049c02702bfe01916c0841981c87f035e075d80d9052a80b246f0ab22160a8dc1509009344a4b01c70088fa80420cf80323b900521d2803e3fc05ac061c019085900ca702644d6032ff009091b8158c00542c1496f2814b34c03041495c3c8c157824d880443703f414901c0248a049c00080a7480640a100210e41c82c20005054000b1a80e2142a02c284a92525562142528bc0096c19114abb0178151142a11883,
    checkedBlock 64 7215886 0x1c4808310041040c40de06f8076380b0f07aa90122c8b0c81029445290500420a4140b9014a4043080212a06895b5800a1a370220619e0d3e1280a526680880c1aa630120c24e029054502953681590644bb805435c028cc04944088d605207830e071980d6157c0b1106e40a50888882a1940515024340893c0709003a359004219100c804e0074754800d39d004442100384a0069d900f2f900556a00914a80110efe003,
    checkedBlock 64 7218410 0x9e0780a0192b2e90196dd00cb6a064c0500cae406499032251958940cb90658bc066c064a0c058d40dc551911a15074064960c88e1911a001a012914a02904a052c82a0a4383c6aa03a23c0420cc0c8dc148420e423815c106803a2121ba00989720070740320905204a4213e1b610236c10786d8f02be0065bf200c98ae0196280c929401911f0329046408151109e2888728011810410e03f83081d380af20a2302501ce0a6a80645d0210a425c09c0e,
    checkedBlock 64 7220324 0x4849c047029381a34a00a2a0491b802a0180c978918a842880a417002e6005a6a01860a26059d4055a4a5a9c40500a945a0049448615296006c1907a803080e407c6502c603b404440403381c4a224251ce00ee070e08204e002c8670010e03501be80dc0a81ea9b01181b038c1d08e0360a201d2a10642703f02a0489d00edc1587880e4e04910cc0e81c08011330620b20014c18a0149710294c405263d402a506540e48807320292,
    checkedBlock 64 7222536 0x1822246001b80c41ea01141b300a0fc01200c038540143b802b00a401e694c19c07dc0a7e048b40830104062150a5040ab01e4f808d80e8529170c42e10e0520b37407560293c049b0c8c30068105424a822f1e00320e858804205603209c052020803e2a81b1df00f84b0127004b00aae06996028260127f02a0060144e024b78012117829052bef8730a71608252522443049412a9256024e38001c0530148708070c0a9701b090f8,
    checkedBlock 64 7227448 0xe1c0146b20039035c01a85b0292b007e900e5cb001b57002ab814960d480315014788024d490c00170038816c064c0a31b620080b5802701a0a200afb012460c81480644f80a409c048b202209601e20a4aec048d0a4c602c80c842880a5381614e214252d7000bc056702478401c4038228124c0051280a44b2807240a4ab405612100f1f066190f94ca442a0223b807d30034b854279002814048fb00889c1885c290101c72c2c8f019702b3052214322901a041f0344,
    checkedBlock 64 7230309 0x441492db1064012504949c4a2382531c00d080428168347a005c4b03252e600840b81902c08c1d0690a2c1906408434970120840c6680c40e0980585203fd01594091c1006461025020ce8922e9c0016401572029641f81a85b029452b2961f01f702ac52587e0ee80096912208a4e010d00149d052a04c02a7802887500a8ce0564d5801210240a43f05293803583700528a0a4810526070097e149136c40404942a4b9489e2fc59c00,
    checkedBlock 64 7235630 0x41004205809482301283102848191f60347c00495780d8541f0640938082052a0d05d005728091b2015144034ae81200c009084414921283f1dda035c152c0b18804a2829211b622c40092808024082510204b2f8006c80241f6006411880093f500447e500290f0688e223948200100a20c20524d40a5c301499e7e00285500770a003bf9006940a49e81e4902a39001a9439830012dfc024c868060202bd048074002562101ab2960c806a292385834025,
    checkedBlock 64 7237987 0x35c04a041b2802416806ec0169c0025702b004ac4007009483003be004afe017402508a00d56007a0a409561001b804a8403280250c880024804211fc08410b604a0406e80242e0598ec03f5002544807f4012a0801b00958ec04a900d0094c82b4048e50094ec09fc012acf00710256208780496e0257890013404ac4142c00906c04abf2001d5002fd2001a1005b600f5c0095233c04a855002a704a27d01d3900e404afa01a809547204a917e025120ba04a8a8015f002440594012ba1bfe00235002f7001a576800ba80ba804aa4a2800e33000a18012bb6400acfc0156215d002e40c859a1037700251d006a012a9758025432002e4012a774002e80b352ba012a008003f400954aef00006e401901100a,
    checkedBlock 64 7367772 0x2c4048bb400d901a14f0108400f884401e100e900f40f0654051d00208061c004080ca200202009201a0c200c8528901ac02f28036c07881bf803080f70056819d00d901906e900020750806201f0804d03ea03f500431002340377400b0806c80f6025624013a018207e8094a10055806102980c0100221f84008100c1cc00070801d87540257410d004aa8469002513338011084c00842ce000956c02512bc0692008e02222e01282148250209e0488b009d80aae004a8901b8257c8054804abe034253ea002240129e07b0095c08c012aa033802414804a10e60210da804a4618025117813600ca0095fc030c012a10578094a200bcc004406b00210,
    checkedBlock 64 7386316 0xf8686c088d10029d01d02992142540c02b406081d6033c8056b025484e0420f098c007d004203b00820af80408062c00ea8805882400d2e0158e024282006420402081b4049ce022080021bc8072152c014407f816c0f9200641e402a0379003606160145400c102ad801d2700c84e401840ac08394003e17204d200e40ac8019e004500318c01441803631601c4780323a0e861a300e9292da00c810e8204e02183790070b600b10200ea690074a4403a23c8075224601041dc093f81b0805ee00e102be01150133802fe000680199b800a]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group12 : List (Checked 0 11) := [
    checkedBlock 64 7396442 0xf01950289088240d9401220188342b44049f203790070c8903a8064854004d012a8ed0082a00a701292d402453017200cc025129a012a0200e500e8c034b400763802920f6007215700820874010200bc0293d400e10a854084008039406107a80e350024f004a47840094420804a72024a00a5cd8019c042e22808402009d004298400250084cdd0008a0428404202fe018e01d4c034e9011001802e80350050d80904c0525f4002a039c0e64010850c02082904080398038540583a400e990052890f1006468820a848b300f240330790104037900f607540320946e02a819f20069403,
    checkedBlock 64 7415151 0x987f800700e0801c127302cd8005e01e03e00e206701c0802c22df1006701c4038240a001481270e00880e0421d0a7e80483c0af4003b00706c038dc0141e80340f806866802a1304a5740944b50129c81f8241ac01d2801680f40c812aa13700dfc01aa01a980a0a0492900c14027c4007c7fc02569be006469f002501450018840a00a77c01269e00d540039801a4c5003212404a2412b8028a8023040a01ce03e5004880720af802b3e0122d80af4030601a49c02d0aa40143b00920404a7203e8084802500c92e0037c00f2560149e12a03c741a84ec037f00,
    checkedBlock 64 7424923 0x21819602780f7029c049b300cf80cae0078640bc0a407972035081e007a15837a0001801870058254304aa65441459810325408064aa3005700a6040a005e08a03cdf806a01d9000f40181fc14a190128844802222d007a40370254f02c4a10a50414a0401c0954fc00adc015cb8024c20442f02a403b10018380e436007d2029a780165680254340143c091705405028920127580a330c005201ee025809164055180080200210060410561002040dec01c3700c8da401641f90092840753002a8095040e901b74028f048f700a3600,
    checkedBlock 64 7432476 0x51c010c40150ce803bc018406b00fd380062f80042024400a0510012a453700250d9b0018862600a0f2004a25780886701a86380e3860064079003e0c4ad383202407447024320444880841bc0024624528ae00f7c00d1aa0150082522c128930b3083204a8863020403871fc02c2606d500af7014880fc00c81c1281020c0245fc0105c00118038ec049f8293c2b81f38004a2128910fc801b804baec04880f98143e02913910043600d203588068d900887901a5004f8024520442e0841d815690092c2af6019c03fc0,
    checkedBlock 64 7439822 0x1907d404280ccc0278a001d968032236010833402481688000a416403083de014202903e2ea01cc83222a01284280f405c05f403680c802c014805900240d20044468084359006107a08080108069f603232812416e02184004d01f180289003b50140b80320370051803d00e21291bc03234814820782c300fa401f980a7e806447808415817202a09440f012ac200538037300e6c01a8a6e0491a02118003e01d10295c064542105c182065029500e980688980322f0490788c200130129e50068fe80a6081d82540402507c2014d00fa80,
    checkedBlock 64 7448136 0xa05f88a8092882053a09441e801208400e37300f1b6c001208497832700508074a600c819e007c3b80cdd005150323bf0052802d00f41f812b800a5003b5070e10033cb0015bd6003c4b8052b03758077f03a360160790030f4014d300934e01d0d60383d007ca0286b0068a900a54788052501e0292c0480d802181c81c040b19201cd4029940493300c86604103f024108065500654035c8027c801c833d002e409a807204100cf0034061602924d01900c08405c05c80a8245e0794014017e80,
    checkedBlock 64 7452716 0x2857c24f0496380040400ae0806419a00840bc060803a030701416032310420e25700c3806949802a1540501024484415a00c43b6010200c600ec90161e5003668052a80905e01909902006803221c80d8c00fd007f812255c600114018206d80cd20143a0323104205202c30032807b8006024384c68014408b808c1087f200820d10203a0ec60644480c203f01307001f4802b140723400b8910184d800a4e806c0840256105243b803213404d8022035e070dc035fc0146b802c12012e90292,
    checkedBlock 64 7460894 0x26201d7a02148aa805905b02113705268400fb00917000f2010b40e085cb109505b8084782818014b6a4029306b40052e48b00293203e05224480a54c031e0052db4029226c00288ec0a5a136014b21e60294a015014a1064c0111d033c052a0d200a495008f80524420291174052241860296209a0426080330211b600910b97c084c82a108848484009c010a61000a80849238001e4c0051c600c81f014a056e00a1920071c0b8aa012a980a2206c1f0097c53101148a54e0013400a6fc019018250428c05c818f00dec073b03030147c0b0c804b0d00a2205222d00928,
    checkedBlock 64 7476855 0x221007f780295108160e40310c0149110240a0744c80a547a805a08300a4ac4048d20248065005211de029041520148101a80a47403a8032a4f806521ce00c8902c8064e9803181eb80a9c1088f203507701a0703980a4064e02b926b2018495825405a069ce030c80064049004808fb0012a01f1ac0b5803280706402c0d80790a4b7048ce03219404104502427018b01ea03e09601c80103636407c5880b5808b01d3300c84301640e409274066407e084318024e01206900220681ee0db2dc120a80b180,
    checkedBlock 64 7481819 0x15600443b03654014990090160163008e0156bf802a66140155aa00a91b805443c400aa43b0150204202a20cc0153260009019702998121d039b803e48015478032501c148033c159300d422c0691602b0a5806bb802842002883100ec189007d2034a4c015866600f94051de00905406c2a4030fc01a35e0088108074490291700481d00ae032c01c4700ecd807640a499d005601f00652300c90580644a900caa19834a9018c1f6038b300595d00f28140e02913d406433c019020ee0499c097600,
    checkedBlock 64 7484727 0x2901082180cc1630065203a3a01ce0a05a0059ad00e2405120a442b80540e0048d20125349009c110a10409041b40a443a0528b010d803e10340053066e00f88ba005ac009e00efa806467e00b20e30122fc0332025c04240300084a003c73a005300ee00eec0693300886604202a02a2036407104502414199014850810810b2200a5803883320139300108220507a40d1904c360c83f01ed0299048b0d87a07c5102d601581d0c0b2a1ce0a78486832350410189397ec009a024,
    checkedBlock 64 7493220 0xc842e88048853a03f810a102c21645800fa80620803ce2401d880a547d0130dc0ec52a02c0221c4614833301d2f8034b01541802ced806f40a499489c500a8680251824d494b004d0223c6a40d1104c5b03e1461b83e34c05ac02c200ec50167d200d55e80915d006403a00820330122bc029b60014282039600c630068bc0c4344218730399c01a058088041081302a200440442b0210f2041007024eb012ec006833c0511122102e0410242b26000158019380e8,
    checkedBlock 64 7505310 0xd058c01902ba81b20ed2070302c79806cad200a2220aa0a8575011125052e180304030d0159832070420f094ba00240720ef00d78066075c2c6901c20a9122d80c8d041a824570110400dc0de402840449001880ca803d014cc019d00e13c01717780333014382e813c07453029460f88072703209d006100502940ac02a105a0844406418411202b4010806c801e031a03040490142009b80ec8075f03221601841ec0860bc8076703218814a100f01528401b06100880f84013042f50022021420,
    checkedBlock 64 7511310 0x3120a2009e48000580790737900d10b540722e01f8108120820110205b038a81910500c205701a370007603e0720163001b00a4b7c063829642071580b3b0612802923e049d0aa01d00093c24b205255c013e038981229031003c01040940b7807c1cb40b0581c902b4890c8f10402243414d70012100ec221e0858839c04080ec0c20513e07c346053211121b20020a0a005e06432c029051204222210848c20ca0520101f40a54c414a436084481d81a6cdc013500f8,
    checkedBlock 64 7524412 0xa04888284003018417900dc800880522401f8037df0005b8042fe0342142064f81870085c839a4190ec52a6c22010427409a001271248a43f80048104148f03a1108c084361040e26c03380685d802a2660153091f6010841c100310520408068803a458b0400cd60144e0245a06422082030a88b82886003306e012986408d6c0164064a5434110e10014e83a009689090b8600ee036f0144a0320140421494ba00a4079c0360efc166de00d7880152246a064620820,
    checkedBlock 64 7537468 0xb870c0a4c12689b00840622034c84408e839015640910a00aba81d0a385221502e400c148928297d00b81a160b439c05748092617207302120360c92e01afc00a3f40122880ee815740ac2681e18cc30c06440a4be6012598083011601a702920f80560a603cdd010404a03981fb007900802660326019380ad85222580d42dc068f83983690077f0044b6c049dc0f500ee01a174026300fb8069500a4a0642a80a8b28052102429012408500b1a4079f40b20]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group13 : List (Checked 0 11) := [
    checkedBlock 64 7539599 0x24492254032032a358065211c0322405c06444c0031019292114886203db00db20e7101a50298816120256538a44485452b449e116e4000812420e8c002b6001c6a00a4c807205d00cc28814a6829224a25480a57300daab500c89be3002101c88320281640c93753002a518524b0a44d852660470337015a40b01fa01280d0ac0560b0e2814620248a05c81240fd00a1a5a8085c02aa015640d5d00754154a815d202c,
    checkedBlock 64 7545148 0xd40572c5301f502a9222809b03d06a834ee0442903a11052892a17a014196d0ca540649432a4c1950d032506601927e03221c193900a0c893064cb802cb005114036a8074d036414db00ac3f0798292500494cc0a819180a86048540b98027019280a3240127e4028d80321a20d3e165280ce1428246b807429403851007e829d068d40d0981507c8029e8121840248096020d614a4e4220820,
    checkedBlock 64 7547286 0xdf0078de02c812127844ec04414a7801c088741082a0340812120300010fd0727403ec14e40b1412e8a704895024a295a24e12d5c00a42002be500722961c600645c00a01c01580f8055d82a573005449c0aa61d40df814952911f40763002703b08165b0314159124064115020525d030d80168b80348f8056163d15aa00512202acc0743b85720644dd0137c00f40d3f818b0221281a4a0f1470055e0c5c0711c03,
    checkedBlock 64 7553647 0xb016610094b40519024eb015140499048d81150c00476b32406440a3c1248c822a0406291294867c0077c0343b8065202f0141e170330ee070d80340b80621b0a6049014a205409204301880b809200f01e2a403582707c6802a448f82ec02c14a081f0c3068ac0c42f802810020c0803c173018500c419c05107280ed0791f00f34c04c4180f1d06613c0fac0688602209601082d035839c05402500294522350221de018852081021c071502c,
    checkedBlock 64 7557684 0x41ca80d02c0661ecc00e3e01a154031050290c04c90038e8052a3c4031011d82580df201492e0a444840127c008e0340411037e00250738068c100c418814401095b41e0b0331a2902613806b2348c110a3082064900d130443210117c11d8034e901508a0285048540887f8062076020404101c70b3c4801aa32048540c8441041e242c1b870015c0a878078c0b8d1018b029fe01b0bb68190e3611406b9a201ae80a,
    checkedBlock 64 7562571 0x29080e8092094191fc0c2024f813a0359015240a5600e801d440c87f401187c80a59205120c80f802a08120a4183881d0e03217052841a153d0148191ba0290320489088bc10819030829810100e20344501906602481c40410e000a2029a81cca00b1f50054280cfa014b33200c04052da00f1c806924805562ad6c03364b00498e20155902a4d0a44ed004ac620ee1c1c0d64052ac02ca1004ba8292086d8944800928681593205443406655f001e36003489401dd402f0,
    checkedBlock 64 7570342 0x145208c01fe036d805020c8d1086d0c018c070480b02680186a00a523140323e0c810086449e06c600cf492c3e40a1a0501983c40064010d01140f3806700ab4432154816390182afe06680555c1498320452460320ea1408322c2a081154d034720ae40be0721d0cf00f078829268642e0841f05c80a4de50063fc037401e04028a100790170204091ee039403822014887500e20fb010206a5fc015806032002a452201380089c03d2801cb1400c8,
    checkedBlock 64 7574600 0x2104202294607d01c42801965501ff02af0785d00a2501d280e6e807128024cfe077202ba60123ec03a2381cde03641494e0d2a14a9d0a4a3f055291143074296cc164e0dd050a09221901082010c89506414c00c87a012a0a2640569c0044050480c105c6409594f0a561f012e948f02290ca59b006a07e39ae018702b381654094215c24492012500829449d4024108009b98038a511496c80144,
    checkedBlock 64 7577902 0x3a009214442b270012830749802c1a80533d414b3380c12014383c6e01a5b0c94b330096cc0498c40a56414928a44212b1d00566002cd837b014dc0b0e804a08292685f88650024a220090892204965c0032c0393404823882c5fc0043c41496a09288137c00e2803c4080581e400e77012220d852320e0a805853400e7180494c09875401c7080243bc011096400e4358161d03a9268c8ac191a42881222088,
    checkedBlock 64 7582734 0x1e812830448095b81c812893a0253b02ce012a45e0942f00170129f601c202512a20128452c02547057978809441501281803880254607e804ad168252844128f0218095b81904a2270250a80ad804aa4102578c018d004af0888025708062804aedc01c20256872804ae108094a817c04a3c117802564f804a606c025719c04a6407c09440a804aa602ca0095dd01296ec025c45d012b4674025640b812a507b02542040401463a03902550fa01292a01620252210128964094483ac04ac403a02530402020128db0045c02573705799037809442204a4201dc0254c2008040128f6b80002602923501935d85a01c8db26f01ac0083,
    checkedBlock 64 7608984 0xf84a918a02542036051201682548090148050256402201241e25068039014a8d82948b204a240840a4a5007b012ba04825143481e8320ca04d01782e403c520402008408203a04a02045025420084a2a01480d3f04ca018203d09e8078200ea01d7fe008c804af0482553e2012b870802568444012bc4094816012e22280946c095012bc76df80d404aa0d50025286412b47a8094b0912894942144aa3ae0094a0304a3c1d602508f5012a701502511d8128dc02e4025247804a207809422c404aba09490404a2410252c292b100d4025787e04a5600740256602101294680944,
    checkedBlock 64 7613268 0xc84aa21600c60df011067400ce02c12894d00838020401f00fc00f89e807c101002c6032a010c150803109f015a2512ac070c04c80f86101e101fe0243801af801c1c0ab33370079cd00a4615812943402ac41e074a0ab30ec079083a13815624fc02206e010816094b08156238a3008814a2828504a0419409590434012409095905419e483895907d01b65c1708039a812b77c03248052a094b078807e20287a01289c203500a401a554025460ec12b51c025326812b9494a25d02548a558105f025115812a34042095d0,
    checkedBlock 64 7615662 0x3be01f03a024e0231801e844c03b07604a205c0220140421949b04a23f022c0c204a9142029052bc12558688052f08202b0d1283400890034e08054604028d404a23a8088c0805619d00958f601c3e00a62804aa0c80d1ec0543c80a5c1288ae02181b500446240338021289de0207004c807c4880f80207c010238062801e816a00860084a783e80f1a014a2513fe013861e00f402201d832b0024c418804456c02103bc000972512bc0718026400f28129089590688051801900f87a8077074200d16d801885c80860,
    checkedBlock 64 7617303 0x47806453200843b6012b20db00c0c0779a00c74051ff002c368060b00a7848e700a8584a4e5802513ac051bf00ad0025524404a101ca0025d082eb004a0205f80957407ec01a39200a85e804a59a4009443b804a11468025442cd004081cc08869806701b80a4437014885800e100c407f004a440cf00ab6207bc00cbc5740190b0002010831200940829c801280806440095b825c0322460bb03d04a9020014c025010386012b986025620ea04afc1a880252a4804a2584025081b804a62032c039ee0160f403c7c805901d8092d8089d807dc0095fc0184a7a2003380658810e00cbcb8000c095d00204a905700c20,
    checkedBlock 64 7625331 0x1104081d088ec19c0624bc139600190257a12b43280950806c04a3f01720392e0162fd003ca18052311c09488a012891300ed701298c100f25c0747d80908c0443140210fe04a40b00944311600d0257f00d812a78061400a542c1494075002920f4012882a02908974014a2048290100614b4a80a4c49805292402928605221a0a521bc04a040682913305231a005895d00c12b780bb00a67804a255402225815b805253b70033f004aa1390025087204ac411095881e3c004af0ab80255e08204a5b88025481bc0129505a80949da80128801802508ee804aa84780a,
    checkedBlock 64 7631031 0x11700100e9056f02e839d00500c60c87143228806a1005029405402a1022809103881841040ad02881b202431a0076012412826e02e1ccc80101840708600d80713213814a103854a100241841483e1001b01f5004700a50807407a2014900ce8000806102c1d707800c6401e8628094282c4ae80dc024d740cbc01083d02832012a409c02503e806215100a4301288bc08817806a0640f41981d87c25124e01113b008405600090302511e116056094080ba0102024250680018069d82a25055e09445844610310]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group14 : List (Checked 0 11) := [
    checkedBlock 64 7638738 0x29541140948770048982911a0036c012a4460a404407207900920c5c033e851e0d8a75b00948141181c80f9052a0c80c1080608607c1c282c91b8a441228c811040a19117079403805080640023e07e80c61423c83c63005e00e9190c83081cc05280be03de00410072900a91235403640f14f01d4803a0406476084344049067800521b81840ea02840341f00900e92064428094005007a1ac0e280588064407501d517403a91f074483503a1e38002f200e,
    checkedBlock 64 7646280 0x103801cfc0286126f0323610419d10f814e68001a0fb00e900539032121006100b808a0d9c015d2038f01718f00eb8145900d8fb01cb60321504a18360ee814d60114851082c2fa02e81ce03e80841e81040e204058758b0f2801ba0a4412543217041034243131a007e808b8001010827402080b040803839c6408c208e051ce001660393407902380140400e002841020051f02c5006f829b81e407d00ae0f20519c038b01c99003589405830db70002446024,
    checkedBlock 64 7659631 0x14a01281a80ad0aa452106204501ec02a467a02ca64015c60054e30076680d3c0507c03c2c144a03b8730c00968601267c8024082435004ac78a56c1d5836c1492e0b27804bf0a25224b20024a01057c245f004867801a90081013201f1e5008412a000810794026c05f804213602b781907bc00941bc07a035008a033c01d48321eb007c55038e19042025014c01e84429a0142c003c0347980542e80a5122a808834401885b020401ec01d982c,
    checkedBlock 64 7661767 0x26540ab16164035491880939c0542a527b03183706ca4c1e6703a061e26094370742b02a12148f02e0eb2058783ce85902544aaa600e0f953014448743c241d011148342f0150cbe05206a811258485054c813022210ec540fc1a31026300a1802a90402908191640a8f5015610090081240b40b0b900798b00b207b0120d01521013814a1053037200080a8901f808bf3c00006d8012bf8090956c08414883a08a015a200948,
    checkedBlock 64 7735095 0x21058a40c9494209210561c40f881e0d403c1b804c0b03c5859383c886c4a0c50685054234b4620a2e048e4055b82020154f00a448101cbe0293094079bc0aa084155e02910a10c05900a5a903266180a5c3e80526406088848c0767602b80d3c06950b2f81a1029d20028890e85414a9640b42452442024e41240c5420440420e2083c223a01440345f0190fe0291202080524b803a200af10124f40371014b0ac00a01e54363a8e,
    checkedBlock 64 7736212 0x19814e40644484b819a802882a4159381f5e0014b98029c3703cfc1107c0d0fe01e4fc03b08122e0f3470078f00a8a268ec04623431585ee00ca50051051046c08459c08a83c044223022d0d044b4402221a044b838601c6c0edf806aa028d81e2d4038bc05c6fc033f8052a80144c6032d0dc0901404453034430150ce02781c10071d80a4c0b401b240293226d80c83e80320407e01110bc0223701fe02a3406878038fc02ac20a,
    checkedBlock 64 7736862 0x3414944124c88b76008a895815089206f82920c1211531805d00a8425805538042a268551602619170b2018489088e101e925412742c601ec07700c191364c0420a49680189801223600e5580597d802b489300ec5689e00060072460091381e13650412c464e0fa400afe401d102c0110015282424f001f880a48f0789300a49803225c80eb900c98b100f33406c5948cb6980f1054780b11818302b322560a8,
    checkedBlock 64 7738920 0x441fc34241e3c2ac48340881c806e2af048109380541e0320f81080d0390841ac38dc06229d81648d95991010545124a02223c112580b1104805041c6438a406814bc260a4d601c321046538143227865fe012121540295800a9a491a01ea5907006a922501e1c2b04048e8220b06e2926848f09380255f03215c04214e40f4002836000599f42928161a0a52524b3c4,
    checkedBlock 64 7740203 0xc6898318021ccb39aa2484c8b0c810242434132400c4400c846046096033a0525b4400c8cc1081102483c5290e294206522a024295394a438a4480a14aff0007c03436044712068e3c682259201112d022102114c2241807c4d03e270052028d4068f900ab223380a85c157f009310443c2903a06983ae601d60a3a05910e45511122151444b50222341127808a0741a0843464220e858685c088,
    checkedBlock 64 7742638 0x2d70069a803a24b004206f00c89e0520f829641e149700c3bde01dcc1240052480f361430e02801d7e029613e001263c3f78057b809154032d048296420529e0a4a214a8e82950a14943d02928852274290600832d84064c30ca9922a032266521a0c81018cf10e19e38c002b00d78150a03b0387d82be1c8088602688299c8088c0a81d429645a08435c150e31de3e56a0ac0619e0a66049b8350,
    checkedBlock 64 7743859 0x8a410c81200af86980931a0145603bb01583d80a4b01a1c03a475c0a185e06603976980f1814ab06419a80a040288bd006470f20525282951052615100296b9f406b829227807950649580ca6196232da8193014032d864ab032251958b40ca4658bc066c0648cc058d0f9521911d0545192d40c89d0644580188801edb80024e3f900648c0024b44046110d04052d1240d85b6006d0a494d00645c402b0,
    checkedBlock 64 7744790 0x3c81c6d803ee053a80b0412a20ae8122498024a1215a8244c049c7002a964000a45180f4440d8fc10513801157834e5014a4ff0150992f123150871482e005cc00b13c03d5582cf0aaf40a4a8a8861528d0093424a2a52c00340c84d018405a03e0a2016301d088e419c0e29112148e7007702bb81f3f051806e8370f94019460014a6028304f03fe06e1283546c08c146260056871b0da03,
    checkedBlock 64 7747642 0x3506a2aa1488e40a8e024c824e8224b0070a4213b000a0828a4083a14bc3c293580320321188294e0319621435d216001e406207202880b601be0f1481e4680987a20078f40cc2581b70345f01103f400843681ac0ca02a182015a29111404458403101e04081be038a81641c03c57016409092e089d81c20294f007814846b0290403061810590297970022e01d148427c0640780a43e601f01500d86e052f04c0144e014b0052870034a5805724d70151ca8f80484f002420781480903,
    checkedBlock 64 7754287 0x3a8015f01040aa8682e802a28126c80a81201a58824a6012104a490a86bc0e2d01e702a58163100954524235c458801251a012c849d0259160009040108100465500e8d280421382082c4780738034641512602b21502231818802084040441dcc0a4ca41a9c02a9230403230810419d1145298f0007100e860401083dc03505c1a62900223eb007f0d078148c36200f849c012f00c82bf40647e402100501c80380d21c6500fa15ca02c,
    checkedBlock 64 7762212 0x3970ff803bdc014da02e81c740c3181e81cd0c8918402e025c04e200711801449d800a4c1140e4848a208c04081f0a50812a06038e585c50600e5c05534005112405506341400853c0241568206464210f12406a0320f201840951f00981d42994ac0e0ed864030230aaba0af10a472c1028520c0a39506401029420a2a7a05580c8670148208091a111620210318414c080800852a7c3218e8902855d1e001881d128210b048104a0f8,
    checkedBlock 64 7767762 0x3561c900f8510108490320452145590b0a8180f0a264b819806b0af8526c1bc055f850c3229385e0adee050529c2921c14ac760e6642a43010aba1521076916150408a86812322fc00a48584039024901620088a2042108322440520904590d1bc1e3de05042958b41c894812046155e851154831086180e1c10b145298a4b4884a52141023b132ae500630826c0020607b80e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even12Group15 : List (Checked 0 11) := [
    checkedBlock 64 7768966 0x9c0e908744ce8304d038303a6360c081472024b864060740818de25e08b3c000de01901e029d3006f1802d81cc074780b8587348f01a7c06e028cc07ae256801f8aa5b061033c14740c8a1a0e008300056b80a6c1b500e6901918805660008075d0051182930143a28088820508341cc17700ec605c1280d8297820014e839d14ae0115c40d47560ed16760d2146200512a1540a28a0888a290380a2ac5100c8,
    checkedBlock 64 7774366 0xa40899f0c310052f024d904340833f89d0d39c002d81cb1803c808280800830829001898170a5701adc038981ab80a2606b058c1815c144d15c0e82928a07a58d07460b3081b90292c412620aa034009742450a88d000340322281187a0eca0642c210f204901e0c891841e24c01e077f038fc06f0a36079c602ad81cf039681c54024c541ba0a36048683a1503ad70a50101470754e852a72928,
    checkedBlock 64 7782516 0x1d4078e1800d2c601ab8a588c00bb0c093191001a820a4bc81488540256020fee3d9f601f8a4ae983b0025f8524a3c4720125010b724e8810258cf000961001020718800f8a4108490290205204d81d0a4a074160a086438943c524e32361086502281ee0143c0c0d002271140f46c0d87a076a0c89e0521873c60524521420a57e0c8410492008f0394022100c08431a040ae026c0741a12a0bb00507024768044220c42c4081e40e,
    checkedBlock 32 7790692 0x268104154081024814bc4a80840d012041624c030401235f800a7380546b8091ad80150e009516d005618090ee01d010344914923540c1aea02084a1780690834417801a10fc03550b20519036940160dc02b106d0a59d90067c0a]

private def even12Packets : List (Checked 0 11) :=
  [even12Group0, even12Group1, even12Group2, even12Group3, even12Group4, even12Group5, even12Group6, even12Group7, even12Group8, even12Group9, even12Group10, even12Group11, even12Group12, even12Group13, even12Group14, even12Group15].flatten

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem even12Complete : validMasks 23 12 = SparseEnumeration.sparseListed ((collectPackets even12Packets).map Profile.word) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even13Group0 : List (Checked 0 10) := [
    checkedBlock 64 0 0xac07fd08000df00a5648017e400720cea003820053005c200e83081e81b1400cd9000f43790078201f3e002c410000b6007e08004d802580400095d8004578400004e800f96c80001701c04008d00f008003d01241fb78003c04009f01d410016f00fc1000714007932001ad600308019007802001b2c00d00400046700054c12000031a00218080037d801a23e40000622002469e007fc8001420024aed001c020009a008fc80076100124b1002f4a8001e5005fd08001fa400a8120049d8291b0800012007eca001d0803ffd00022c012d410000ef80293dd4c0000b108001a7200a122400121e230003c010003e5001f396400002c5000913e300070080013c00b7e40001460012410800df90036580121cb00263bf200000d5004837802905000c720061ea001852003c240008c01e97c80000c10024d6077e4005ea00f09002da0172c0200006fb002b717100000,
    checkedBlock 64 3550440 0xc780601003910034020001fc0045e100040d0030165000003f001a2ee800c42178018200010024fec01e0c018dc00883028006700f90024c6600704800a060039010d001b90083c009105801424008d00e409c0704007c0350801fa01841820380800d5004fe800186003f40121001208e800ce40017006081740906601e0c01793000ee00ea0048582003cd40030c018a0124024462007e8069c00e4343006281018033d003f0143bc009061005c809f00f36006f9001e2880b202080497700a1018c801984001dc0089120005207802001b8c00ed640025201042002690025e100028c0100803aa008c200f901240e500f790024a01ef90012f40091ab801dfc80055e00926b0077e40001d0032e90007a06d401e4034,
    checkedBlock 64 3730524 0x1fc0641400487003f4016048a4c00e7e800a501c846a00c5017601905001940fd016d004811400ce403378018207e8090c406a90076c063b8007512800c839b80059066200903e2001e6a0054314008a00491a400fd035a01c81380c501d30067a003f802ace0120680b90264079b0023e4003cec8059045a0090b3801420060cc2001847a240002be0088a7401082f8082019a004842e002cc8025a2001801001bb00c20214015e8400167a002e7a003268014a280c780294209b6004e809bc00a496340000101ec800160092530058e4005a90029c100035401253c02c140091e0072201f300f65001670058680131a0025fa00023007808000d803c02003281b342000393800a6720006a401840949000c080,
    checkedBlock 64 3884348 0x258079be80300100037c018402000154036a00dd0069e288010000aea80061046c0200100070300100040001220022a3500007ea8004b140037024a88069990000d44003a100c301c0805d030e8900008ba005c815d00910b0060201ff00a500400f520068020001618002e0418000142801103f3000ce0adc0126e600dc980051a0078a5803c040061401338c001c7008819f001bf10000338002209420012c0c0019bb000f00200065401a81a00036808a2b200009f80480880236840002d14001dc3200021c4003736e800012b90006d0029800a4100263c00782015e2003c0100082e0062c0200013cc00a4841800001980751200b2b1801abc02860801256d003217e0104001802442e0076240024222ea0108282006401da90001e400afd800416800787a6003881cc0702003f00c20,
    checkedBlock 64 5678799 0x47401212e00b9019d0079b002480f2350040402b0330802ac05eb9000382008ba4002c4d190000c8088200c412388097120000a02a10904005410cd00a81024d00151099800a99900270800c00800ba806106c80a7d2000d301dc8053c02e7a00385006280318030839f004e805380295fc000668012c60a7c125180dd403b81940058024d301642005280dd40385006958321410049009c03742001c515900054c024a880780800898039ca8000b601b40a3c00ba1002ca01afd4000fe400c0d003d68010951900035f002001000107001f97f8000440800a08c012053800e85805961a003ce5a0055002402bc8122ca00d54039601a13750003216812407500ee84001cd801840b7d3000,
    checkedBlock 64 5966748 0xff0192600541800f0df007808005c8029c60004f004456403380a1216e00bdc800e50114d000aa400eb2200011d001ac5000eb8036300a8080048e00a900edc80094401cee80024500242820002fa0109c00d40d70f403d414082c9c04bca785221302a2450b0243c1aa803703280581258bf9001a122fe009d5000b74007720043200388097801c830a00e280590125c403698014fe001e3fa4003ea008070004310009740031080a005b4004c4003081ec060a10002a80afd800fac01e57b800e203604880fb6003c81f2801b9000b80294102781424008bc00864022ec00522b740001e80232801f20121e80f4200384011350008b803820267801508022200a,
    checkedBlock 64 6082744 0x5460040100379003c2007048740c260024f80072202920470012043002e2a000840503440024285c81d83cd80304801e28808080f20661001c80e3860005130018203a14003a3601911ac00c2046076e10004410028c0019c001a004000c1d000ee03be004835b000b1c20006101b50169400d13b0062b080012b00860200001c0140a004240389e80003b0052930400060d000c224c000247400603002834002e6d00004401464c0017d4c000d044005534400243dda0005fe40031ac002cc2002af200120e3a000da100074400770c8000c822480105b0004000200007860021808000c980134106000055a00e62c01637a00f7680141b80249f40190de02080ec049d300aa500209801f880129800877800a60446f5003380920120303c0400,
    checkedBlock 64 6757676 0x33a00421c90082019a0048d3c00b2600924800699200283b1000483530009e90025601101d00841658010411a40092b6801b320039d800c20fe804975008c4800aa6004415a00840944004101ed00243e3001d0803850038040073280067f20006d40094e7a002e28018a01bb0025420ad6004a3a04ea0094963400097807b2004d802473014aca801e280195cda0008d80780800528037298002c680104f0006aa003c80800125400539500045d800c2805518004002001a5e002e74b000031807b80be0245cc01a06000f10021c084191d3400c2093805bf2001bd0091f601a0600464021c01260058b96003ccb805906e20090590057e400550243b80621003e7002e602c32001577000af803903d01c1000300d4200b2076100090246400,
    checkedBlock 64 6976620 0x18b8018fe80035200ef8c002b6801100a0270dc8045340039e00a9fc000681197c001b8c00fb9800f77001b4803e3800c8d3c01670c00170d2bf8000bb004a37802838148830803d90041c0120d300268c008f480068a600290d2001c87294c39300645400ab1e0048f1a003020359007cc05380d590057e08009096016cc004c100d06c53000a3c1489bc0d7b00231007832400d60b2806bf7800299e0121c500379001f807f601f203c4c300131e40004d008020014401e101fa0241d40184c0162400d4c0525110092c6018101d900c0200bd01f2a0019200a6fc01239402e403a079b003a200f290100eec00cc200247a240002be0088,
    checkedBlock 64 7136102 0x468071407300d13304d28009c0ff012a801fe01503ea0260cae6d0001880d4600ede007e1ee803ea00514004310008600ce80f2806104380dca60000c300104100100400f16e012df4000ae03412c01580b80ec4055dc024bd017207680fd0321a210233007c30019de00a6b8048da02e401a80474026e00a460480a02e409c1488dd00a50100a901898007d0032605244c802434c010604c403f82a407d4029034841004015a03c203c81c6a002810029be801205200b901381e6c003f00f2c4040403980cc2005101b418000aa00e350163aa00fbe80142b8024a3c0190bc082032048b980269400,
    checkedBlock 64 7194910 0xa40496900c855c00c81007024bf0162400310086807d01c34009a03082d404a801900f67002fc07c4980b5803680442a600ce0ba048660316038340071069c4003e2424005ac024a00ee08480484b00bf600c8496880222f740066c0a48981234c02c6020c40077006c0243501d6e007c403a0e4078840aa09204f02ab0039350059cd00f2e405900e6009044069814880328200504c800901d0074750390160650060c2048223a00540342d014a8019c2000ae6080049ef400920441001c4148400b0401060148db006804003c9260059016a009331005080be400cc2006b012b32100039021500,
    checkedBlock 64 7220332 0x940163002100888d200670198090070074b800e220021052340019a002f40039ac059f7200321a00535a009262400640f600820f849cc0d89001581904ac00c20fe06d1800c7d000e20588068e02af052215c0363008780440084003383e14881b80291a3000b72001c41e98032301410c0093874006e6007c8035040099200608086803c45401be6000ce800f216013eb000d40fc80ffc01119b00ce05121d80c06000ea007c03200b1809ec01112bc00ce0b6048bd00ce50019e018a05fc03901205216d80390b880570365003998126e80c418c04102c80de03b01d2700b1c1007e500a,
    checkedBlock 64 7237928 0x3a06004001a300308244076440043f00388073801216a00efc8009f401ba10010202e76003998019dc800a0b3001264c02e409da0061007d0027408cc01a0f600c320039e004f45800036400c10035801d6c800a69e00644bc02101180586008ac00f7006bc0048e602c0c005b6007f80e7008008008101181800345800dddc005628800c885e00421876002e40354012017002c14000c5001e844e00d54001a6001a065c00322d4049077a008008002cc0140a0058280091e8001f4018205440301000ec01802005d600ff0c0011920012a60062200c4a0000a005b0800a533080043401221580086020001c140010e84001dba002a8c8000b94004002001d08920063010a84001b3c00c205c60048e8b000001d0032062c0061003a00f8,
    checkedBlock 64 7500140 0x3420181003280291800a819e0420884e80420a08121d8b0007bc00e2a80644b1002c823500488e02b360028e801e3e600e204fc01c0804b03f1001fc01c41b8802c02001c201279600f2600f0a007d6400a81c012259800e7900304801b94007f00d231801684ca00a92804843802e407d010901281952600248068ac00a0eb001271038c800281240ea03be400490120da00f420063b80056540021f002be70048bd00b9017e01e6c00df2003cf3010101cd80330803df007d72001e40e44800ce06f200b100892006dc01ddc8000b80bba002701741000448025ca0005c0449003da00b708004b600695200192400881e804202100820878048d5c00b3200,
    checkedBlock 64 7562540 0x1d6004899400bb016d801282470006140310802bb4007e08000900da80242006891803c4cc000ec18cc02926f80493d00f4600a301c0900b02b007c500a1040124b80c8c2041009809282015d50015b00dd200da06405c800a41ae012335002230ac00421732003081d810101f300d14601919e02482dc06818003d00e540503032310420783b900ca048d700c01000bf801d84016a02f2802de01fd00fa03040288060200983e1008a2007d4048a00862004dd0019d014980308248124180006200e5a40160630030f4014b440090c62001909a0208003004943802b360023f40066d7000d33a0188420820,
    checkedBlock 64 7625276 0x2fa801d09e400f1b601541db802782d70073df002c819001e127800b20098049a6034c087e007ae4b000288083a1dc0721cca0b18416111d038601a1b4029500628055820092ac049007403882681608051809b600f0401e4f402c82a1212840b3019840035008d68c000160801080af0020804c040800b6003964059c83000ff40506e00926b006437808200e048b980263400a14013701b9c00c0040007e80182066d0039af00640e10030806201c728001cc03fa023a801b206e4037480346107103e10057401894003ac00a774000a1006fc6000cc803c1c009c6004af73001e768002544800bd0012a08082c00ee0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even13Group1 : List (Checked 0 10) := [
    checkedBlock 64 7737053 0x23a801041f0e439d0049038c03902a05209e03900e80570127003af0701600fce0143d00ac13c077c0a1e048f83501869bc0c6072401cb82c9c806e4400a2240127a80c86780320419e024bf0132401f0400c8cb40148148800e439300490202c0021a03dc801a025c0032001c00490210293c2009410416204026105d025403869e3308035d0047d80023e096b0028223619c1b2024b98062c03b403881307c6d02d6001601dc0e40927405fb005424151001104f492a20091070058c05b403b82d81233adc00,
    checkedBlock 64 7744964 0x36404906d023c70002d401c6f00b8aab001cf80a1aa005d03e0e86c18c1ef00ecd01912b400c20c20528020c00150802d0048800100c20285680608036405b018d00e8248391004dc03e0e66466c030807810c1360399902e02942070a942006e03080707c2000e803ea0138801841240f440134067407f03081d811458004d03f201840447d200ce03301200e00ec480091c030014ef000e20fbc8007c69a00b5809e401dc1c6024fd01d89000a5803883320139300175c00fc80d7e00445f600ce07440124e600c06009ac01f00b00b18015c01101f803380f8125340338c0018807ca,
    checkedBlock 34 7774428 0xa50010b0174f000d1cc801512360028d8126bc022107c00620d202040191001cb0b29240074680285100497c80320c810419d11b81cc68002f88008b80ef401083208209604080340e2a064414030833c071ca00004c00f7804c1dc28a4048240d9031054d003680c8809d01a6780c8]

private def even13Packets : List (Checked 0 10) :=
  [even13Group0, even13Group1].flatten

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem even13Complete : validMasks 23 13 = SparseEnumeration.sparseListed ((collectPackets even13Packets).map Profile.word) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def even14Group0 : List (Checked 0 9) := [
    checkedBlock 12 0 0x37c0184020003d036a012c801a0b0292b080002a201a664000c6b000c59a40000c30043010000586000e2f2a0000d94016cc34000150a003ee4b200001b81254402dcd1c400000]

private def even14Packets : List (Checked 0 9) :=
  [even14Group0].flatten

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem even14Complete : validMasks 23 14 = SparseEnumeration.sparseListed ((collectPackets even14Packets).map Profile.word) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def odd12Group0 : List (Checked 1 11) := [
    checkedBlock 64 0 0x8f4017210e00bbd2a000a808005debf8000082e2300f205d24b002e482015e9801c100bc8c038f005fda01082f980708017e0580b808000260005c32009500b9208f2005cbe4003980b92b1801748280029600bc3d4003305f9b0078bede0009017aca8000984002f6a1000c8e005e08680016a800aa3d900006c805f84049e00b920d005e130019a00829f9c003e3002fcd8030f005f6f00051002e0e100096805f660156a002f52c0174737000b91b7e00170f5001efe002eb0d000214017dc32000463c002e11690000c61001532c5400012e400baf4c01721e68002ee4028201724b9800bd2a003e68005ed007600bd04003405f82002b00bd0401968017e0804b9002e6350002680562800c802e42c6005efc801ac802e457a005f01000eb0020a72820004e80be020039d0017e0800734002fc0100003805fc1040000310027f04001540176010016b68002edc5c40000,
    checkedBlock 64 941116 0xb190017d410001d2002ee407ad0017e1200000800b87240038e8017c405f802f8100d2805ce04002b3002f610027805e1079e00bd0401ed005f0201bc0bd504000ac8017a008005cc800b8c410002aa8017508012d0020a18400363000be04027601707448000039002ee40da7001720cf4002f0100aa60056008016900bd004002fa9800176e3ec00005f2002e4f34017116e020a180880bae605c921cad0c008900b8806a005e705102e4610179760073a00bd900fc4005e8100420bf020071017e0f402f39801217918046600bfb403c817cc038802fc7205c04067b002e1900b9017240b602e47d80030b00462401a9002e22008017bf1000272002e21d480177dc01c44008e2049c011e6c01aa8023b780252800fd77c800154017207a00bf15001658017ca03980b9054a0017a540102802fb68008e0170fd0019d802ff40,
    checkedBlock 64 1284664 0xc4c00b8040323005c610059a00b920d0805f104a402fc240091010552c8007701055d02b81052186005c9a100bee40055005c82a802f39001e2005f1820006900b923d005f7e40076c02f2e90004f50017b500f8e002f4cbd0017d0c6000241002f00e8005d515800bc853a005c2177400bb900660172563002fc0400916005f41005f68002d92000a48005f218ec00be080a701770806bc207205ec50020b4002fd0cba005f820033c00b9008006c10017a410008a400bb902eb005f848004c802e58040009248005cee480001b0082b640651001b08016c00340020006f400b8002000a3b00175e100035400bf7aa80009380414ab4c005c8c6802f7900d2805f02002f802f810064401731b001c2802fc2301754138802ea084005c9d100bdea00fc4017472c00b90294005ef20196400b9205910017df200745002e4,
    checkedBlock 64 1478344 0x162e42e05f5b8019c0bfe0bf0178a05da00b934c05ea804d802a9098c015c835402b140e3401051d0310c0055420143802e975005c89ce002ee402430010573600a0805f90100bb204f2005c8dd00ba10020801798401cd2002f9490004c805c2c05a9002f7d805d7c20a23e80bd5015c04148c60172320ba12000d805c0814f400bef004cc005d35f800b93c9a0017c07a002ecc605f8b202ea802a0175a202e43ec01789007300b82005e005c081d1802e1a01505e95d2002f238405c9001a8006edd80026401757f00104802ff401e805dd50024a00bc41b14005d104280be2012805d480289000bc2057b9016700bd4a4001de017841d100b930119a0017e48a00b80400af4005c61000da00bf0402ec04145e1000,
    checkedBlock 64 1513020 0x1882fe68011e017df20031dc002fc240014100170d28000f28008fc400cd005f14800dd802fb2028fc005c002001b300bda093100177420025c02f3f5000bcd0017c00800211002f034001ee0040499c8000d7c005e100f3002f020156017804018ac00bd008009e5001717840011900809fd3a00016900ba0fe005c88b00baf4000e8017a0c5800bc401d005e0802100b90248017e18059402f9805c04149e98017230200bd0c02124005c44dc4002f3815f4005c8232002f39009f805c3f80187802bf80a64005d058c002e4e2805f24063d002f90cc805d540069002f2821e01721c3002e4100a540176480494800be413b005d54047b4002f680f9005dc200240bc203a805ec20007400bc203b017a080053002fc10020c0173fa0061402ff40ffc017266c02f39000ea005e0813d8020a24670020ae0c00c500bee0,
    checkedBlock 64 1676958 0x346010561008c05dc4004c00f10de05e0806f00ba8c0311005fc09402f04005c01721013c802ec42001bd002dc9001b6c002e1900a5cb010007d02e43008f4017f12f00bf0800c401727f200bcc8038c017bf1000596002f880d900415c240053806ded9d000a27b402880414227810504270414081540414455010533200ad805e0040019027080f98017cb100089400bdce4003fd005f72001a802ee7a000e3c004e281de027082b580173a01514002695fc0001101055b405d2102e4fd805eea0095400bca09605c8f82ec840064805eea0022802f473401791c40b920385f39007b600bea1001680b7240109802e1900aae005cb7400075002f28031005c818c00bb05000234005e20f1802f61002a05fb2800cc0bb0d003cc05e20fc802e58a001c7005c9e1400be6a00,
    checkedBlock 64 1758412 0x17e802e4406a805f9052a00bdc80ef00b2837402e7402e05e1008b95200a5e005c32010f005f7d003a405d4be00b91160172e804e80b842da017041340b99012a017940c202e4524017a350013300ba9ac01723e402e7d004b401791c500ba41c9005f206c2002f14064805ce80ec0baa10003d005eb4801ae400b840848017040a17000b990071c005e506bf002e4bec0179c804d600bc10057005c9f700bd5200c5017b6013c02faec05e43380bb204901725e402fadc0050c017fc022f1401417229600bd500b817480280be438405e280f500b9d02b405d420130ba685c9aee4041805f9b005fe00bf07f005d90279002e403a005d0811f802f308038405da590001b020ab2806a80be8,
    checkedBlock 64 1787692 0xa26005e8737000b8881017d1f94000a2c10017221020ab9019100b9327005fe407e0bf6c0245f8cbaa022805d7d200b921e017dc0f7802fa0228017e34a00baa0310179f0157802f73805d74d0016499017540a202fcf0056805e640ba51017914c0ba8b205d5dc02e497401724091802eca85f8c700bb207ec01723f600ba101ef005e1073200bdc800240172410100bf70800d605d7a01c900b8418817040440b8700df8017d4c802ec91b00179b02eae6801725cd800bc8ec105020af10017256c800be5e800ca05c104e80b8d007d005c41be00b841b05c107780b9d03217c1500069802fe405d805e32000500b97180025017e4be00be20,
    checkedBlock 64 1805114 0xf3002e4ab401782a0018402f01003578005f28050802e481805e950040a00bc34800372005c93900b8878c017a429002ea3b8178a003200b9120f59000202f6300bd01723803c5002e10800024005e6640071402f9dd0005588005c848c0001e200be6605e46902f082481751cc00b91e40395bb000590017ffc02fb484005eb9400bac72005d89eaf8ba582c82e02ea050054a600b93d05eaa0066802f2814405c8f82f3d0006805f416a00bdd015a00f52fbc017252e7d0012805f47302f840285ea2000100bc40c405e08131802e481805d72005f00b9fe00e54017fc0da802e8474005c86202f2a009405e102502e8720172020bd34026817bc072802f,
    checkedBlock 64 1864764 0x49c02e8348017210a00bb902aa017e6c0082801fae20401fa64038801fa26d2007e9080b81fa98400c81fa6a48000500bda01d1005d3a1002e464400e5312009b017bb0042802fb2f005d8ce02f50805d2880b91b8801791df00b82018c01721e5002f55002605f51000380ab9403ad005c340320b9a1002481742e02e41900e52f60013805f24011402e212a0179c090b92705f350048a00bb0e00b52005c8e0022f9c801ac801756c01640bf0cb005c32002500bce90035a80170c802f02e1a60023d0057e407d402e22979c0b82e4530175e10016a02f0813a0057900bc2002ee88017601716400ac0bc203c17b14014900bc21400178c005f1050c02fc24003f00fd5128002a805e200c0bc100588017808044c02f940,
    checkedBlock 64 1903518 0x34805c8db400b92069805d81c802fc385d9004d002e409a005d081f602f0822405ee4068b92000805c743800011c0082b7035402e4224017104602e10e901746fc00b900b005cae012202e10d205c7001d002e48190017118e02e101be005e28018400b9024801760a0027c02f109a805f2c8016c0bb500ea0171540164400ba7100279005ec980017e002e104cc0171c0040b9139005c42f402f494e005d4335002f1406d01720680bcd4039817492802e4370177203c20059153800b8080441002fa30030c0105460c10105683280414a2820173c09a801fadc1e500b93b403f580802ec0415db803b700415f81160178a019402e433805ea819e02e90f5017c809c02f140632005ce80296002ea100,
    checkedBlock 64 1934236 0x5dc02e483d0415209405ca03100bc81605ca0d602fd03c17940d602a6271005cf05780bc422817d10028802e14057805e4020bc20ce05ca802e02a48c008f805ff02d02ebf3005c9472bb9005502e4d7adc00afa26e0178c022fe680208172dc00940bfe00e805d045002e4fa05e5404502f0832174882e49a0169a011a02f7839d005e73c00bd32f8017118202fa0a2001531802e41a04157203fc05c9da02ff20245fb60130bf3052a00a05d301002e447017dc0de02fa0dc05f910baa04a05e7c01680bcae0175d407889c82ea82c5f9e01d9a002fbd01749500bc82f805d46680ba,
    checkedBlock 64 1942422 0x4bc0105122404143200bf005db6c001ae00be4e0035a005c9022600bf0100087005f504004ff002ff04002440172498006bdc002f770105201f00172005e000ba59003ea0172339800bd9900144c005e1029a800b914680175f90011ee002e48570017b4200709002e96400e3805c8bae002f7e400019c001721284002f3f9000934010521c10002960171240080802e000100000bf00170c040017d4c000b8008700001bb801710ad400b841294001c50720bda817c11c00bd1a01743500bb0a80e9473002d19801888910078947a0baaa05c8850072b2b8016602e104b0171c1d0b90a405c476c00e1057805cf06b600b88450179c0c40b9372017b1a004da00bfa09205f2016c002aa80b6805e503c2e457805c83801e36002f8fc801791c602e10,
    checkedBlock 64 2339180 0x500b906a8017fe40156802e4a0c017ff200542e489c017bf2000d02e44e2005e5c200030a8002f6a00bdc005e8aae002ef58c0007ec017f8512002fa8030805d6880b92dc0160601594009ff022900170404a80bc060005e005fe18b002d860009805c381f300bc8ce05e102680bb10400136c0016c9002994002f90fc6005f04053e00bb8401978407690002d8a001888005fa034a002fc10019d00176208007690027f040074804d5fa000d700b905a801710cf2002e103d2005d423002e4709000500802ac8002dc8050a005c8c7c00b90400a90017c50041200bf4360e5704004c05dbf2001e3802e47be005efc800b76002e48ba005f404001322000b974100016c400160080140c8000b9508001848017f1330000e1d000bb8809fb00171119802e7016c01748401ac2002eec03d80415e9f001052,
    checkedBlock 64 2513468 0x20415040c2041442008a017820478082881dc0082a13005080bdab800d40100b916405d8c074a00bee0db01722980bf350015a0158a05f02e4b7017fa0226800be40ce200178a002c020a9e803b200ba094017222a00bb900178010573600f8805f87202ec81558017243402e8409605e61000d4800bf08c003728017c204780bfc22817b0c0185802e1c04aa005e400c02f081f05cc060012d00bfc18d00168300423002f0400ba005f039002f234e017841282b0180329c005fe041c00bd860069805c380da400bc887805e10060beb840002680170420057600b978400339005d18086802ebe0170c005c610016b800a920908047bc80033940008f7c800154017237a00bff9003305c93f400be01002d60171f900027802e4ac805f06015c400bee0,
    checkedBlock 64 2562956 0xbc90017ce0aa7ce005d8082f47805d5f08002935201751282a82c05c849c002ee401305c8c8802ff900741521302afd8032a017df80beed10017ba5002e8944005d8aa02f7f805d4ee00b931e801751982e8b201721880bdc80741720cc02ff20161722882a06014f400b870289801765902fce414c825c05c931802e652000d5005f54028402f470a005e21ba02f0406101724c9002f10801f180176300e22002e2088d0005e70228800b92024005f048001f400be4192017b900140b91ef80174240125400be432b005f04057b002f50802648017840b0be02005ae005c0e80046802f42b500178846a00bc1016d005f28050bfd03ff005c99b00bac80]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def odd12Group1 : List (Checked 1 11) := [
    checkedBlock 64 2575927 0xc6005c928005202fc200f84005f44078402e081ae017fc0392002f85805d6cd002e4dbc017ea01502fd9400c701761a0067200b97e80056805e90800bf00af080ce05f8040001200b8294001a7005fa07d802f5086805efe00e0802fc3017507f000b90f8200175d980016f800b82780077017e404000a0c00ba6720001b2005dd01d2800baaec01722824000af20156010540200612005e8040028b0020a17840012a40082934c6000026d0001c1e017c22802f9d18000d03d002ec1f017a89002eaffc00148f900ba8a8805d6ec02e4dc4005b0c0014802fdc08205c8e602f01801705f440bac6805e451402e108a03c57200905c817802e81802d5005c381ad00bc860805e107d02e5370009205746bd002ea40324017a580be,
    checkedBlock 64 2734136 0xe5da1000c2e654001178a078b90b817fa00a600ae40958a002c020a9e804e0ba485c84bb902f2017e6c01a82fc6417640e2e4ec805d081af3080221005c7a240002c1002e20578017080980b820636005c8843000bb26005b2005fa820a5b9c00b92a04005cf480012400b8803805c21d6c00b820db0172214800bd990007e8017840c3400b92a0c005c6240001200b884a805c20e300b82013c0172159002fa10096805f00801540bcfe4000a406de73d00071b0009c5039900405080581051d002ac004048f340006bc005c100882fd900eb01720ac02a48c0013780057f816b2002ab3001968005e0800b9000bfe405d25e00b90b7005c4a8011a02e87a01725e05e8d840067f800ba3c8006e0578402c402e4,
    checkedBlock 64 2823736 0x697002fd749100be4206015981b1002f8a805d005002e4d940178100082fe60042801783c02ea49005c82a02ed98004a017820520bc0405d1dd000a47b017ec806e43d40153360062402fcaab0017ac02300bd1405d7bc02e476a005ef200f82f0826c05c834082b260147802fc85c01737d0018c0bfd03a817ca01a0bfd0108172049002f64c004b805f0c0baf6805c9a8400bf5d000a9005f20a9c00bc500ae017725000fe802f44c805e2198802f0405b4017ca010f002ff40d7e005c97d802eb200b405e08022e4200e178203bc02e46b805e130072f157000d5cb90a171200d02f6c0385f78bc801805d902c2e4,
    checkedBlock 64 2839399 0x4d80b8818e005ce185802ee8801a601716400982f0816c40016c5003b7002ea7f0007ea005e070005023de4001fa0046c540030a00bf940073005c835802f054002a805c5a00902dc8035805c9ae802fc200f6017842000980b8fc800de40172541001ea601e2017b48014200bc8b1017670c000ab1000bbb81800012401747f400bf305f25d4002f8c174c6400bac19c05ef0bace805c8ed00bcc105005fb40baf7401727b600bb180ba78005f399002ec91b00179b02eb5e017220f800bc869017040e4400b90524005ffc800a202e413017b120077a00bb076017b880ba6417227e00bc89605c100d02e4cd017c26002f8082afe02ebb5800520102fd90061805c98d2002e68c00,
    checkedBlock 64 2927735 0x2a802ea3ca01051e0cc805f7032402e492805c54051600bd00b005c01006bf080141706a0026402f14073805c93700bfd0082017c87102f14082c0179e805c200bade2004490500bb900e6011e6c01c823c084590503002e4a8a005d0808bc00bcc2008d8045a8600147002d2b00154a02c868166c02601904e01710d40b8c1d1005d6b02e4ac400562400b0bc8be05e106b2002a180694017d30bb15d005ea100ba341724ba00bc89f017040e300b90f2801730804202e8c01788017f818400b6500a2805fa0a82fa900e85e43902f081c5d06a0000602e87a01723e02e8400d405f04000a00b86401160177d200264800bb1040008a017841bd002a180,
    checkedBlock 64 2954920 0x362002f8c0b85d0a0b91d016e4018b90a405d4c006402e30400ec805f2500bab1017214402fd900bc805c986020ac9804210023c0bc0110c1000ab800b3a039600b22a600588b5c00b08124016bde00b2117000625e802b200b920f4005c42f200b842ec05e281cc0592380b24a005e80bf080f605e21fe020ae1a00086002ec5001a8178320043402f4070175841600bc8580175ec0b92cc05dc80a40be5011b801721880b88e94017a2980ba8d50178a017c02e47175301f9802fcc805d7902e44a805dc818202e3a01705d2bc02e42a05dc81ae0164e7802e020014802f1300c205fb3006a6205c8a40b830053005e3047200be8,
    checkedBlock 64 2968975 0x7a082a44902e509205e43502e508e05fa0c7c002ca0888056101b02e0100e50170a040a00bc85e05e1018828a8172400a95bc0003d005fe01402dd80c417d8660baa417277802f2401d817c86e072b0406bfc80f17d5802bfc05c0414305c50017f831802c6045c017f802b002e8c003f001751018a802fec805d18807888ae02ea826405df004200bdc403cb80178aa00ba2d4017913a02e104417241d82f20e17840e300ba1008d8017840482f72015c05c900b9002ed61000df8016d4038402e2d00634005b901b0b91cc05cd28004e802fd0a85f5201f82f21ca0178405a02e5530003ea005e0816202f4a05d6db000a4d101717004f400be8,
    checkedBlock 64 2990962 0x882fe417db80b60149a0560702f2a05d1e802924166c0087800191f05c4642e300205d72e450e50840041704032a15004ae000578b93c16e4023020a23502e2300c6805fe1ae00b0c02dd0017dd00d6802e40a805c4349002f44a05d45dc02fa36a0175207302e4cb015100c0b8c2e174c82e470bd38c000a017020685002f4e40175fc2002f9027e002c1068b8301ff60017fe07ff002e3602714005e42d6800bc41620170e00004002ecea05e8500ba63a005c98bc00bc8f9010502003010112f80d94024002f05f2002800b720390112b041441c002605f75020a9090b84038105120,
    checkedBlock 64 3001627 0xa2017a0f402f10d0804148c0514017f1f0be503b405c3817900b884e805e707102e4870173b01c820af1220a982ca0082b107e082bc29020a2101bc0828b002a0082b707882896d00829d81b2020a50401de02e493017100602f2480352702e4ec17630112802fb8206017213402fadc0003a005f44dc02fc6e40175406a802e78059005f37200bb145005f874802ec833c05c95202f4c01d4017e94800ba0f01051052017d0d700be4271005e50095002f082240414740c9c017a43402e9500ac803f485d800fd10fe010512010400fd62061803f4c1004c400fd1b600bc2005f8c8802ec8277801720b600ba1031e8017984000ca001faac8c0017d00bfc070175c048ba,
    checkedBlock 64 3022250 0xf82e4917a300fd00be201450001c12006e92880b91b8174d802d402f6407f805dc10049a00bc100905f10bac523680bf6403e81722080829a601882b0406e05784100ace6002e05f0202ea45c9afd9000d805c89c082b2601e40bf23405cfac003702ee60370e07a0b88ba05e70742e4fb01780c004300bf819805d8c00a1002e2259005e706d80b92460179ca006902f14008805f200900ba42be017c80280bae0ca4017df40b93898017887d5002e0833405ef01c9800bec701762d200bc4a0174a700b93c817919a02e0802405c93202ec4801620170d013a02f868015a01784010b9500e9005f358004300bf8,
    checkedBlock 64 3036220 0x43a00bce07ec0172567002f8b801c1005f2817ac001d82017c3c0be9b800340ec00bb1a17c502eb88800521b02ea061005d060b916d800595c001100b84281005e681ecc00be17805d802802f6b017550b9369005e43e0b82071805c879400bc06005aa005ec602e96e01791082e10c0802ee402c2e499017624010202f23e817840382e3fc00ed017fa06480bc9817cea802f8ce000534402ec517a8ba296001484ba81205d7e0b9020e558c02b08017c402e0038c0dd246039447174d805702f24072805c43780bce029400f20e7001e0980398179a80ba91801480a02fd900,
    checkedBlock 64 3043439 0x6c01770806940270800405ec500238800bf4387005ef2014c0b9201750017c82000bd002f040ae2005e0200b0400bc0100092017c82006702ff040030805c386000027000893b002a9005c8ed00b88d85c202d802e8768017221200bfc804330017c100a1400b92af80171c803ae800bf8a006a4017e83e5002f6100a10101420a85d80400296800b90f20177f900066802e476a005efc800b76002fa120022df0005dbe4002b7800bb2a4001b380174ce4000f3802f080658017810008c0082a010047e00bd0080049a004142480355005c0e1000261800bb900404005c2403e402f08113005d7840060e00b8e6360000bec017e42fbd58017d201a16805d962f8a05d00c00a4dd44101e25ec802e451c00552c013e02f229b005e100be00bf88b017630033c00b88,
    checkedBlock 64 3254456 0xd1005fbc80124c0082ba24001de00b888b017085d02e080db005c94f6002e5d802ee017be01d02f002001b7005e1028b002fb2200057005f1056d002e405017df9000340bd618000dc017f1b900bc103d601721003e02ec36000f1004f1de0026af7004c8208026e4072e004e1020b002e7407e804e8260270c803cd005cf45800002400bc103d560017a0a00ba7808005e4760b84050364c3004b017ee05180b9023005d8180012c00bff00758017082006780bfc80a8805dc90048402f6240000b001757b001581000bd6780174212002f2031005c206fc00bb90031005c818c00b8820079017bc800b600bd34023f4005fa079e002f5500e2805e8ce2002f20b9005c901bcc002f9a80024a0017433a002e45760016c9007e200be4275005dc814b00b8480,
    checkedBlock 64 3312500 0x2ac00bce40041005e0813d802e495e005ea90003402f6c074a005f12a00bc8f0805d905ec02e4704017e6a007880bc502ed005c8a9802ff40622005f2167802f1404940179e804fe00ba575001727fc02ee408310017e6c00e8400bf2f2017641056002e42da005d081d8802f30801cd20017ded80012a0082bf81a50082a1006c02f0202305d030076f002f3c083017117202e10085c106a0bb24800a85ef201e82ea6034b80177b801ae800bbb00ec8017be02702f7e2003b78017bd1000f6020a810115802f840e301740c011e2002fe2105dd801ca000336a800054680b93f601719019c0bb0d800612005e8b00baa84144926005fd90057e00b9207c17572006a7800b89200532005e64003600baa48007605c0201870082861001880b920,
    checkedBlock 64 3349560 0xd6805c440200b8406817040d5c00bec58008a05f373002f20c81764102802e46b805d66c001e402fc45c0174c19500befc05e84a2002e2163005c20c500ba8801ed0017c40f82e4a3805e64018bc20585f220144c00be2097017505001da02f49350017883e200bc101081725a402fc1801c44005f514800bb148d0005fc500baa36005c956a002f21b041408017a001720ae4002f5c800c2017d0c01cc0bec74005e837d000b881f6005f46f1002e9e4c005c8b100bdc8037805c92c2002e7e8024a8017a300800bb42f5801745c6002e4df40177207580b8480e204154980339005e60802e80b005c88a400bb207f4017214d002f5c800705c9033200b9fd002cb8017fa041b002e4,
    checkedBlock 64 3367284 0x2d05f08022e0a0181005f465c02f540cc174640b9044e06012a020ac65002e82180179170ba9000510005f2032020a0100d500bc103a60170900ea02f900205dc81082e1202c817708028bc200a6005d081a300bf980222005ebc400ba20a002c9fd802ea81905f9e0167c00bca5005d2880bc802805c20dd802e483c8179190bc20b1c0174207f02f08129005ee406102e480905c376001f700bc9018e8017c64802ec78f0017da0babd4017208b002f21f6017040322002e4a49001759b0017a400bcda017a6e1002f100b01718009800be3a017a15a00b8898805c21582ea2024405c44fe00b8406170406300b914f005cbb00287002f3c0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def odd12Group2 : List (Checked 1 11) := [
    checkedBlock 64 3378824 0x2c9005d950bd305d4a0b903a01791240b82048805c8ed2002eba6002a405ea40ba51805c8b82ea81d405d7d80b92905de401580ba0600e440179980bd16405d9c602fbe05d45402e47ea005f429c02fb705ea40ba33805e80300bd293005d41780ba9d805c873802e480e7801762a0be6135b0b93617901c0b8201d805c8cb00b950010568940bc87a05c902102e4d4005a05d0c402e412016120061c00bbb02c28017bd5002eaa9c005e44102e10ea0559201082fc405101723e0b882000a05cfa004602fa08c05f081b82f51006a05fc81272002eb90031017234010c0be8,
    checkedBlock 64 3387508 0x2c6004040100a605c6100401002e4801d4005fbc800e14008d298002d94001756044200828967802e2023005c21ac0829484020a247402fb90059805c80d400bb0c006d8017276001f5002e456c017115b00b8416c0414bd04144154017dc8018b002e4412005f2405660082b8c4001d200b9229003cec03ef0020a890035500082a0803f400bee07a805c83202eec0ff010167e0032f0017220402ffe40019805c834082afc800c6a0027a120020d8017884006602ff0400a604ed404c809d2c404f88b800094c003ab5017fb803e585f0380bb0cc05e8600e9ae01724d02ea81c80e923605c9d80b2e802e05a08a00b98685f7202f493805c40302e500417a55402f10f205cb066a00be,
    checkedBlock 64 3444424 0x78a004dc8112027cd802f02c5c70b1320a06004c925c009a1013b801398401c601626a4800195000bda001c04149d810512b100148b00038082bf819b0082ad80a2801a107d74000d040e2a001a040887000dd22c006b291e0003d433e0003d22500d2546006c80100f5020140d26701a4900a9805fe406680ba9a00ca805fa023400bfb011a60017638063c02e6b9000941057c802dc017c880395002fec0bc804150403ce005f1d1002f205b005e106a0adc80e50177a200315002eb5b00013c017bd02eb8817e407300b8103105e1042a002a103f5005ec80218020a44400390082a414200ba41758017c839402e4826f005c6400dc01b083f600d708012f080d05d0818a02e0100c205c250029a00bf42e817e0801a1002e5e1000,
    checkedBlock 64 3476376 0x7a6005c8b40bd0c008405c44680bce057d001727d200bb0c0283005c3063c02f109a805d27402e454e005f820027802e7e80293801727d402e20e48017083d9002e8f8c005c87500be4807a4017c851c00b72033c05c81fc00b904025e01764801fe800be43d3005f0401f200ba9400d813e80c2e5089017e80080bd84030817841f40bc14004d4005fa01300bf0400674005cfe8017dc009914e01311108027465017519409c501ac05c86c0bcd403c4d12c02643e04dc81418016464d000b8080261002fa300b92005e3065b0027a1f5005d4320808f00670027b80e5004c814802780801c405c1a800e1009c5017a0132054027f4010c013c83a809c50127004053d000cc0135d980264,
    checkedBlock 64 3487260 0xbc0b9114002b05f44302f840c4170501d40be845805ea81ac0ba5f805c81200b03004604157bc01744300bc8ec1752025402f90cc1050080b70178202580a84804d805f20aa802ee403a05c2407480bb8400081014208e05d08005802fe601b9005e62802e81a00b25180baa0c85f9e01e1400bc45d52f234c2062e48095005e42bc20d605d0812602f0822405ee4012e481105c77e80011a802e4824017104602610e501741fc00b93b60175e8001d002fa408017c0c800ba18b0017a02200bd0008017503700ba07401727fb002ee400c2005c91a400be1c00514005fa01602fb0810105102405c436402e101701052,
    checkedBlock 64 3514552 0x1ac017254400a658009080178fa800be8e41563104001613802e9668017917e02ea4057805f20116000b0c0804017be9002e88c05e40480b8426e0177203c2e457805f8c0083001bab1224aed814c05f9836f2c4179062ec601be017d2a02f20104e10242f4201978402200af2003b005d3c03a94002fb788017911c0bf8a4178302e85e801791f0bb412810548e5ca05d00bc8d72835c02fd0485e507302be2018017c3f400bc80ea005ca15e02fd027017890062802f22f405c609602ff52005d5d3002f20ac05c20382e4826e01790082f083b8172a00680ad0b601790bd00b920,
    checkedBlock 64 3517468 0xe78020a46028a00bf8317ca03780b8700217100602f3838817262402e7603c6017f0120202983d200be203b4017f02c802e42005580172c037802fb837c05c867400bbb010d801750401cb92981711182f4d54b915d8c05c2fb83b05c8740beb7002a88017d1c0a002fc3c3001754070400b9e0f0805f11600bb059005f9fe02ec802f005c88f00bd302348017b91002eb8810512858017d0e300be402880179405e802f08044147409e4017a05c02e95004d805d7c200b90cf8017241de02f883ac05d82006d00b9b600ef2005f8340bb20ac7001720dd002e8403670017984000f802eb50c00099c005e207296aa002c8d60175407480ba,
    checkedBlock 64 3546508 0x14600b9880270170c0f40bd24a017881ce00b9605417102920003383e81727d80ba52004d4017b6058600bf81040176300840b881605e702302e41b40179c6000d1002f4ec017590802e081ba017c80cb800b920d9017c84480ba4276017c83880bae09b4017cc202fadf005e61802ebe17581e1002f5dc01744f802e40b10017a84bc02f43b0178c0e3400be6605d88e02f38c01740f00b92d05e43780828105302e4e9401732400cb802f2291005d2191c00be42828017240b500b8680b9017a04200bc86605c9064806bc20060c0170408e802e040890178404b00b95004e017a27c02f30803804005fff0005402fe197a0f402f10,
    checkedBlock 64 3553651 0x606c209c1055c8019017240aa02f5f600133005f5c0bef96005e580685a0176042fb50075c30029245d440807496b02e4ff00522c00c602e0817c05c080982e6201ae0179202a200b88ba0067002c02e422c017609000f700bf880ac17211a00bb1200f605d9cc0046c02f57c0c0bf020014e700bb19817a20ba6c801c830ba8710527605c8a2fb900160348481a1601cc05e210700ba206e05f102e7002fe17405dac03902fb81d405c816802eec0a6805d50400142f917a11e00b889170805402f820245c8d0bfc8059017c8800d402f881a1005cb4c002180b820b3c017f046c00bc60,
    checkedBlock 64 3572456 0x10b00bc60c85f2102f200e0178404700ba30286017c882948829d07a0be85cc017cc17500bc53005d7e0828870baa00a0556ec020a2042a840d205ec81b82f16009810566e017469802f2032017586a0bc55c000743c2e1012805e406402e909c1056406404140c0b417d082f217c036101d02e180505f4a0bc890514204d949026817900602e906a10017c843402e482e8171110b843a8170411820a5202b01b081e90035c200f40bc20e9805d0804d802fe60355005eda802e829003c4461805d506c2fcf001880415d605d5880bc80604c21b82e481cc05e43c2f08130414840,
    checkedBlock 64 3575432 0x52b002e23705e208bc0068103968017d4a02ec435000184800afa03483b006c82205c102301a406803649200150bfc8057f901ac0bb4c0061702032200bd8a001d1a82e1049805c106c2e6c01450017085d3002e0809702038e00be75401790e300bc20e55d80cbcf01da01711e2e100841408297b758005c200bc8405d21c02fc832f005c080082f08008172603680bc7c05d31c02e4454017b201580ba220003805e470402e30aa05ec82e8120179022a1059805c9007402f22705e106180b950220d951d041522b81051201a03d43c7000ca05f40800b8ad017f882965020a7408c0be8,
    checkedBlock 64 3596503 0x31005ec4400badd017e1c2fa1b05f8340b941a17d1af00ba894093c01500be2101762f02fc010176403100b92dc05e981de400be3080174940593d6017d088400b9110801710882002f4f7500175180802ef837a4005ff2020a413802a40c2005d90164020a26180828a81c38020aa5ed002e63005c08005f5202ea49801791ba802ea30c05d66200b923a8017241f0802ec8a4017e19200bb20365001724e7800ba1010480105420064017b900f840059206010017ca48007a0b8580f5017c604101d25b0b914148b000c3002e082f05c0817a400be82017d18d00b8439704030b8f01505e95d400ba86d805d6302e4,
    checkedBlock 64 3606247 0x14a801723bf800b9b013817ffc02f4b605c43302fa3f81757602e49177a071c02e4fa805c433e00bd3b9005d474a00bc501c348469b80485d3702fa4920000716082bae9a60176460bef05d6c402e46e05cd800202f74805e828400b88e417d1984000a35017214202ea03168f4800b2620bb901b80b213017f40d8a005e93f2002ed062e005d769002e401a005dc807700b8480b640174b8001402e8a405c8740bd2174640bac0a405f9f82f60a817de402f9120179280bab9017616402f313000d57202e43c805d445a006a110172060bc60,
    checkedBlock 64 3607948 0x360bd0f5005e207202f040ed017240402eab00ee05e301a80be82a05d41b02fa0a2017781502e93a01791e202e103a05f20c50082bc4082b3d402f941749100bb3b80d88c01a93488c06a8940f522f01723502ebd00f170e041a00b88972005e702be0069290361201840bc409405cb02702fb81be01721e0be6e00285f3702e4185f84a02f5759a02e40c17360520be2815db40bf20d57700bb1ae0179980baa205c9ac0ba83c1746602e444177e0709002fcd64017119100bd0138017e754800bee740172421002fcbe4017d6a00ba,
    checkedBlock 64 3610810 0xf0802f901c1718249800bc9405559402f224201708642e8603e98017d70bb13c80178280ba7d805c9382f22e10502071724780b992003701790f500b8c36601787e00ba01805e405200b8419c05c902080bc8a856105580b9503a10552e179170b920dd017ffc00c82fc58805c41580bd09c05d408200be8ef805d1804b00beb817d9602f09805d7f02ec01805e4e02eba700149782ea2a135f0b90415f6000e02f86e00068e100b88485d1811c0bd3817cd2802f2a05d46e00bb0180df8ba582c8a202ea230054d402e4ea03c4bd00,
    checkedBlock 64 3614052 0x7172720a100100ba43081055a81056f3f00178aa00bafe401764902f05c0074702921a01751081d241900b90680e54f600d0805c305a0bd25817883a0b96024171062f381881721480bc1600164017dc8082b43f02f62d817a88290f80bc8fc179b010d0070ae820ac1300be780e123a805d99c0bf75ab007288240ba8fc10520dc010510380e519600e1c0179ac800be835c017b16c0bd2b005d2e5800bc86a4017520017002f905b0177a01380be144017fd80ba8c17a0a402f49f017504e02e96405c84b00bb902c80f511440414d1800bc05f9c0ba]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def odd12Group3 : List (Checked 1 11) := [
    checkedBlock 64 3617883 0x1482e08073005c83a400bb3200aa05e7d0069402f8a02b405e107580ba8801f4017103b00b842be01704062c00b910480176e400a202ff08028a801784156c00b8c880008a005c462c02e10d1805c106f200b922403f420003400b8d80842005fa4e00038400bbd402ab80138a06e09fd0152013c0801ec0264401940133880169c00270200ef8013c82003f500271407f40138401b0099d027f004c002000f5c009d33c04e0080050c009de2f80006e4017a04402f104017108a800b42301730c40bc4817a7d80b8854174604102f5417c2e802fe50174d900bb2880e96e817460a4441052894175da02e4620395a3800d9005d0fb002f423100175fa802e4fca005d463a,
    checkedBlock 64 3699804 0x1f00bfe980062f8005c4091002f0510013a537002e6366c005e462600bff201355e02e467017b18e02fe0c4dac03df002f9aa017602080a58202530588864080a46302e080e1721302e430008c017f15c0bf080910171500d202f0200ce017ca02780ba780cae005fc1480bf0802c13d1005700b82045017fc14bf81004d11200b922d005fa80dc09e7e00adc017f2e00bac205c8bc0baa03b10017486c00b919a00579002900bba2004010017100c0b842b08017041bd802fe90055013841d202e9500985c31000bc02fad4000d805c490035402f3203fe0136d6000df002fe25405f8400780be890034b4005fbc800ce01fab15000c700bdd40399005c450c02e10,
    checkedBlock 64 3721564 0x31e004153080243f4cdb00079300179c600bd07c05d3056e00bc648017a2500a2172005630013400bdbf005e818202114602ee831e0174ec0b910100157b00101002fe0805e866802e20bc05e100e80ba580c3805f52600bb15405e040ba485c856802f23b601704031802e43ca005fa401fa00bfc40045005e106d80bc08032805dd100460b88fe40170868b8207417386007d200bf1405e92202e204201013a01101743700b904805f08078bcd8050805fc3b80bd58014a005f0e1002ec4b805eac0bafe05c81e400bc80f4017040e40b9192017ee4001a02e8180278a0017be05d402e10400512005e100f402f0203e9005fd201cd802e1900,
    checkedBlock 64 3737320 0x97c017276c02ebd009a05c9e2e22d817086e0bc50161005c9f4802ea940044600461039600bc439817b0801a0bb69000158017c82c600ba8e805c9ad00baf4021b005f219b802f14013c01761a00212800bc4077005ee4801082e4141710d82f43f01750f40bc50158172542f35004d01742ac00b91d8177203c2005929c02e02001202fa300f92005f47802e829005f214b00b94189005f466600ba854805cf019600becd805e4425001ac83ec05c95d00ba540221005e83900b80200c605e101480b8350012a0178a019402e40d805fe81ea02f90d90178a04580bcf4024e01741a400b9068177204c402fcd800f200fd70703f4c828180105106b400414840,
    checkedBlock 64 3750428 0x1080bf3c035f80179fa00ba5101791340b8430c05c9022c02f214c05e103f600ba10326017841b4802f7203ee017240d202fb4e00140c0047f811a8023d0e5ea190ba0c0048170852f34033805f17600bb266017cc2ea4c044870400bc85205c101a200b916080174b200660bde805901712803b80be0806c1726de00bd89001f81710482e101170416c0bd5b000ec05e0801b0082bbe02e908172760bb8c027c05fb80f82e41605d518012100bff03e17ecc013500bc100c817f502eb481723cc02e190060805f0403302e4690173360067402fcbbc017c41f100be0403b20178417900bb02800fa805c9c4802e21b81708520ba,
    checkedBlock 64 3769758 0x4e0bca02c15841f0bdc80c2805e43380ba439405c91f00b8883017084f02ea839c05d809400bd4553502e477805e4520b8208701721be00b95011054d080010ba4e805c80402f0c01484005ff2802e871801790905843a817dc802702e4b605e8a00afa2c5f081d0b9dc01e817dfc0bb851c017de0ba23805c8a602ea83d05c281a1eaa58059600bc8a0175340bc8fc17081502f040270174a80642f4a50179028802e480105d41001880bfa80d74e202e4f817920015b000be42881056080d7f9004202fe9005054208e05d080b0bf980aa805f640baa82c970baa0,
    checkedBlock 64 3777304 0x782fe200dd005fd80e500bff00560171b01e9400bcf027405c401d002e10f90105020e205c80c002880bda817cfa802f850174cc802ec7203a5c40b498062238807894620ba0e05c94201ca58e0078d800be89401790082e10f66005e08132400bf412c05cae008e02f8105c837e002e61ce017cc100bc86205d201080882c0b88ba4007084102e7823b005f7480bb11405e282e8a81723fc02f20ec05c102080b93c48017bf6005702f87805e9a202e215f42280ba68805c8fa00b720045c99202e41c00ef805f1dc02f20505c21dc0b920490105482a05ca08602f205c05ca01e02fd0,
    checkedBlock 64 3785820 0x1670080a9782024a8031809aa101320580992018804f10218080982001a0266d803840405c7280404c822f0040440d8040484059401014c2008b8040499180004c04153501742d00be40105f36004bc305f0d402f65d3380bb1b80e976174e600a4620414a2f4005360b90e80e52e300196017fe0042e7700714017a079002ea15d320b90a6801710ea802f103a05c080fa02f95405d85d00bc9405d37402e4fe05e43780b820e841449c171840190bed80110178480bd26051029002ee806a05d35c02e4a8395e1007150c807f80be08063017204d002fd2019779805a05ff01b402e10320bc080,
    checkedBlock 64 3804398 0x44c02e140c204e94202ea032013d0d100828a024098700448017dc100bb3020179a809a75017260402f20f6017040da802e4c4805cec026402fe00817980c5002fe0b5005f20fa02f630f005fc04402ec40132005f1006402e583a1005f2db002f22e405d906f80b90ce801776010200bf89e805e0819500b908099017a18035f002e4cdc017100d009e480a921e05c87602e2402204156c0b84017ddf00bc878805d9076080881a4009b42005c805c8b801190080b41c20080b88820026a82540404780d404058e6a0013632080b9054009b20156004c82d4009d30172010149c80134f409928404f40a09e41a813941a08027082240404740,
    checkedBlock 64 3808556 0x12e8020a904820a040308288930082993002ec02f96804d55402e49605f37005a4027ae13243809e40d04f2012026381dc04f9c09d2f813583c6009f8601358409911813b11e02f47805e94c802e229813d0db00baf3401721b402eb83b04004f56402641950009544180c004c105f4027781fb005f39200bb00f4004ebcc009a3f013256809c8b34017041cc0b91a60172f400e100bc86701348048054b20de01aa800201710bc09840fe4004c1077c026740f41014820024c10127f819e013bc26a8404c82e026c819601720f402e5400958004f358008409f8cc13a15c02f10ef805d18118c00bf8,
    checkedBlock 64 3814504 0x13a01708160b8201c174b30016602ffc0b14017ac1e40bcce01752300390617b48032e2297081c80b8207c17248bd480fd017c4017802f120041005c6c075200bdf0012017403000bc802fc00805f10642f8100b85e1006c02ed8e00319005fc39402630e84fc24122bc197802e21e817ce4027413805cc1f402f22a2017ab40269781720bc02f60c817f0cc0b850158130817402e080104c3800300beec1764a0bed8134b0b93081790882e083a172760ba3a008e804ef817202e45fa005c44e09f181351300b9182017f4161009e700c28010562c105303a8010543d0040485404144,
    checkedBlock 64 3826028 0x6702fc185d902e0b90f05d080382f0814817b9017816480b9005c667c0001c809ed02105e882fc22805f0a00b452805cc1a80bf42e94b886205c607b00be45f53200bd0d6680bb0b05e4a02e89200526ea3c414ab05c97f0028fe00d4805c1026402e3405f805c44d80bf7817a1ef002e61bc05fc0d402e3033c017f1540bb58007805f3cc02ec5d017a8ba5501721a200bc8b605c100f600b9103801759b00074802f7205e890802f1017017186ce00bfa405e98f00b88fb01708360ba8807d01710f40b841c5c102c2e43ca005d89000080b88,
    checkedBlock 64 3867503 0x185d242e4e10177203d80b84808410525c0189801748d802e4bec017eba49805d6000c00bf097b0fa400bff9005f008800be505d127800bb126017f8c01aae405c8b100ba85500d5a602e44605e3066a00be3200349c0bf1b817d13f00bf347005ca022fa2f7005d40849e0e1805f6fc02ec5a805f9bf00bb20704017205a00bd303fc05f1a02e9b5002c8a40be8e205c83500b881605e9382ea2505df040402fa780414a0405c84a02ec80b20105130c041454057017a5f02e6300744017f880ba9e805e401402ea3744b90b2017241b82ec,
    checkedBlock 64 3869086 0x5be8004a86400920849b00a405e6a02f9f201792401a99c05d8b82fbf805d620b91e1750740bab9805c910bbf022817e1a0b88d17a220bf1617c5c0b91105f8f0bec5d0d02e41c805cd80af0f017a1f02e206817d1082e8dc05c922ef40b172094800188717a38ba81a041514022e00349690069b80485d15402ff56000760aa3402e907005d870bf0405d3a0b90b05cd804bef817a2b80b88a5f41e9000299721a082ba8045aac0b24902ee40ac95fd02617a5c2ed0,
    checkedBlock 64 3870350 0x27805c9e16bd001a05e89a02f102d017820742e4e41755807702fee05c20a300be8f94017284f02fa2505d428be86d017786980bac6805e5602ee1ec05e9602ea45ec1980bed301790c82f63c81056504158a88017aba7d017623c01bb1c00d5740691180d51681ea45e02e4685cba00c4400bd3f9005d4442fa16d8017285ae00b8700617dcbb36178c2e8c40548f0bc8420414080d80d25206aa40056017081c2e08097881502e582a17de2f2061764010b93975c802580b8fe000f805f1b02e4df9788013,
    checkedBlock 64 3873308 0x5c17d8a400b93eb005c436200ba701905ffa02f4fc805c40280be80701746500b93505de807082889d801c210a20a087420a8a01901ea262082a5e800f202f20e405d205b00b91481710f4400b8425817540ca02ec60805fa20a48a02e4b0805e40f02e0837c05c90700b95038404141ac008b805f94b889f017a0780ba8f9805f437020a46029600bd438017d4b00bf975ae02ece5f1f00ba3e01483c0ba81205d1b600b9288057d802bd37c000694602e23746008bef05f7280bd5d7f80bb13d5f174b0591c5d42e00a]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def odd12Group4 : List (Checked 1 11) := [
    checkedBlock 64 3877277 0x4a02f58045fc40baac172760bbb020e00b2872402e740785e4bd066017885d01630bc17ebd05041423b05c21f816a203c5c45a0b8428b04070b9144153603dc05f8ff802f881e817160271002f108a05e080e2fca0c0171b004380173c02605c40e0b842f1020517107000c40bf2505c4582842505df81040bea17c2e802f8a05d6c80bb0480e97105d30a42414a2a1745a02e46203959740025c2010b8201170e01ce00be641764980bf74540b93181790081fa040882e4a4179fe001c402fc60401710f700bd8,
    checkedBlock 64 3884644 0x191003a4a0207d27d805c83b0072b1fc004b0800b820e3100171a0742f4a05f8582f085e8e2e63c415717a6c2e232817183dc02f1e05e9140b887a05c21cbbe0c85c2124802f3407417c4bb0bb005e1c0ba76805c8882f22c5c107902e4f85eaac005b02fe40b85eae02e89817c858bcc1d04158a05d1a0b9308174d807a0bc9007817c7e02ece3017db02e9681722a0bc8b841408268172360b8cf80037805e81e02f74c017783980bf1617981b80bccc05e92b400bc4308174c130a000710da805c9000402f10285c905dc02fc,
    checkedBlock 29 3895336 0x1340b842a81704124082848060802e9afc005ee700bb35c05d35b002fcc200172da00bf0c05d1dc02fc083a4a441547c1836b6040fd31780e9441d5c400e47e03a562c8179902f86e017e20ba76401763860074a8d003a09800544]

private def odd12Packets : List (Checked 1 11) :=
  [odd12Group0, odd12Group1, odd12Group2, odd12Group3, odd12Group4].flatten

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem odd12Complete : validMasks 22 12 = SparseEnumeration.sparseListed ((collectPackets odd12Packets).map Profile.word) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private def odd13Group0 : List (Checked 1 10) := [
    checkedBlock 64 0 0xd3c017ff420005f18002d92008f48005f21c9802f82029c05dc2004bc203417b140118802fd0b2805f8201f202ec41000b12005fe0800e8802e58040009248005c578400058d002fe5b20000c6017c04003c400bf008008c805c902e5800bf01002c320017d4100049f000bfc1003048017e4c800289800bc207428005f8020000338002f40100060e8005d4c12000123a002e1808002fa980017a23e4000156802e46f4017ff2005302e4dea005f00801506002e3f20004f005c95900bbd2a000a808005dfd08000d40ba1e805c8f80a6c20014fe0017fb28007d600bfff40012405cb5040002dd000af7530000881001784600ba0a700172586800bf00400096017f39640000a1400b907e60017c020028d002edf9000e3805c833e002f7e400019c001721284002e63bf200000660172563002e9050004168005e1ea000c77000bf090011f20017e97c8000637002e43028005f7e4005e4c002fc24006f9001772c02000016210002eb717100000,
    checkedBlock 64 3550440 0x115801780400b6c00bd0080068b001717840008c9000bc059400000e8017a0c5800bc401d005e0802100b92348017e0c00e22002e2148d0005e7002f4002e4fb90017c120031f4002f9058805ee4043c02e40108005d090016e4002f90f4c017c1007c802f5080264801784086802f80800674005cfe800d40bfd03ff005c99b00bce4003a80178204f600b92578017e0c00d9400bee03b017238200bf35002fc05e2806d00b9153005fe81c1a002f90d388005e28092802f3d00c85d5a200b92f74005dc81062002fcd803e2017e1c80bb20556005c9cd00ba10291005e61006804002e24480012a8017e0080076f002fb590000c3001704200401002e5e10001701700803e1800b8c2000fa005c904c402fde4001f805fbe4000aa00b91d5005f7f20015b400b901405f7e4000d02f2e9000f770017b500f8e002f4,
    checkedBlock 64 3730524 0x9b017905001340bfd018405c9f4802f9fa0029de0017c87de4002f1409e401790500175c00bfd035f801725f600bce4026b005e0802b802e40fc017aa4003100bdb00938017c05802f213c05d9039200b9272017e6a0008bc500505c9b0bfd01da017c8260bc500160179e80542e8544005c84bb902da017e6c017d400bf13c80176416b802e4819001742043f002f30803c1005c7a240002c1002e20578017080980b82005b00172720c002ecc8037380178010003f400bc20cda005d7a100033200bb9e80056c0138a06f40270810580173a0142400269634000ec17ec805180b902b005d8e4000f402e9c10000c40172063002ec14008fd0017c8801502fd94003de005d8680147400b97e800f0a005f808004900bf008006f90017b342000733002e99c80006c80178401ac00bc080,
    checkedBlock 18 3884348 0x2e9e0017ce6400bb246c005e6c0bad7805c883e002f21a405c100c8800b92924005f6240077a00b886417084b02e0806817da9000982ebf6000b5005f9556002f883de017c0803e0bc20]

private def odd13Packets : List (Checked 1 10) :=
  [odd13Group0].flatten

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem odd13Complete : validMasks 22 13 = SparseEnumeration.sparseListed ((collectPackets odd13Packets).map Profile.word) := by decide +kernel

theorem classify23 {s : Nat → Bool} (free : Free s 45) (total : count s 0 45 = 23) : Classified s := by
  have split := count_halves s
  have even : count (part s 0) 0 23 ≤ 14 :=
    Portable23.even_cap (restricted free 0 23 (fun j h => by omega))
  have odd : count (part s 1) 0 22 ≤ 13 :=
    Portable23.odd_cap (restricted free 1 22 (fun j h => by omega))
  by_cases high : 12 ≤ count (part s 0) 0 23
  · rcases (show count (part s 0) 0 23 = 12 ∨ count (part s 0) 0 23 = 13 ∨
        count (part s 0) 0 23 = 14 by omega) with h | h | h
    · exact family_classifies free 0 12 11 (by decide) _ even12Complete (checkedPackets even12Packets) h
        (by change 11 ≤ count (part s 1) 0 22; omega)
    · exact family_classifies free 0 13 10 (by decide) _ even13Complete (checkedPackets even13Packets) h
        (by change 10 ≤ count (part s 1) 0 22; omega)
    · exact family_classifies free 0 14 9 (by decide) _ even14Complete (checkedPackets even14Packets) h
        (by change 9 ≤ count (part s 1) 0 22; omega)
  · rcases (show count (part s 1) 0 22 = 12 ∨ count (part s 1) 0 22 = 13 by omega) with h | h
    · exact family_classifies free 1 12 11 (by decide) _ odd12Complete (checkedPackets odd12Packets) h
        (by change 11 ≤ count (part s 0) 0 23; omega)
    · exact family_classifies free 1 13 10 (by decide) _ odd13Complete (checkedPackets odd13Packets) h
        (by change 10 ≤ count (part s 0) 0 23; omega)

theorem opposite23 {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = 23) : count s 45 45 ≤ 17 := by
  have half : Free s 45 := by
    intro a d pos within
    exact free a d pos (by omega)
  obtain ⟨w, known, tested⟩ := classify23 half size
  exact Portable23.continuation_of_covered tested s free known

end FourTermInterval.PortableLeft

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
      rw [Portable23.count_append,last]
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
end OMA.Erdos142P23

open OMA.Erdos142P23.FourTermInterval OMA.Erdos142P23.FourAP90 in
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
    have opposite := OMA.Erdos142P23.FourTermInterval.PortableLeft.opposite23 (backwards_free legal) (swapL.trans high)
    rwa [swapR] at opposite
  · rw [max_eq_left rl] at high
    rw [min_eq_right rl]
    exact OMA.Erdos142P23.FourTermInterval.PortableLeft.opposite23 legal high

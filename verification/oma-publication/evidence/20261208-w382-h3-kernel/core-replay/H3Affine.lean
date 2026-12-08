module

prelude
public import Init.ByCases
public import Init.Data.Bool
public import Init.Data.Prod
public import Init.Data.List.Perm
public import Init.Data.List.Nat.Range
public import Init.Data.List.Nat.Sum
public import Init.Data.List.Lemmas
public import Init.Data.List.Count
public import Init.Data.List.Sublist
public import Init.Data.List.Pairwise
public import Init.Data.Nat.Div.Lemmas
public import Init.Omega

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

end OMA.Erdos142P23

#print axioms OMA.Erdos142P23.FourTermInterval.AffineCover.fastUpper

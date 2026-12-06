import ForwardCatalogue
import GroupedMask
import IntervalPartition

namespace FourTermInterval.AvailabilityCatalogue
open FourTermInterval.Extrema FourTermInterval.Capped FourTermInterval.GroupedMask

/-- A score is an upper bound on the remainder of the actual selection when
every site in the accumulated forbidden mask is absent. -/
def ValidScore (width : Nat) (score : Nat → Nat → Nat → Nat) : Prop :=
  ∀ s : Nat → Bool, Free s width → ∀ (start length banned : Nat), start+length ≤ width →
    (∀ i, banned.testBit i = true → s i = false) → count s start length ≤ score start length banned

theorem min_valid {width : Nat} {a b : Nat → Nat → Nat → Nat}
    (left : ValidScore width a) (right : ValidScore width b) :
    ValidScore width (fun j n m => min (a j n m) (b j n m)) := by
  intro s free j n m inside empty
  exact Nat.le_min.mpr ⟨left s free j n m inside empty, right s free j n m inside empty⟩

theorem capacity_valid {width : Nat} {cs : List Nat} (known : CapsValid cs) :
    ValidScore width (fun _ n _ => bound cs n) := by
  intro s free j n _ inside _
  exact bound_sound known free j n inside

def available (width banned : Nat) := (2^width-1) ^^^ (banned % 2^width)

theorem permitted {width banned i : Nat} {s : Nat → Bool} (inside : i < width)
    (empty : ∀ j, banned.testBit j = true → s j = false) (on : s i = true) :
    (available width banned).testBit i = true := by
  have clear : banned.testBit i = false := by
    apply Bool.eq_false_iff.mpr
    intro bit
    exact Bool.noConfusion (on.symm.trans (empty i bit))
  simp [available,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,inside,clear]

theorem masked_valid {width tile : Nat} {cap : Nat → Nat} (oracle : Oracle tile cap)
    (parts : Nat → List Nat) (size : ∀ n, n ≤ width → (parts n).sum = n)
    (small : ∀ n, n ≤ width → ∀ k ∈ parts n, k ≤ tile) :
    ValidScore width (fun j n m => cost cap (available width m) j (parts n)) := by
  intro s free j n m inside empty
  have within : n ≤ width := by omega
  have total := size n within
  have result := GroupedMask.partition_upper (word := available width m) oracle free (parts n) j
    (small n within) (by omega) (fun i lo hi on => permitted (by omega) empty on)
  simpa only [total] using result

theorem partition_valid {width : Nat} {cs : List Nat} (known : CapsValid cs)
    (parts : Nat → List Nat) (size : ∀ n, n ≤ width → (parts n).sum = n) :
    ValidScore width (fun j n m => Erdos142Interval90.Boundary.budget
      (bound cs) (fun i => !(m.testBit i)) j (parts n)) := by
  intro s free j n m inside empty
  have total := size n (by omega)
  have supported (i : Nat) (on : s i = true) : Bool.not (m.testBit i) = true := by
    cases h : m.testBit i with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion (on.symm.trans (empty i h)))
  have result := Erdos142Interval90.Boundary.partition_upper
    (available := fun i => Bool.not (m.testBit i)) known free supported (parts n) j (by omega)
  simpa only [total] using result

def classify (score : Nat → Nat → Nat → Nat) (accept : Nat → Bool)
    (table : Nat → List (ForwardCapped.Rule width)) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | _, _, _, _, code, 0 => accept code
  | 0, _, _, _, _, _+1 => true
  | left+1, point, prior, banned, code, need+1 =>
    decide (score point (left+1) banned < need+1) ||
      (classify score accept table left (point+1) prior banned code (need+1) &&
        (banned.testBit point ||
          classify score accept table left (point+1) (prior ||| 2^point)
            (ForwardCapped.propagate (prior ||| 2^point) (table point) banned)
            (code + 2^point) need))

theorem classify_split {score : Nat → Nat → Nat → Nat} {accept : Nat → Bool}
    {table : Nat → List (ForwardCapped.Rule width)}
    {left point prior banned code need : Nat}
    (off : classify score accept table left (point+1) prior banned code (need+1) = true)
    (on : classify score accept table left (point+1) (prior ||| 2^point)
      (ForwardCapped.propagate (prior ||| 2^point) (table point) banned)
      (code + 2^point) need = true) :
    classify score accept table (left+1) point prior banned code (need+1) = true := by
  change (decide (score point (left+1) banned < need+1) ||
    (classify score accept table left (point+1) prior banned code (need+1) &&
      (banned.testBit point ||
        classify score accept table left (point+1) (prior ||| 2^point)
          (ForwardCapped.propagate (prior ||| 2^point) (table point) banned)
          (code + 2^point) need))) = true
  rw [off, on]
  simp

theorem classify_blocked {score : Nat → Nat → Nat → Nat} {accept : Nat → Bool}
    {table : Nat → List (ForwardCapped.Rule width)}
    {left point prior banned code need : Nat}
    (blocked : banned.testBit point = true)
    (off : classify score accept table left (point+1) prior banned code (need+1) = true) :
    classify score accept table (left+1) point prior banned code (need+1) = true := by
  change (decide (score point (left+1) banned < need+1) ||
    (classify score accept table left (point+1) prior banned code (need+1) &&
      (banned.testBit point ||
        classify score accept table left (point+1) (prior ||| 2^point)
          (ForwardCapped.propagate (prior ||| 2^point) (table point) banned)
          (code + 2^point) need))) = true
  rw [off, blocked]
  simp

theorem complete {score : Nat → Nat → Nat → Nat} {accept : Nat → Bool}
    {selection : Nat → Bool} {width : Nat}
    (table : Nat → List (ForwardCapped.Rule width)) (free : Free selection width)
    (bounded : ∀ (start length banned : Nat), start+length ≤ width →
      (∀ i, banned.testBit i = true → selection i = false) → count selection start length ≤ score start length banned)
    (remaining start prior banned code need : Nat) (inside : start+remaining ≤ width)
    (past : ∀ point, prior.testBit point = true → selection point = true)
    (empty : ∀ point, banned.testBit point = true → selection point = false)
    (population : need = count selection start remaining)
    (checked : classify score accept table remaining start prior banned code need = true) :
    accept (code + 2^start * mask selection start remaining) = true := by
  induction remaining generalizing start prior banned code need with
  | zero =>
    have noNeed : need = 0 := by simpa only [count] using population
    simpa only [noNeed, classify, mask, Nat.mul_zero, Nat.add_zero] using checked
  | succ remaining ih =>
    cases need with
    | zero =>
      have noMask := ForwardCatalogue.mask_zero_of_count_zero selection start (remaining+1) population.symm
      simpa only [classify, noMask, Nat.mul_zero, Nat.add_zero] using checked
    | succ need =>
      have live : ¬ score start (remaining+1) banned < need+1 := by
        have capacity := bounded start (remaining+1) banned inside empty
        omega
      simp only [classify, live, decide_false, Bool.false_or, Bool.and_eq_true] at checked
      cases chosen : selection start with
      | false =>
        have off := ih (start+1) prior banned code (need+1) (by omega) past empty
          (by simpa [count, chosen] using population) checked.1
        simpa [mask, chosen, Nat.pow_succ, Nat.mul_assoc] using off
      | true =>
        have allowed : banned.testBit start = false := by
          apply Bool.eq_false_iff.mpr
          intro member
          have impossible := empty start member
          rw [chosen] at impossible
          contradiction
        have nextPast : ∀ point, (prior ||| 2^start).testBit point = true →
            selection point = true := by
          intro point member
          rw [Nat.testBit_or, Bool.or_eq_true] at member
          rcases member with previous | added
          · exact past point previous
          · simp only [Nat.testBit_two_pow, decide_eq_true_eq] at added
            have same : point = start := by omega
            simpa only [same] using chosen
        have nextEmpty := ForwardCapped.propagate_sound free nextPast (table start) banned empty
        have nextPopulation : need = count selection (start+1) remaining := by
          simp only [count, chosen, if_true] at population
          omega
        have nextChecked : classify score accept table remaining (start+1) (prior ||| 2^start)
            (ForwardCapped.propagate (prior ||| 2^start) (table start) banned)
            (code + 2^start) need = true := by
          simpa only [allowed, Bool.false_or] using checked.2
        have on := ih (start+1) (prior ||| 2^start)
          (ForwardCapped.propagate (prior ||| 2^start) (table start) banned)
          (code + 2^start) need (by omega) nextPast nextEmpty nextPopulation nextChecked
        simpa [mask, chosen, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using on

theorem root {width population : Nat} {accept : Nat → Bool} {score : Nat → Nat → Nat → Nat}
    (table : Nat → List (ForwardCapped.Rule width)) (bounded : ValidScore width score)
    (checked : classify score accept table width 0 0 0 0 population = true)
    {s : Nat → Bool} (free : Free s width) (size : count s 0 width = population) :
    accept (mask s 0 width) = true := by
  have result := complete table free (bounded s free) width 0 0 0 0 population
    (by omega) (by simp) (by simp) size.symm checked
  simpa only [Nat.pow_zero,Nat.one_mul,Nat.zero_add] using result

private theorem zero_count (j n : Nat) : count (fun _ => false) j n = 0 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [count,ih]

theorem thin (s : Nat → Bool) (j n want : Nat) (enough : want ≤ count s j n) :
    ∃ t : Nat → Bool, count t j n = want ∧ (∀ i, t i = true → s i = true) := by
  induction n generalizing j want with
  | zero =>
    have small : want = 0 := Nat.eq_zero_of_le_zero enough
    exact ⟨fun _ => false,small.symm,by simp⟩
  | succ n ih =>
    cases chosen : s j with
    | false =>
      have remaining : want ≤ count s (j+1) n := by simpa [count,chosen] using enough
      obtain ⟨t,size,sub⟩ := ih (j+1) want remaining
      have off : t j = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact Bool.noConfusion ((sub j on).symm.trans chosen)
      exact ⟨t,by simpa [count,off] using size,sub⟩
    | true =>
      cases want with
      | zero => exact ⟨fun _ => false,zero_count _ _,by simp⟩
      | succ k =>
        have remaining : k ≤ count s (j+1) n := by
          simp only [count,chosen,if_true] at enough
          omega
        obtain ⟨t,size,sub⟩ := ih (j+1) k remaining
        let r := fun i => if i = j then true else t i
        have tail : count r (j+1) n = count t (j+1) n := by
          apply GroupedMask.count_agree
          intro i lower _
          simp only [r,if_neg (show i ≠ j by omega)]
        have head : r j = true := by simp [r]
        refine ⟨r,?_,?_⟩
        · simp only [count,head,if_true,tail,size] <;> omega
        · intro i on
          by_cases eq : i=j
          · simpa only [eq] using chosen
          · exact sub i (by simpa only [r,if_neg eq] using on)

theorem reject {width target banned : Nat} {score : Nat → Nat → Nat → Nat}
    (table : Nat → List (ForwardCapped.Rule width)) (bounded : ValidScore width score)
    (checked : classify score (fun _ => false) table width 0 0 banned 0 target = true)
    {s : Nat → Bool} (free : Free s width) (absent : ∀ i, banned.testBit i = true → s i = false) :
    count s 0 width < target := by
  apply Nat.lt_of_not_ge
  intro enough
  obtain ⟨t,size,sub⟩ := thin s 0 width target enough
  have legal : Free t width := by
    intro a d positive inside h0 h1 h2 h3
    exact free a d positive inside (sub _ h0) (sub _ h1) (sub _ h2) (sub _ h3)
  have empty (i : Nat) (hit : banned.testBit i = true) : t i = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact Bool.noConfusion ((sub i on).symm.trans (absent i hit))
  have impossible := complete table legal (bounded t legal) width 0 0 banned 0 target
    (by omega) (by simp) empty size.symm checked
  exact Bool.noConfusion impossible

end FourTermInterval.AvailabilityCatalogue

import AdjacentBank

namespace Erdos142Interval90.UnitCover
open FourTermInterval FourTermInterval.AffineCover Erdos142Interval90.AdjacentHalves

abbrev domain := List.range' 0 90
def pick (s : Nat → Bool) (m : Nat) : Nat := domain.countP (fun i => s i && m.testBit i)
def pop (m : Nat) : Nat := domain.countP m.testBit

structure Cell where
  bits : Nat
  cap : Nat
  sound : ∀ s : Nat → Bool, Free s 90 → pick s bits ≤ cap

/-- A finite bit mask with its original affine-window interpretation checked once. -/
def fromWindow (r : Window) (bits : Nat) (legal : admissible 90 bounds r = true)
    (same : ∀ i : Fin 90, bits.testBit i.val = (points r).contains i.val) : Cell where
  bits := bits
  cap := r.cap
  sound := by
    intro s free
    apply Nat.le_trans _ (window_bound bounds_sound free r legal)
    unfold pick
    simp only [List.countP_eq_length_filter]
    apply (List.filter_sublist.nodup (List.nodup_range' 1)).length_le_of_subset
    intro i hi
    obtain ⟨inRange,yes⟩ := List.mem_filter.mp hi
    have small : i < 90 := by simpa using inRange
    have geom := same ⟨i,small⟩
    obtain ⟨chosen,inside⟩ := Bool.and_eq_true_iff.mp yes
    rw [geom] at inside
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp inside,chosen⟩

def unions : List Cell → Nat
  | [] => 0
  | r::rs => r.bits ||| unions rs

def multiplicity : List Cell → Nat → Nat
  | [], _ => 0
  | r::rs, i => (if r.bits.testBit i then 1 else 0) + multiplicity rs i

def caps (rs : List Cell) := (rs.map Cell.cap).sum
def credit (rs : List Cell) (yes : Nat) := (rs.map (fun r => pop (r.bits &&& yes))).sum
def outside (rs : List Cell) (yes no : Nat) := (2^90-1) ^^^ (unions rs ||| (yes ||| no))

private theorem mass_add' (xs : List Nat) (f g : Nat → Nat) :
    mass xs (fun i => f i+g i) = mass xs f + mass xs g := by
  induction xs with
  | nil => rfl
  | cons i t ih =>
    change (f i + g i) + mass t (fun j => f j + g j) = (f i + mass t f) + (g i + mass t g)
    rw [ih]
    omega

private theorem mass_le' (xs : List Nat) (f g : Nat → Nat) (h : ∀ i ∈ xs, f i ≤ g i) :
    mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i t ih =>
    exact Nat.add_le_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem mass_ones (xs : List Nat) (s : Nat → Bool) :
    mass xs (fun i => if s i then 1 else 0) = xs.countP s := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (if s a then 1 else 0) + mass xs _ = _
    rw [ih,List.countP_cons]
    omega

private theorem mass_zero' (xs : List Nat) : mass xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simpa [mass] using ih

private theorem physical (rs : List Cell) (s : Nat → Bool) (free : Free s 90) :
    mass domain (fun i => if s i then multiplicity rs i else 0) ≤ caps rs := by
  induction rs with
  | nil => simp [multiplicity,caps,mass_zero']
  | cons r rs ih =>
    have eq : (fun i => if s i then multiplicity (r::rs) i else 0) =
        (fun i => (if s i && r.bits.testBit i then 1 else 0) + (if s i then multiplicity rs i else 0)) := by
      funext i
      cases hs : s i <;> cases hb : r.bits.testBit i <;> simp [multiplicity,hb]
    rw [eq,mass_add',mass_ones]
    exact Nat.add_le_add (r.sound s free) ih

private theorem counted (rs : List Cell) (yes : Nat) :
    mass domain (fun i => if yes.testBit i then multiplicity rs i else 0) = credit rs yes := by
  induction rs with
  | nil => simp [multiplicity,credit,mass_zero']
  | cons r rs ih =>
    have eq : (fun i => if yes.testBit i then multiplicity (r::rs) i else 0) =
        (fun i => (if (r.bits &&& yes).testBit i then 1 else 0) +
          (if yes.testBit i then multiplicity rs i else 0)) := by
      funext i
      cases h : yes.testBit i <;> cases k : r.bits.testBit i <;>
        simp [multiplicity,Nat.testBit_and,h,k]
    rw [eq,mass_add',mass_ones,ih]
    rfl

private theorem union_pos (rs : List Cell) (i : Nat) (h : (unions rs).testBit i = true) :
    1 ≤ multiplicity rs i := by
  induction rs with
  | nil => simp [unions] at h
  | cons r rs ih =>
    rw [unions,Nat.testBit_or,Bool.or_eq_true_iff] at h
    rcases h with a | b
    · simp [multiplicity,a]
    · have tail := ih b
      simp only [multiplicity]
      omega

private theorem counted_range (s : Nat → Bool) (i n : Nat) :
    (List.range' i n).countP s = count s i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [List.range'_succ,List.countP_cons,count,ih,Nat.add_comm]

def Upper (yes no b : Nat) : Prop := ∀ s : Nat → Bool, Free s 90 →
  (∀ i < 90, yes.testBit i = true → s i = true) →
  (∀ i < 90, no.testBit i = true → s i = false) → count s 0 90 ≤ b

theorem leaf (rs : List Cell) {yes no b : Nat}
    (certificate : pop yes + pop (outside rs yes no) + caps rs ≤ b + credit rs yes) :
    Upper yes no b := by
  intro s free chosen banned
  have point (i : Nat) (mem : i ∈ domain) :
      (if s i then 1 else 0) + (if yes.testBit i then multiplicity rs i else 0) ≤
      ((if yes.testBit i then 1 else 0) + (if (outside rs yes no).testBit i then 1 else 0)) +
      (if s i then multiplicity rs i else 0) := by
    have hi : i < 90 := by simpa using mem
    cases h : s i with
    | false =>
      have y : yes.testBit i = false := Bool.eq_false_iff.mpr (fun v => Bool.noConfusion ((chosen i hi v).symm.trans h))
      simp [y]
    | true =>
      cases y : yes.testBit i with
      | true => simp
      | false =>
        cases c : (unions rs).testBit i with
        | true =>
          have hu := union_pos rs i c
          simp only [Bool.false_eq_true,if_false,if_true,Nat.zero_add,Nat.add_zero]
          omega
        | false =>
          have n : no.testBit i = false := Bool.eq_false_iff.mpr (fun v => Bool.noConfusion ((banned i hi v).symm.trans h))
          have unused : (outside rs yes no).testBit i = true := by
            simp only [outside,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one]
            simp [hi,c,y,n]
          simp [unused]
  have total := mass_le' domain _ _ point
  rw [mass_add',mass_add',mass_add',mass_ones,mass_ones,mass_ones,counted_range,counted] at total
  have rows := physical rs s free
  change pop yes + pop (outside rs yes no) + caps rs ≤ b + credit rs yes at certificate
  change count s 0 90 + credit rs yes ≤ pop yes + pop (outside rs yes no) +
    mass domain (fun i => if s i then multiplicity rs i else 0) at total
  omega

theorem impossible (r : Cell) {yes no b : Nat} (reject : r.cap < pop (r.bits &&& yes)) :
    Upper yes no b := by
  intro s free chosen _
  have point (i : Nat) (mem : i ∈ domain) :
      (if (r.bits &&& yes).testBit i then 1 else 0) ≤ (if s i && r.bits.testBit i then 1 else 0) := by
    by_cases h : (r.bits &&& yes).testBit i = true
    · rw [Nat.testBit_and,Bool.and_eq_true_iff] at h
      have both := h
      have inside : i < 90 := by simpa using mem
      have on := chosen i inside both.2
      simp [Nat.testBit_and,on,both.1,both.2]
    · simp [h]
  have bound := mass_le' domain _ _ point
  rw [mass_ones,mass_ones] at bound
  have capacity := r.sound s free
  change pop (r.bits &&& yes) ≤ pick s r.bits at bound
  omega

theorem split {yes no b i : Nat} (on : Upper (yes ||| 2^i) no b)
    (off : Upper yes (no ||| 2^i) b) : Upper yes no b := by
  intro s free chosen banned
  have lift (x : Nat) (v : Bool) (current : s i = v)
      (old : ∀ j < 90, x.testBit j = true → s j = v) :
      ∀ j < 90, (x ||| 2^i).testBit j = true → s j = v := by
    intro j hj live
    rw [Nat.testBit_or,Bool.or_eq_true_iff] at live
    rcases live with existing | exactSite
    · exact old j hj existing
    · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at exactSite
      have eq : j = i := by omega
      simpa only [eq] using current
  cases h : s i with
  | true => exact on s free (lift yes true h chosen) banned
  | false => exact off s free chosen (lift no false h banned)

def initial (m : Nat) := m &&& (2^45-1)
def absent (m : Nat) := (2^45-1) ^^^ initial m

theorem prefix_case {m b : Nat} (cert : Upper (initial m) (absent m) b)
    {s : Nat → Bool} (free : Free s 90) (hm : FourTermInterval.Extrema.mask s 0 45 = m) :
    count s 0 90 ≤ b := by
  have same (i : Nat) (h : i < 45) : m.testBit i = s i := by
    rw [←hm]
    simpa only [Nat.zero_add] using FourTermInterval.Extrema.mask_testBit s 0 45 i h
  apply cert s free
  · intro i _ h
    simp only [initial,Nat.testBit_and,Bool.and_eq_true_iff,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq] at h
    exact (same i h.2).symm.trans h.1
  · intro i _ h
    by_cases hi : i < 45
    · cases selected : m.testBit i with
      | false => exact (same i hi).symm.trans selected
      | true =>
        simp only [absent,initial,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_sub_one] at h
        simp [hi,selected] at h
    · simp only [absent,initial,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_sub_one] at h
      simp [hi] at h

#print axioms fromWindow
#print axioms leaf
#print axioms impossible
#print axioms split
#print axioms prefix_case
end Erdos142Interval90.UnitCover

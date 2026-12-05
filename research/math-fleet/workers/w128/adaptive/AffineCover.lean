import IntervalSearch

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
      cases e : s i <;> by_cases f : i ∈ points r <;> simp [coefficient, e, f]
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

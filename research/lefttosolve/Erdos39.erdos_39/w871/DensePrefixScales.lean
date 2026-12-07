prelude
import DensePrefixBound
import DensePrefixPowers
import PeakDips
import Init.Data.List.Range
import Init.Data.List.Pairwise

namespace Erdos39.DensePrefixScales
open PeakPrefix PeakDips

private theorem sorted_range (a n : Nat) : (List.range' a n).Pairwise (·<·) := by
  induction n generalizing a with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range'_succ,List.pairwise_cons]
    refine ⟨?_,ih _⟩
    intro y hy
    obtain ⟨i,_,he⟩ := List.mem_range'.mp hy
    omega

private theorem take_length (xs : List Nat) (n : Nat) (h : n≤xs.length) :
    (xs.take n).length=n := by
  induction xs generalizing n with
  | nil => have eq : n=0 := Nat.eq_zero_of_le_zero h; subst n; rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg Nat.succ (ih n (Nat.le_of_succ_le_succ h))

/-- A translated interval of t⁴ integers contains at least t²−t distinct
old marks. Their listing need not be ordered. -/
def DenseAt (A : Nat → Prop) (t : Nat) : Prop :=
  ∃ (B : Nat) (old : List Nat), old.Nodup ∧ t^2-t≤old.length ∧
    ∀ x∈old, A x ∧ B≤x ∧ x<B+t^4

/-- One near-maximal old configuration limits every translated interval of
diameter t⁵ in the complete ambient Sidon set. -/
theorem interval_count {A : Nat → Prop} (sidon : Sidon A) {t : Nat}
    (ht : 2≤t) (dense : DenseAt A t) (L : Nat) (xs : List Nat)
    (sorted : xs.Pairwise (·<·)) (members : ∀ x∈xs, A x)
    (band : ∀ x∈xs, L≤x ∧ x≤L+t^5) : xs.length≤11*t^2 := by
  obtain ⟨B,old,hd,hs,located⟩ := dense
  let past := old.take (t^2-t)
  have length : past.length=t^2-t := take_length old _ hs
  have subset : past ⊆ old := (List.take_sublist _ _).subset
  have tr := DensePrefixBound.interval_bound (ruler_of_sums sidon) past xs B (t^4) L (t^5) (t^3)
    (Nat.pow_pos (by omega)) (List.Nodup.sublist (List.take_sublist _ _) hd)
    (fun x h => (located x (subset h)).1) (fun x h => (located x (subset h)).2)
    sorted members band
  apply DensePrefixPowers.bound ht
  simpa only [length] using tr

/-- Count the entire Sidon set through the indicated cutoff, inclusively. -/
theorem initial_count {A : Nat → Prop} (sidon : Sidon A) {t : Nat}
    (ht : 2≤t) (dense : DenseAt A t) :
    (prefixList A (t^5+1)).length ≤ 11*t^2 := by
  classical
  apply interval_count sidon ht dense 0
  · exact List.Pairwise.sublist List.filter_sublist (sorted_range 0 _)
  · exact fun _ hx => (mem_prefix.mp hx).1
  · intro x hx
    have := (mem_prefix.mp hx).2
    omega

/-- Arbitrarily large near-maximal old configurations force arbitrarily
large cutoffs X with A(X)⁵ ≤ 11⁵ X². -/
theorem arbitrarily_sparse {A : Nat → Prop} (sidon : Sidon A)
    (often : ∀ T : Nat, ∃ t>T, DenseAt A t) :
    ∀ T : Nat, ∃ X>T, (prefixList A (X+1)).length^5 ≤ 11^5*X^2 := by
  intro T
  obtain ⟨t,above,dense⟩ := often (T+2)
  have ht : 2≤t := by omega
  have ht5 : t≤t^5 := by
    calc
      t = t^1 := (Nat.pow_one _).symm
      _ ≤ t^5 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨t^5,by omega,?_⟩
  have bound := Nat.pow_le_pow_left (initial_count sidon ht dense) 5
  simpa only [Nat.mul_pow,←Nat.pow_mul] using bound

/-- Such a set fails every eventual lower bound at exponent 4/9. The
integer multiplier absorbs any fixed positive constant in a proposed bound. -/
theorem below_four_ninths {A : Nat → Prop} (sidon : Sidon A)
    (often : ∀ T : Nat, ∃ t>T, DenseAt A t) (C T : Nat) :
    ∃ X>T, C*(prefixList A (X+1)).length^9 < X^4 := by
  obtain ⟨t,above,dense⟩ := often (T+C*11^9+2)
  have ht : 2≤t := by omega
  have pw (n : Nat) (hn : 1≤n) : t≤t^n := by
    calc
      t = t^1 := (Nat.pow_one _).symm
      _ ≤ t^n := Nat.pow_le_pow_right (by omega) hn
  have ts := pw 5 (by decide)
  have c : C*11^9 < t^2 := Nat.lt_of_lt_of_le (by omega) (pw 2 (by decide))
  refine ⟨t^5,by omega,?_⟩
  calc
    _ ≤ C*((11*t^2)^9) := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (initial_count sidon ht dense) 9)
    _ = (C*11^9)*(t^18) := by rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc]
    _ < t^2*t^18 := Nat.mul_lt_mul_of_pos_right c (Nat.pow_pos (by omega))
    _ = (t^5)^4 := by rw [←Nat.pow_add,←Nat.pow_mul]

end Erdos39.DensePrefixScales

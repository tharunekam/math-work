module
prelude
public import Init

@[expose] public section
namespace Erdos41.MinimalGeometricShift

/-- Smallest accepted index, or the upper limit when none is accepted. -/
def first (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => let k := first test n
           if test k then k else n+1

theorem first_le (test : Nat → Bool) (n : Nat) : first test n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [first]
    split <;> omega

private theorem failed (test : Nat → Bool) (n : Nat) (h : test (first test n)=false) :
    first test n=n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [first] at h ⊢
    split <;> simp_all

theorem accepts (test : Nat → Bool) (n : Nat) (h : test n=true) :
    test (first test n)=true := by
  cases value : test (first test n) with
  | true => rfl
  | false => rw [failed test n value] at value; simp_all

theorem before (test : Nat → Bool) (n i : Nat) (hi : i<first test n) : test i=false := by
  induction n generalizing i with
  | zero => simp [first] at hi
  | succ n ih =>
    cases value : test (first test n) with
    | true =>
      simp only [first,value,if_true] at hi
      exact ih i hi
    | false =>
      have eq := failed test n value
      simp [first,value] at hi
      rcases Nat.lt_or_ge i n with small|large
      · exact ih i (by simpa only [eq] using small)
      · have equal : i=n := by omega
        simpa only [eq,equal] using value

/-- First two terms of the integral binomial expansion. -/
theorem bernoulli (b n : Nat) : b^(n+1)+(n+1)*b^n≤(b+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have multiplied := Nat.mul_le_mul_right (b+1) ih
    rw [Nat.pow_succ (b+1) (n+1)]
    apply Nat.le_trans _ multiplied
    simp only [Nat.pow_succ,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    grind

def safe (b d s : Nat) : Prop :=
  b^(12*s)*((b+1)^(12*d)+b^(12*d))≤(b+1)^(12*(s+d))

instance (b d s : Nat) : Decidable (safe b d s) := inferInstanceAs (Decidable (_≤_))

theorem terminal (b d : Nat) : safe b d (b+1) := by
  have double : 2*b^(b+1)≤(b+1)^(b+1) := by
    apply Nat.le_trans _ (bernoulli b b)
    rw [Nat.pow_succ]
    grind
  have stretch : b^(11*(b+1))≤(b+1)^(11*(b+1)) :=
    Nat.pow_le_pow_left (Nat.le_succ b) _
  have twice : 2*b^(12*(b+1))≤(b+1)^(12*(b+1)) := by
    have parts : 12*(b+1)=(b+1)+11*(b+1) := by omega
    calc
      2*b^(12*(b+1)) = (2*b^(b+1))*b^(11*(b+1)) := by
        rw [parts,Nat.pow_add b (b+1) (11*(b+1)),Nat.mul_assoc]
      _ ≤ (b+1)^(b+1)*(b+1)^(11*(b+1)) := Nat.mul_le_mul double stretch
      _ = (b+1)^(12*(b+1)) := by
        rw [parts,Nat.pow_add (b+1) (b+1) (11*(b+1))]
  have base : b^(12*d)≤(b+1)^(12*d) := Nat.pow_le_pow_left (Nat.le_succ b) (12*d)
  have sum : (b+1)^(12*d)+b^(12*d)≤2*(b+1)^(12*d) := by omega
  unfold safe
  calc
    _ ≤ b^(12*(b+1))*(2*(b+1)^(12*d)) := Nat.mul_le_mul_left _ sum
    _ = (2*b^(12*(b+1)))*(b+1)^(12*d) := by ac_rfl
    _ ≤ (b+1)^(12*(b+1))*(b+1)^(12*d) := Nat.mul_le_mul_right _ twice
    _ = (b+1)^(12*(b+1+d)) := by rw [Nat.mul_add 12 (b+1) d,Nat.pow_add]

def shift (b d : Nat) := first (fun s => decide (safe b d s)) (b+1)

theorem valid (b d : Nat) : safe b d (shift b d) := by
  unfold shift
  exact of_decide_eq_true (accepts (fun s => decide (safe b d s)) (b+1)
    (decide_eq_true (terminal b d)))

theorem bounded (b d : Nat) : shift b d≤b+1 := first_le _ _

theorem previous (b d s : Nat) (h : s<shift b d) : ¬safe b d s := by
  have z := before (fun k => decide (safe b d k)) (b+1) s h
  intro yes
  simp [yes] at z

end Erdos41.MinimalGeometricShift
#print axioms Erdos41.MinimalGeometricShift.valid
#print axioms Erdos41.MinimalGeometricShift.bounded
#print axioms Erdos41.MinimalGeometricShift.previous

module
prelude
public import PrefixShell
public import ShiftDigits
@[expose] public section
namespace SunA154258.ConsecutiveShifts.PrefixFibonacci
open SunA154258.HardRectangle SunA154258.QuartetCore SunA154258.ConsecutiveShifts.PrefixShell

def lin (i : Nat) := fastFib (i+2)
def sqr (i : Nat) := lin i * lin i

private theorem mono_from_steps {f : Nat → Nat} (step : ∀ i, f i ≤ f (i+1)) (i j : Nat)
    (h : i ≤ j) : f i ≤ f j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (step _)

theorem fib_mono (i j : Nat) (le : i ≤ j) : fastFib i ≤ fastFib j := by
  apply mono_from_steps _ i j le
  intro n
  cases n with
  | zero => decide
  | succ n =>
    change fastFib (n+1) ≤ fastFib (n+2)
    rw [fstep]
    omega

theorem lin_mono (i j : Nat) (le : i ≤ j) : lin i ≤ lin j := fib_mono _ _ (by omega)
theorem sqr_mono (i j : Nat) (le : i ≤ j) : sqr i ≤ sqr j :=
  Nat.mul_le_mul (lin_mono i j le) (lin_mono i j le)

private theorem convex_from_steps {f d : Nat → Nat} (one : f 0 = 1)
    (step : ∀ i, f (i+1) = f i+d i) (mono : ∀ i j, i ≤ j → d i ≤ d j) (i k : Nat) :
    f i+f k ≤ f (i+k)+1 := by
  induction k with
  | zero => simp [one]
  | succ k ih =>
    have a := step k
    have b := step (i+k)
    have c := mono k (i+k) (by omega)
    change f i + f (k+1) ≤ f ((i+k)+1)+1
    omega

theorem lin_step (i : Nat) : lin (i+1) = lin i+fastFib (i+1) := by
  have h := fstep (i+1)
  change fastFib (i+3) = fastFib (i+1) + fastFib (i+2) at h
  change fastFib (i+3) = fastFib (i+2) + fastFib (i+1)
  omega

theorem lin_convex (i k : Nat) : lin i+lin k ≤ lin (i+k)+1 := by
  apply convex_from_steps (d := fun i => fastFib (i+1)) (by decide) lin_step
  exact fun x y h => fib_mono _ _ (by omega)

theorem sqr_step (i : Nat) : sqr (i+1) = sqr i + fastFib (i+1)*(lin i+lin (i+1)) := by
  unfold sqr
  rw [lin_step]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm (lin i) (fastFib (i+1))]
  omega

theorem sqr_convex (i k : Nat) : sqr i+sqr k ≤ sqr (i+k)+1 := by
  apply convex_from_steps (d := fun j => fastFib (j+1)*(lin j+lin (j+1))) (by decide) sqr_step
  intro a b h
  exact Nat.mul_le_mul (fib_mono _ _ (by omega))
    (Nat.add_le_add (lin_mono a b h) (lin_mono _ _ (by omega)))

theorem three_growth (i : Nat) : 4*lin i ≤ lin (i+3) := by
  have p := fib_mono i (i+1) (by omega)
  have a := fstep i
  have b := fstep (i+1)
  have c := fstep (i+2)
  have d := fstep (i+3)
  change fastFib (i+3) = fastFib (i+1)+fastFib (i+2) at b
  change fastFib (i+4) = fastFib (i+2)+fastFib (i+3) at c
  change fastFib (i+5) = fastFib (i+3)+fastFib (i+4) at d
  change 4*fastFib (i+2) ≤ fastFib (i+5)
  omega

theorem square_growth (i : Nat) : 4*sqr i ≤ sqr (i+2) := by
  have h := lin_mono i (i+1) (by omega)
  have p : 2*lin i ≤ lin (i+2) := by
    have q := fstep (i+2)
    change lin (i+2) = lin i + lin (i+1) at q
    omega
  have hh := Nat.mul_le_mul p p
  change 4*(lin i*lin i) ≤ lin (i+2)*lin (i+2)
  calc
    _ = (2*lin i)*(2*lin i) := by
      rw [Nat.mul_assoc 2 (lin i), ← Nat.mul_assoc (lin i) 2,
        Nat.mul_comm (lin i) 2, Nat.mul_assoc 2 (lin i), ← Nat.mul_assoc 2 2]
    _ ≤ _ := hh

theorem fibonacci_shell (y h b t : Nat) (far : h ≤ y) (lb : h < lin b) (lt : h < sqr t)
    (xs : List Nat) (nd : xs.Nodup)
    (hit : ∀ x ∈ xs, y ≤ x ∧ x < y+h ∧ ∃ i j, x=lin i+sqr j) :
    xs.length ≤ 3*t+2*b :=
  shell lin_mono sqr_mono lin_convex sqr_convex 3 2 b t y h three_growth square_growth lb lt far xs nd hit

#print axioms fibonacci_shell
end SunA154258.ConsecutiveShifts.PrefixFibonacci

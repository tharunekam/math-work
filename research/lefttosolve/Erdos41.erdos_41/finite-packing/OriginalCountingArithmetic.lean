module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.OfNat
public import Init.Grind
public import Init.Omega

@[expose] public section
namespace Erdos41.OriginalCountingArithmetic

/-- Lowering a violating integer site by one gives a cofinal threshold for the
zero-based counting function, with the same numerator and denominator. -/
theorem preceding (j q p x c : Nat) (pj : 0<p) (qj : q≤j)
    (high : p*(j+1)^3<q*x) (count : c≤j) : p*c^3<q*(x-1) := by
  have px : 0<x := by
    cases x with
    | zero => simp at high
    | succ => exact Nat.zero_lt_succ _
  have sq : j^3+j≤(j+1)^3 := by
    have form : (j+1)^3 = j^3 + 3*j^2 + 3*j + 1 := by grind only
    omega
  have small : j^3+q ≤ (j+1)^3 := by omega
  have reserve := Nat.mul_le_mul_left p small
  rw [Nat.mul_add] at reserve
  have pq : q ≤ p*q := by
    have h := Nat.mul_le_mul_right q (by omega : 1≤p)
    simpa only [Nat.one_mul] using h
  have shift : q*x = q*(x-1)+q := by
    calc
      q*x = q*((x-1)+1) := congrArg _ (by omega)
      _ = q*(x-1)+q := by rw [Nat.mul_add, Nat.mul_one]
  have cmp := Nat.mul_le_mul_left p (Nat.pow_le_pow_left count 3)
  omega

/-- A cofinal collection of strict rank prices gives cofinal strict
physical count prices at the immediately preceding integers. -/
theorem counts (f count : Nat → Nat) (p q : Nat) (positive : 0<p)
    (grow : ∀j,j≤f j) (atLast : ∀j,0<f j → count (f j-1)≤j)
    (prices : ∀k,∃j,k<j ∧ p*(j+1)^3<q*f j) (k : Nat) :
    ∃N,k≤N ∧ p*(count N)^3<q*N := by
  obtain ⟨j,far,test⟩ := prices (k+q+1)
  have height := grow j
  exact ⟨f j-1,by omega,preceding j q p (f j) (count (f j-1)) positive
    (by omega) test (atLast j (by omega))⟩

/-- An arbitrarily large coefficient somewhere supplies every fixed
coefficient at arbitrarily late ranks of an increasing row. -/
theorem cofinal_rank (a : Nat → Nat) (inc : ∀i j,i<j → a i<a j)
    (unbounded : ∀D,∃j,D*(j+1)^3<a j) (p n : Nat) :
    ∃j,n<j ∧ p*(j+1)^3<a j := by
  obtain ⟨j,high⟩ := unbounded (p+a n)
  have fact : 1≤(j+1)^3 := by
    have h := Nat.pow_pos (by omega : 0<j+1) (n:=3)
    omega
  have base := Nat.mul_le_mul_left (p+a n) fact
  rw [Nat.mul_one] at base
  have later : n<j := by
    cases Nat.lt_or_ge j n with
    | inl h => have step := inc j n h; omega
    | inr h =>
      cases Nat.lt_or_ge n j with
      | inl h => exact h
      | inr h =>
        have eq : j=n := by omega
        rw [eq] at base high
        omega
  exact ⟨j,later,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) high⟩

/-- A cubic bound on the enumeration, after discarding a possible
initial zero, supplies a uniform linear bound on its cube root. -/
theorem shifted_upper (D j x : Nat) (positive : 0<j) (bound : x≤D*(j+2)^3) :
    x≤(3*(D+1)*j)^3 := by
  have order : j+2≤3*j := by omega
  have term := Nat.pow_le_pow_left order 3
  have factor : D≤(D+1)^3 := by
    have expand : (D+1)^3 = D^3+3*D^2+3*D+1 := by grind only
    omega
  have h := Nat.mul_le_mul factor term
  have expansion : (D+1)^3*(3*j)^3=(3*(D+1)*j)^3 := by grind only
  rw [expansion] at h
  exact Nat.le_trans bound h

/-- The displacement alone yields a square of possible shifts and lengths. -/
theorem physical_width (j m : Nat) (ordered : m≤j) :
    8*(j+m/2)^3 + 37*m^3 ≤ 8*(j+m)^3 := by
  have half : 8*(j+m/2)^3 ≤ (2*j+m)^3 := calc
    8*(j+m/2)^3 = (2*(j+m/2))^3 := by grind only
    _ ≤ (2*j+m)^3 := Nat.pow_le_pow_left (by omega) 3
  have split : ∃d : Nat, j=m+d := ⟨j-m,by omega⟩
  obtain ⟨d,rfl⟩ := split
  have expand : (2*(m+d)+m)^3 + 37*m^3 + 42*m^2*d + 12*m*d^2 =
      8*(m+d+m)^3 := by grind only
  omega

/-- Exact loss allowed when an arbitrary test occupies only part of a
physical rank window. The constants are on the integer numerator scale. -/
theorem subset_fraction (j m c s : Nat) (hi : j+m≤3993*m) (below : c<j)
    (fraction : 7985^3*(j+m)^3≤7986^3*s) :
    (7985*c)^3<7984^3*s := by
  have ratio : 3993*c<3992*(j+m) := by omega
  have cube := Nat.pow_lt_pow_left ratio (by decide : 3 ≠ (0:Nat))
  rw [Nat.mul_pow,Nat.mul_pow] at cube
  rw [Nat.mul_pow]
  change 63664587657*c^3 < 63616767488*(j+m)^3 at cube
  change 509125396625*(j+m)^3 ≤ 509316701256*s at fraction
  change 509125396625*c^3 < 508934139904*s
  omega

end Erdos41.OriginalCountingArithmetic
#print axioms Erdos41.OriginalCountingArithmetic.preceding
#print axioms Erdos41.OriginalCountingArithmetic.counts
#print axioms Erdos41.OriginalCountingArithmetic.cofinal_rank
#print axioms Erdos41.OriginalCountingArithmetic.shifted_upper
#print axioms Erdos41.OriginalCountingArithmetic.physical_width
#print axioms Erdos41.OriginalCountingArithmetic.subset_fraction

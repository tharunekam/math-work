module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Int
public import Init.Data.Int.Order
public import Init.RCases

@[expose] public section
namespace Erdos41.CriticalHistogramMesh

def curvature (L v : Int) : Int := (v - 6*L)*(v - 6*L - 6)

/-- An exceptional bin can contribute at worst minus nine to the lattice curvature. -/
theorem point (L v : Int) : -9 ≤ curvature L v := by
  have h : 0 ≤ (v-6*L-3)*(v-6*L-3) := by
    cases Int.le_total 0 (v-6*L-3) with
    | inl he => exact Int.mul_nonneg he he
    | inr he => exact Int.mul_nonneg_of_nonpos_of_nonpos he he
  have eq : curvature L v + 9 = (v-6*L-3)*(v-6*L-3) := by
    unfold curvature
    grind only
  omega

/-- In every bin whose mass is a multiple of six the curvature is nonnegative. -/
theorem regular (L z : Int) : 0 ≤ curvature L (6*z) := by
  have h : 0 ≤ (z-L)*(z-L-1) := by
    cases Int.le_total z L with
    | inl hz => exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    | inr hz =>
      cases Decidable.em (z = L) with
      | inl he => simp [he]
      | inr he => exact Int.mul_nonneg (by omega) (by omega)
  have eq : curvature L (6*z) = 36*((z-L)*(z-L-1)) := by
    unfold curvature
    grind only
  rw [eq]
  omega

def curvatureSum (L : Int) : List Int → Int
  | [] => 0
  | v::vs => curvature L v + curvatureSum L vs

def exceptional : List Int → Nat
  | [] => 0
  | v::vs => (if v % 6 = 0 then 0 else 1) + exceptional vs

/-- Exact list summation, with nine units charged for each nonregular bin. -/
theorem total (L : Int) (vs : List Int) :
    -(9*(exceptional vs:Int)) ≤ curvatureSum L vs := by
  induction vs with
  | nil => simp [exceptional, curvatureSum]
  | cons x xs ih =>
    simp only [curvatureSum, exceptional, Int.natCast_add]
    cases Decidable.em (x % 6 = 0) with
    | inl h =>
      have hx : x = 6*(x/6) := by omega
      have pos : 0 ≤ curvature L x := hx ▸ regular L (x/6)
      rw [if_pos h]; omega
    | inr h =>
      have floor := point L x
      rw [if_neg h]; omega

def mass : List Int → Int
  | [] => 0
  | v::vs => v + mass vs

def energy (q M : Int) : List Int → Int
  | [] => 0
  | v::vs => (q*v-M)*(q*v-M) + energy q M vs

private theorem expansion (vs : List Int) (q M L : Int) :
    energy q M vs = q*q*curvatureSum L vs + (q*q*(12*L+6)-2*q*M)*mass vs +
      (M*M-q*q*(36*L*L+36*L))*(vs.length:Int) := by
  induction vs with
  | nil => simp [energy, mass, curvatureSum]
  | cons v vs ih =>
    simp only [energy, mass, curvatureSum, List.length_cons, Int.natCast_add, Int.natCast_one]
    rw [ih]
    unfold curvature
    grind only

/-- Squared discrepancies at rational mean M/q, in an integer normalization.
Only bins whose ordered mass is not divisible by six receive the correction. -/
theorem variance (vs : List Int) (q M L : Int) (size : (vs.length:Int) = q)
    (sum : mass vs = M) :
    q*(M-6*q*L)*(6*q-(M-6*q*L)) ≤
      energy q M vs + 9*q*q*(exceptional vs:Int) := by
  have bound := total L vs
  have sq : 0 ≤ q*q := by
    cases Int.le_total 0 q with
    | inl h => exact Int.mul_nonneg h h
    | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have h : 0 ≤ (q*q)*(curvatureSum L vs+9*(exceptional vs:Int)) :=
    Int.mul_nonneg sq (by omega)
  have eq : energy q M vs + 9*q*q*(exceptional vs:Int) =
      q*(M-6*q*L)*(6*q-(M-6*q*L)) +
      (q*q)*(curvatureSum L vs+9*(exceptional vs:Int)) := by
    rw [expansion vs q M L, size, sum]
    grind only
  rw [eq]
  omega

end Erdos41.CriticalHistogramMesh

#print axioms Erdos41.CriticalHistogramMesh.point
#print axioms Erdos41.CriticalHistogramMesh.regular
#print axioms Erdos41.CriticalHistogramMesh.total
#print axioms Erdos41.CriticalHistogramMesh.variance

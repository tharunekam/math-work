import H1Bridge
import Transport
import RayPolicyKernel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace VegaRayPolicies.GraphCounts
open W113Vega13
noncomputable section

abbrev V := Fin 13

/-- The original finite graph contributes each edge once, with its smaller vertex first. -/
def tag (i j : V) : Nat := if i<j ∧ FlatVega.graph i j then 1 else 0

def upperNat (x y : V → Nat) := ∑ i, ∑ j, tag i j * x i * y j

def upperReal (x y : V → ℝ) := ∑ i, ∑ j, (tag i j : ℝ) * x i * y j

def point (p i : V) : Nat := if i=p then 1 else 0

def units (a : ℝ) (x : V → Nat) (i : V) : ℝ := a*(x i : ℝ)

def raw (h l : V → Nat) (p : V) (a b r : ℝ) : V → ℝ :=
  units a h + units b l + units r (point p)

def half (h l : V → Nat) (p : V) (a b r : ℝ) (i : V) : ℝ :=
  raw h l p a b r i / 130

def statistics (h l : V → Nat) (p : V) : Counts :=
  ⟨∑ i,h i, ∑ i,l i, upperNat h h, upperNat h l + upperNat l h, upperNat l l,
   upperNat (point p) h + upperNat h (point p), upperNat (point p) l + upperNat l (point p)⟩

def countEnergy (s : Counts) (a b r : ℝ) : ℝ :=
  (s.ii : ℝ)*a^2 + (s.io : ℝ)*a*b + (s.oo : ℝ)*b^2 +
  (s.pivotI : ℝ)*r*a + (s.pivotO : ℝ)*r*b

private theorem symmetric : ∀ i j : V, FlatVega.graph i j → FlatVega.graph j i := by decide +kernel
private theorem irreflexive : ∀ i : V, ¬FlatVega.graph i i := by decide +kernel

theorem form_is_twice_upper (x : V → ℝ) :
    VegaTransport.form FlatVega.graph x x = 2*upperReal x x := by
  let u := fun i j : V => (tag i j : ℝ)*x i*x j
  have split (i j : V) :
      (if FlatVega.graph i j then x i*x j else 0) = u i j + u j i := by
    rcases lt_trichotomy i j with lt | eq | gt
    · by_cases h : FlatVega.graph i j <;> simp [u,tag,lt,not_lt.mpr lt.le,h]
    · subst j
      simp [u,tag,irreflexive i]
    · by_cases h : FlatVega.graph i j
      · simp [u,tag,gt,not_lt.mpr gt.le,h,symmetric i j h,mul_comm]
      · have hn : ¬FlatVega.graph j i := fun v => h (symmetric j i v)
        simp [u,tag,gt,not_lt.mpr gt.le,h,hn]
  have flip : (∑ i,∑ j,u j i) = ∑ i,∑ j,u i j := Finset.sum_comm
  unfold VegaTransport.form
  simp_rw [split]
  simp only [Finset.sum_add_distrib]
  rw [flip]
  change upperReal x x + upperReal x x = 2*upperReal x x
  ring

private theorem add_first (x y z : V → ℝ) :
    upperReal (x+y) z = upperReal x z + upperReal y z := by
  simp only [upperReal,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

private theorem add_second (x y z : V → ℝ) :
    upperReal x (y+z) = upperReal x y + upperReal x z := by
  simp only [upperReal,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem upper_units (a b : ℝ) (x y : V → Nat) :
    upperReal (units a x) (units b y) = (a*b)*(upperNat x y : ℝ) := by
  unfold upperReal upperNat
  simp only [Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold units
  ring

private theorem upper_point (p : V) : upperNat (point p) (point p) = 0 := by
  unfold upperNat
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi : i=p <;> by_cases hj : j=p <;> simp [point,tag,hi,hj]

private theorem upper_div (x : V → ℝ) :
    upperReal (fun i => x i/130) (fun i => x i/130) = upperReal x x /16900 := by
  unfold upperReal
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem full_mass (h l : V → Nat) (p : V) (a b : ℝ) :
    (∑ i, (units a h i + units b l i)) =
      (statistics h l p).inside*a + (statistics h l p).outside*b := by
  simp only [statistics,units,Nat.cast_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

/-- The five edge counts and two masses describe the physical selector's exact
unordered energy. The theorem permits arbitrary indicator vectors, including
zero capacity on full vertices or at the pivot. -/
theorem original_half_energy (h l : V → Nat) (p : V) (a b r : ℝ) :
    VegaTransport.form FlatVega.graph (half h l p a b r) (half h l p a b r) / 2 =
      countEnergy (statistics h l p) a b r / 16900 := by
  have val : upperReal (raw h l p a b r) (raw h l p a b r) =
      countEnergy (statistics h l p) a b r := by
    simp only [raw,add_first,add_second,upper_units,statistics,countEnergy,
      upper_point,Nat.cast_zero,Nat.cast_add,mul_zero]
    ring
  rw [form_is_twice_upper]
  unfold half
  rw [upper_div,val]
  ring

end
end VegaRayPolicies.GraphCounts
#print axioms VegaRayPolicies.GraphCounts.form_is_twice_upper
#print axioms VegaRayPolicies.GraphCounts.full_mass
#print axioms VegaRayPolicies.GraphCounts.original_half_energy

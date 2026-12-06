import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos132.RankOneGramTransfer

abbrev V := ℤ × ℤ

def det (x y : V) : ℤ := x.1*y.2-x.2*y.1

def T (x y z : V) : V := (det (x-y) z,det (x+y) z)

def sq (z : V) : ℤ := z.1^2+z.2^2

/-- Coefficients of the difference of two binary quadratic evaluations. -/
def D (a b : V) : Fin 3 → ℤ :=
  ![a.1^2-b.1^2, a.1*a.2-b.1*b.2, a.2^2-b.2^2]

/-- The integer linear map whose rows are the two determinant functionals. -/
def linear (x y : V) : V →ₗ[ℤ] V where
  toFun := T x y
  map_add' a b := by
    apply Prod.ext <;> simp [T,det] <;> ring
  map_smul' k a := by
    apply Prod.ext <;> simp [T,det,smul_eq_mul,zsmul_eq_mul] <;> ring

private def adj (x y z : V) : V :=
  ((x.1+y.1)*z.1-(x.1-y.1)*z.2, (x.2+y.2)*z.1-(x.2-y.2)*z.2)

private theorem adj_T (x y z : V) : adj x y (T x y z) =
    ((2*det x y)*z.1,(2*det x y)*z.2) := by
  apply Prod.ext <;> simp [adj,T,det] <;> ring

theorem T_injective (x y : V) (hne : det x y ≠ 0) : Function.Injective (T x y) := by
  intro a b equal
  have h := congrArg (adj x y) equal
  rw [adj_T,adj_T] at h
  have nonzero : 2*det x y ≠ 0 := mul_ne_zero (by decide) hne
  exact Prod.ext (mul_left_cancel₀ nonzero (congrArg Prod.fst h))
    (mul_left_cancel₀ nonzero (congrArg Prod.snd h))

/-- On x and y the first coordinate agrees and the second changes sign. -/
theorem anchors (x y : V) :
    T x y x = (det x y,-det x y) ∧ T x y y = (det x y,det x y) := by
  constructor <;> apply Prod.ext <;> simp [T,det] <;> ring

theorem anchor_eq (x y : V) : sq (T x y x) = sq (T x y y) := by
  rcases anchors x y with ⟨hx,hy⟩
  rw [hx,hy]
  simp [sq] <;> ring

/-- A single squared determinant is linear in the difference triple. -/
theorem det_difference (z a b : V) :
    (det z a)^2-(det z b)^2 =
      z.2^2 * D a b 0 + (-2*z.1*z.2) * D a b 1 + z.1^2 * D a b 2 := by
  simp [det,D]
  ring

private theorem det_transfer (z x y a b : V) (c : ℚ)
    (h : ∀ i, (D a b i : ℚ) = c * (D x y i : ℚ))
    (anchor : (det z x)^2 = (det z y)^2) :
    (det z a)^2 = (det z b)^2 := by
  have scale : (((det z a)^2-(det z b)^2 : ℤ) : ℚ) =
      c * (((det z x)^2-(det z y)^2 : ℤ) : ℚ) := by
    rw [det_difference z a b,det_difference z x y]
    simp only [Int.cast_add,Int.cast_mul]
    rw [h 0,h 1,h 2]
    ring
  rw [anchor,sub_self,Int.cast_zero,mul_zero] at scale
  have zero : (det z a)^2-(det z b)^2 = 0 := by exact_mod_cast scale
  exact sub_eq_zero.mp zero

/-- The two squared projected coordinates agree separately for every
rational multiple of the anchor difference triple. -/
theorem components_of_proportional (x y a b : V) (c : ℚ)
    (h : ∀ i, (D a b i : ℚ) = c * (D x y i : ℚ)) :
    (T x y a).1^2 = (T x y b).1^2 ∧ (T x y a).2^2 = (T x y b).2^2 := by
  have fixed : (T x y x).1^2 = (T x y y).1^2 ∧ (T x y x).2^2 = (T x y y).2^2 := by
    rcases anchors x y with ⟨hx,hy⟩
    rw [hx,hy]
    simp
  exact ⟨det_transfer (x-y) x y a b c h fixed.1, det_transfer (x+y) x y a b c h fixed.2⟩

theorem of_proportional (x y a b : V) (c : ℚ)
    (h : ∀ i, (D a b i : ℚ) = c * (D x y i : ℚ)) :
    sq (T x y a) = sq (T x y b) := by
  obtain ⟨first,second⟩ := components_of_proportional x y a b c h
  unfold sq
  rw [first,second]

end Erdos132.RankOneGramTransfer
#print axioms Erdos132.RankOneGramTransfer.linear
#print axioms Erdos132.RankOneGramTransfer.T_injective
#print axioms Erdos132.RankOneGramTransfer.anchors
#print axioms Erdos132.RankOneGramTransfer.anchor_eq
#print axioms Erdos132.RankOneGramTransfer.det_difference
#print axioms Erdos132.RankOneGramTransfer.components_of_proportional
#print axioms Erdos132.RankOneGramTransfer.of_proportional

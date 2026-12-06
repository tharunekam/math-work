import LatticeDirections
import Mathlib.Tactic

namespace Erdos132.FoldedVector

open Erdos132.LatticeDirections

abbrev V := ℤ × ℤ
def mass (x : V) : ℤ := x.1^2+x.2^2
def signClass (x : V) : Bool := decide (0≤x.1*x.2)

theorem eq_or_neg_of_sq {a b : ℤ} (h : a^2=b^2) : a=b ∨ a= -b := by
  have zero : (a-b)*(a+b)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp zero with l | r
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem same_or_opposite (u v : V) (hx : u.1^2=v.1^2) (hy : u.2^2=v.2^2)
    (flag : signClass u=signClass v) : u=v ∨ u= -v := by
  have signs : (0≤u.1*u.2) ↔ (0≤v.1*v.2) := by simpa [signClass] using flag
  have prodSq : (u.1*u.2)^2=(v.1*v.2)^2 := by rw [mul_pow,mul_pow,hx,hy]
  have same : u.1*u.2=v.1*v.2 := by
    rcases eq_or_neg_of_sq prodSq with eq | op
    · exact eq
    · by_cases h : 0≤u.1*u.2
      · have := signs.mp h; omega
      · have := mt signs.mpr h; omega
  rcases eq_or_neg_of_sq hx with x | x <;> rcases eq_or_neg_of_sq hy with y | y
  · exact Or.inl (Prod.ext x y)
  · rw [x,y,mul_neg] at same
    have z := mul_eq_zero.mp (show v.1*v.2=0 by omega)
    rcases z with z | z
    · exact Or.inr (Prod.ext (by change u.1= -v.1; omega) y)
    · exact Or.inl (Prod.ext x (by omega))
  · rw [x,y,neg_mul] at same
    have z := mul_eq_zero.mp (show v.1*v.2=0 by omega)
    rcases z with z | z
    · exact Or.inl (Prod.ext (by omega) y)
    · exact Or.inr (Prod.ext x (by change u.2= -v.2; omega))
  · exact Or.inr (Prod.ext x y)

theorem same_fold (u v : V) (hx : u.1^2=v.1^2) (hy : u.2^2=v.2^2) :
    fold (slope u)=fold (slope v) := by
  rcases eq_or_neg_of_sq hx with x | x <;> rcases eq_or_neg_of_sq hy with y | y <;>
    by_cases z : v.1=0 <;> simp [fold,slope,x,y,z,abs_div]

theorem mass_pos {u : V} (h : u≠0) : 0<mass u := by
  by_contra! bad
  have eq : u=(0,0) := Prod.ext
    (show u.1=0 by unfold mass at bad; nlinarith [sq_nonneg u.2,sq_nonneg u.1])
    (show u.2=0 by unfold mass at bad; nlinarith [sq_nonneg u.1,sq_nonneg u.2])
  exact h eq

theorem double_fold (x : V) : fold (slope (x+x))=fold (slope x) := by
  by_cases z : x.1=0
  · simp [slope,fold,Prod.fst_add,z]
  · have nz : x.1+x.1≠0 := by omega
    have q : (x.1:ℚ)≠0 := by exact_mod_cast z
    simp only [slope,Prod.fst_add,Prod.snd_add,if_neg nz,if_neg z,Int.cast_add]
    congr 2
    field_simp
    <;> ring

theorem double_mass (v : V) : mass (v+v)=4*mass v := by
  simp [mass,Prod.fst_add,Prod.snd_add]
  <;> ring

/-- A fixed ordinary slope and component squares identify a displacement
up to reversal, even on either coordinate axis. -/
theorem along_slope (u v : V) (h : slope u=slope v) (hx : u.1^2=v.1^2)
    (hy : u.2^2=v.2^2) : u=v ∨ u= -v := by
  by_cases a : u.1=0
  · have b : v.1=0 := by rw [a] at hx; nlinarith [sq_nonneg v.1]
    rcases eq_or_neg_of_sq hy with y | y
    · exact Or.inl (Prod.ext (a.trans b.symm) y)
    · exact Or.inr (Prod.ext (by change u.1= -v.1; omega) y)
  · have b : v.1≠0 := by intro eq; rw [eq] at hx; apply a; nlinarith [sq_nonneg u.1]
    have ar : (u.1:ℚ)≠0 := by exact_mod_cast a
    have br : (v.1:ℚ)≠0 := by exact_mod_cast b
    simp only [slope,if_neg a,if_neg b,Option.some.injEq] at h
    have eq : u.2*v.1=v.2*u.1 := by exact_mod_cast (div_eq_div_iff ar br).mp h
    rcases eq_or_neg_of_sq hx with x | x
    · rw [x] at eq
      exact Or.inl (Prod.ext x (mul_right_cancel₀ b eq))
    · rw [x,mul_neg,←neg_mul] at eq
      exact Or.inr (Prod.ext x (mul_right_cancel₀ b eq))

def forward (u : V) : Bool := decide (0<u.1 ∨ u.1=0 ∧ 0<u.2)

theorem eq_of_forward {u v : V} (nz : v≠0) (same : u=v ∨ u= -v)
    (flag : forward u=forward v) : u=v := by
  rcases same with eq | eq
  · exact eq
  · rw [eq] at flag
    have iff : (0< -v.1 ∨ -v.1=0 ∧ 0< -v.2) ↔ (0<v.1 ∨ v.1=0 ∧ 0<v.2) := by
      constructor
      · intro h
        exact of_decide_eq_true (flag.symm.trans (decide_eq_true h))
      · intro h
        exact of_decide_eq_true (flag.trans (decide_eq_true h))
    have z : v=0 := Prod.ext (show v.1=0 by omega) (show v.2=0 by omega)
    exact (nz z).elim

end Erdos132.FoldedVector

#print axioms Erdos132.FoldedVector.same_or_opposite
#print axioms Erdos132.FoldedVector.same_fold
#print axioms Erdos132.FoldedVector.double_fold
#print axioms Erdos132.FoldedVector.eq_of_forward

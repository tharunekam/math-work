import PolygonObserverIdentity
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Erdos132.PolygonObserverIdentity

def value (t : ℝ) : P→ℝ
  | [] => 0
  | a::p => (a:ℝ)+t*value t p

theorem plus_value (t : ℝ) (p q : P) : value t (plus p q)=value t p+value t q := by
  induction p generalizing q with
  | nil => simp [plus,value]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,value]
    | cons b q => simp only [plus,value,Int.cast_add,ih];ring

theorem scale_value (t : ℝ) (c : Int) (p : P) : value t (scale c p)=(c:ℝ)*value t p := by
  induction p with
  | nil => simp [scale,value]
  | cons a p ih =>
    change ((c*a:Int):ℝ)+t*value t (scale c p)=(c:ℝ)*((a:ℝ)+t*value t p)
    rw [Int.cast_mul,ih];ring

theorem mul_value (t : ℝ) (p q : P) : value t (mul p q)=value t p*value t q := by
  induction p with
  | nil => simp [mul,value]
  | cons a p ih =>
    rw [mul,plus_value,scale_value]
    change (a:ℝ)*value t q+(0+t*value t (mul p q))=((a:ℝ)+t*value t p)*value t q
    rw [ih];ring

theorem power_value (t : ℝ) (p : P) (k : Nat) : value t (power p k)=(value t p)^k := by
  induction k with
  | zero => simp [power,value]
  | succ k ih => rw [power,mul_value,ih,pow_succ];ring

theorem zero_value (t : ℝ) (p : P) (h : zero p=true) : value t p=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨eq,tail⟩:=Bool.and_eq_true_iff.mp h
    have head : a=0 := eq_of_beq eq
    simp [value,head,ih tail]

theorem same_value (t : ℝ) (p q : P) (h : same p q=true) : value t p=value t q := by
  induction p generalizing q with
  | nil => exact (zero_value t q h).symm
  | cons a p ih =>
    cases q with
    | nil => exact zero_value t (a::p) h
    | cons b q =>
      obtain ⟨eq,tail⟩:=Bool.and_eq_true_iff.mp h
      have head : a=b := eq_of_beq eq
      simp only [value,head,ih q tail]

theorem combination_zero (t : ℝ) (cs ps : List P) (h : ∀p∈ps,value t p=0) :
    value t (combination cs ps)=0 := by
  induction cs generalizing ps with
  | nil => rfl
  | cons c cs ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      rw [combination,plus_value,mul_value,h p (by simp),mul_zero,zero_add]
      exact ih ps (fun x hx=>h x (by simp [hx]))

/-- An integer Bézout certificate transfers directly to the physical real coordinate. -/
theorem sound (t : ℝ) (b : P) (ps : List P) (certificate : Option Certificate)
    (valid : checked b ps certificate=true) (roots : ∀p∈ps,value t p=0) : value t b=0 := by
  cases certificate with
  | none => exact zero_value t b valid
  | some c =>
    obtain ⟨den,eq⟩:=Bool.and_eq_true_iff.mp valid
    have neq : c.denominator≠0 := by simpa using den
    have nonzero : (c.denominator:ℝ)≠0 := by exact_mod_cast neq
    have algebra:=same_value t _ _ eq
    rw [mul_value,combination_zero t _ _ roots,mul_zero,scale_value,power_value] at algebra
    by_contra h
    exact (mul_ne_zero nonzero (pow_ne_zero _ h)) algebra.symm

end Erdos132.PolygonObserverIdentity
#print axioms Erdos132.PolygonObserverIdentity.sound

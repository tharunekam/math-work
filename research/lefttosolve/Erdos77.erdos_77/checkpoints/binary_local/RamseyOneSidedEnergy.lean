prelude
import RamseyWelch

namespace Erdos77OneSided

open Erdos77TripleEnergy (total total_add total_scale total_constant total_congr total_comm product_totals total_single)
open Erdos77InducedBias (sum_mono)
open Erdos77Welch (dot gram_energy)

/-- The rectangular sum of a kernel indexed by two rows. -/
def trace (m : Nat) (F : Nat → Nat → Int) : Int := total m (fun i => total m (F i))

theorem sum_nonneg (n : Nat) (f : Nat → Int) (h : ∀i, i<n → 0≤f i) : 0≤total n f := by
  have t:=sum_mono h
  rw [total_constant,Int.mul_zero] at t
  exact t

theorem sq_nonneg (x : Int) : 0≤x*x := by
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using Int.sq_nonneg x

theorem self_dot {n : Nat} {f : Nat → Int} (h : ∀i, i<n → f i=1 ∨ f i= -1) : dot n f f=(n:Int) := by
  have pt (i : Nat) (hi : i<n) : f i*f i=1 := by rcases h i hi with t|t <;> rw [t] <;> rfl
  change total n (fun i => f i*f i)=_
  rw [total_congr pt,total_constant,Int.mul_one]

private theorem sum_right (n : Nat) (f : Nat → Int) (c : Int) :
    total n (fun i => f i*c)=total n f*c := by
  calc
    _ = total n (fun i => c*f i) := total_congr (fun i _ => Int.mul_comm _ _)
    _ = c*total n f := total_scale n c f
    _ = _ := Int.mul_comm _ _

private theorem cube_expand (n : Nat) (f : Nat → Int) :
    total n f*total n f*total n f=total n (fun x => total n (fun y =>
      total n (fun z => (f x*f y)*f z))) := by
  calc
    _ = (total n (fun x => total n (fun y => f x*f y)))*total n f := by rw [←product_totals]
    _ = total n (fun x => (total n (fun y => f x*f y))*total n f) := (sum_right n _ _).symm
    _ = total n (fun x => total n (fun y => (f x*f y)*total n f)) := by
      apply total_congr; intro x _; exact (sum_right n _ _).symm
    _ = _ := by
      apply total_congr; intro x _
      apply total_congr; intro y _
      exact (total_scale n _ f).symm

private theorem swap3 (m n : Nat) (F : Nat → Nat → Nat → Nat → Int) :
    total m (fun i => total n (fun x => total n (fun y => total n (F i x y)))) =
    total n (fun x => total n (fun y => total n (fun z => total m (fun i => F i x y z)))) := by
  rw [total_comm m n]
  apply total_congr; intro x _
  rw [total_comm m n]
  apply total_congr; intro y _
  exact total_comm m n _

/-- The first moment of all Gram entries is a sum of squares. -/
theorem first_moment (m n : Nat) (a : Nat → Nat → Int) : 0≤trace m (fun i j => dot n (a i) (a j)) := by
  have eq : trace m (fun i j => dot n (a i) (a j)) =
      total n (fun x => total m (fun i => a i x)*total m (fun i => a i x)) := by
    calc
      _ = total m (fun i => total n (fun x => total m (fun j => a i x*a j x))) := by
        apply total_congr; intro i _; exact total_comm m n _
      _ = total n (fun x => total m (fun i => total m (fun j => a i x*a j x))) := total_comm m n _
      _ = _ := by apply total_congr; intro x _; exact (product_totals m _).symm
  rw [eq]
  apply sum_nonneg
  intro x _
  exact sq_nonneg _

/-- Cubing the Gram entries entrywise preserves nonnegativity of their sum.
The proof expands the sum into squared third moments over triples of columns. -/
theorem third_moment (m n : Nat) (a : Nat → Nat → Int) :
    0≤trace m (fun i j => dot n (a i) (a j)*dot n (a i) (a j)*dot n (a i) (a j)) := by
  let F (i j x y z : Nat) := ((a i x*a j x)*(a i y*a j y))*(a i z*a j z)
  let v (x y z i : Nat) := (a i x*a i y)*a i z
  have eq : trace m (fun i j => dot n (a i) (a j)*dot n (a i) (a j)*dot n (a i) (a j)) =
      total n (fun x => total n (fun y => total n (fun z => total m (v x y z)*total m (v x y z)))) := by
    calc
      _ = total m (fun i => total m (fun j => total n (fun x => total n (fun y => total n (F i j x y))))) := by
        apply total_congr; intro i _
        apply total_congr; intro j _
        exact cube_expand n (fun x => a i x*a j x)
      _ = total m (fun i => total n (fun x => total n (fun y => total n (fun z =>
          total m (fun j => F i j x y z))))) := by
        apply total_congr; intro i _; exact swap3 m n (F i)
      _ = total n (fun x => total n (fun y => total n (fun z =>
          total m (fun i => total m (fun j => F i j x y z))))) :=
        swap3 m n (fun i x y z => total m (fun j => F i j x y z))
      _ = _ := by
        apply total_congr; intro x _
        apply total_congr; intro y _
        apply total_congr; intro z _
        rw [product_totals m (v x y z)]
        apply total_congr; intro i _
        apply total_congr; intro j _
        simp only [F,v,Int.mul_comm,Int.mul_left_comm]
  rw [eq]
  apply sum_nonneg; intro x _
  apply sum_nonneg; intro y _
  apply sum_nonneg; intro z _
  exact sq_nonneg _

/-- The squared-correlation sum of an m-by-n sign matrix is at least n m². -/
theorem second_moment (m n : Nat) (a : Nat → Nat → Int)
    (sg : ∀i, i<m → ∀x, x<n → a i x=1 ∨ a i x= -1) :
    (n:Int)*((m:Int)*(m:Int))≤trace m (fun i j => dot n (a i) (a j)*dot n (a i) (a j)) := by
  rw [trace,gram_energy]
  let C (x y : Nat) := dot m (fun i => a i x) (fun i => a i y)
  have diagonal (x : Nat) (hx : x<n) : (m:Int)*(m:Int)≤total n (fun y => C x y*C x y) := by
    have d : C x x=(m:Int) := self_dot (fun i hi => sg i hi x hx)
    have pt (y : Nat) (_ : y<n) : (if x=y then (m:Int)*(m:Int) else 0)≤C x y*C x y := by
      by_cases h : x=y
      · subst y; rw [if_pos rfl,d]; exact Int.le_refl _
      · rw [if_neg h]; exact sq_nonneg _
    have h:=sum_mono pt
    rwa [total_single,if_pos hx] at h
  have h:=sum_mono diagonal
  rwa [total_constant] at h

end Erdos77OneSided

#print axioms Erdos77OneSided.first_moment
#print axioms Erdos77OneSided.third_moment
#print axioms Erdos77OneSided.second_moment

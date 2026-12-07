import CyclotomicPolynomialSieve
import Mathlib.Tactic

namespace Erdos132.ThirtyObserverPilot
open Polynomial Matrix
open scoped BigOperators

variable {R : Type*} [CommRing R]

def den (z : R) : R := (1-z^29)*(1-z^2)-(1-z)*(1-z^28)
def old (z : R) (h : Fin 45) : Fin 3→R :=
  if h.val<15 then ![0,2-z^(h.val+1)-z^(30-(h.val+1)),0]
  else ![-z^(30-(h.val-15)),2,-z^(h.val-15)]
def left (z : R) (c : Fin 3) : R := -(old z 15 c - old z 0 c)*(1-z)
def right (z : R) (c : Fin 3) : R := (old z 15 c - old z 0 c)*(1-z^29)
def conv (x y : Fin 3→R) : Fin 5→R :=
  ![x 0*y 0,x 0*y 1+x 1*y 0,x 0*y 2+x 1*y 1+x 2*y 0,x 1*y 2+x 2*y 1,x 2*y 2]
def coeffs (z : R) (n : ℕ) (h : Fin 45) : Fin 5→R :=
  let x:= ![left z 0,left z 1-den z*z^n,left z 2]
  let y:= ![right z 0,right z 1-den z*z^(30-n),right z 2]
  let l:= ![0,old z h 0,old z h 1,old z h 2,0]
  fun j=>conv x y j-(den z)^2*l j

def poly (a : Fin 5→R) : R[X] :=
  C (a 0)+C (a 1)*X+C (a 2)*X^2+C (a 3)*X^3+C (a 4)*X^4
def cubic (a : Fin 4→R) : R[X] := C (a 0)+C (a 1)*X+C (a 2)*X^2+C (a 3)*X^3
def seven (a : Fin 8→R) : R[X] :=
  C (a 0)+C (a 1)*X+C (a 2)*X^2+C (a 3)*X^3+C (a 4)*X^4+
    C (a 5)*X^5+C (a 6)*X^6+C (a 7)*X^7
def mult (a : Fin 4→R) (f : Fin 5→R) : Fin 8→R :=
  ![a 0*f 0,a 0*f 1+a 1*f 0,a 0*f 2+a 1*f 1+a 2*f 0,
    a 0*f 3+a 1*f 2+a 2*f 1+a 3*f 0,a 0*f 4+a 1*f 3+a 2*f 2+a 3*f 1,
    a 1*f 4+a 2*f 3+a 3*f 2,a 2*f 4+a 3*f 3,a 3*f 4]

theorem product (a : Fin 4→R) (f : Fin 5→R) : cubic a*poly f=seven (mult a f) := by
  simp [cubic,poly,seven,mult,map_add,map_mul];ring

theorem match_bezout (a b : Fin 4→R) (f g : Fin 5→R)
    (matchIt : ∀j,mult a f j+mult b g j=if j=0 then 1 else 0) : IsCoprime (poly f) (poly g) := by
  refine ⟨cubic a,cubic b,?_⟩
  rw [product,product]
  have addSeven (u v : Fin 8→R) : seven u+seven v=seven (fun j=>u j+v j) := by
    simp [seven,map_add];ring
  rw [addSeven]
  have eq : (fun j=>mult a f j+mult b g j)=(fun j=>if j=0 then 1 else 0) := funext matchIt
  rw [eq]
  simp [seven]

theorem bound (f : Fin 5→R) : (poly f).natDegree≤4 := by unfold poly;compute_degree
theorem top_degree [Nontrivial R] (f : Fin 5→R) (nz : f 4≠0) : (poly f).natDegree=4 := by
  apply le_antisymm (bound f)
  apply le_natDegree_of_ne_zero
  simpa [poly,coeff_add,coeff_C_mul,coeff_X_pow] using nz

theorem map_coeffs {S : Type*} [CommRing S] (φ : R→+*S) (z : R) (n : ℕ) (h : Fin 45) (j : Fin 5) :
    φ (coeffs z n h j)=coeffs (φ z) n h j := by
  by_cases hsmall : h.val<15 <;> fin_cases j <;>
    simp [coeffs,conv,left,right,old,den,hsmall,map_add,map_mul,map_sub,map_neg,map_pow]

theorem map_poly {S : Type*} [CommRing S] (φ : R→+*S) (z : R) (n : ℕ) (h : Fin 45) :
    (poly (coeffs z n h)).map φ=poly (coeffs (φ z) n h) := by
  simp [poly,map_coeffs,map_add,map_mul,map_pow]

end Erdos132.ThirtyObserverPilot
#print axioms Erdos132.ThirtyObserverPilot.match_bezout
#print axioms Erdos132.ThirtyObserverPilot.map_poly

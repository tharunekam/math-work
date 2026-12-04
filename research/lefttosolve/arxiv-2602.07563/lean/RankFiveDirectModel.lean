import RankFiveBoxArithmetic
import RankFiveBoxRecurrence

noncomputable section
open Polynomial
open scoped Polynomial
namespace WastlundRankFiveDirect

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic

def horizon {R : Type*} [CommRing R] (n : R) : R := (n-4)*(n-3)*(n-2)*(n-1)*n

def forwardNumerator {R : Type*} [CommRing R] (m n z : R) : R :=
  let h1 := n - 4
  let h2 := n - 3
  let h3 := n - 2
  let h4 := n - 1
  let h5 := n - 0
  let d10 := (m-0)*h1-1*z
  let d11 := h1
  let d20 := (m-0)*h2-2*z
  let d21 := (m-1)*h2-1*z
  let d22 := h2
  let d30 := (m-0)*h3-3*z
  let d31 := (m-1)*h3-2*z
  let d32 := (m-2)*h3-1*z
  let d33 := h3
  let d40 := (m-0)*h4-4*z
  let d41 := (m-1)*h4-3*z
  let d42 := (m-2)*h4-2*z
  let d43 := (m-3)*h4-1*z
  let d44 := h4
  let d50 := (m-0)*h5-5*z
  let d51 := (m-1)*h5-4*z
  let d52 := (m-2)*h5-3*z
  let d53 := (m-3)*h5-2*z
  let d54 := (m-4)*h5-1*z
  let d55 := h5
  let n00 : R := 1
  let n10 := h1*(1)*n00
  let n11 := z*(1)*n10 + h1*(d10)*n00
  let n20 := h2*(d11)*n10
  let n21 := h2*(d20)*n11 + (2*(m-1)*z)*(1)*n20 + ((m-1)*h2)*(d11 * d20)*n10
  let n22 := z*(1)*n21 + h2*(d20 * d21)*n11
  let n30 := h3*(d21 * d22)*n20
  let n31 := h3*(d22 * d30)*n21 + (3*(m-1)*z)*(1)*n30 + ((m-1)*h3)*(d21 * d22 * d30)*n20
  let n32 := h3*(d30 * d31)*n22 + (2*(m-2)*z)*(1)*n31 + ((m-2)*h3)*(d22 * d30 * d31)*n21
  let n33 := z*(1)*n32 + h3*(d30 * d31 * d32)*n22
  let n40 := h4*(d31 * d32 * d33)*n30
  let n41 := h4*(d32 * d33 * d40)*n31 + (4*(m-1)*z)*(1)*n40 + ((m-1)*h4)*(d31 * d32 * d33 * d40)*n30
  let n42 := h4*(d33 * d40 * d41)*n32 + (3*(m-2)*z)*(1)*n41 + ((m-2)*h4)*(d32 * d33 * d40 * d41)*n31
  let n43 := h4*(d40 * d41 * d42)*n33 + (2*(m-3)*z)*(1)*n42 + ((m-3)*h4)*(d33 * d40 * d41 * d42)*n32
  let n44 := z*(1)*n43 + h4*(d40 * d41 * d42 * d43)*n33
  let n50 := h5*(d41 * d42 * d43 * d44)*n40
  let n51 := h5*(d42 * d43 * d44 * d50)*n41 + (5*(m-1)*z)*(1)*n50 + ((m-1)*h5)*(d41 * d42 * d43 * d44 * d50)*n40
  let n52 := h5*(d43 * d44 * d50 * d51)*n42 + (4*(m-2)*z)*(1)*n51 + ((m-2)*h5)*(d42 * d43 * d44 * d50 * d51)*n41
  let n53 := h5*(d44 * d50 * d51 * d52)*n43 + (3*(m-3)*z)*(1)*n52 + ((m-3)*h5)*(d43 * d44 * d50 * d51 * d52)*n42
  let n54 := h5*(d50 * d51 * d52 * d53)*n44 + (2*(m-4)*z)*(1)*n53 + ((m-4)*h5)*(d44 * d50 * d51 * d52 * d53)*n43
  let n55 := z*(1)*n54 + h5*(d50 * d51 * d52 * d53 * d54)*n44
  n55

def horner {R : Type*} [Add R] [Mul R] (x : R) (f : Dim → R) : R :=
  ((f 0)+x*((f 1)+x*((f 2)+x*((f 3)+x*((f 4)+x*((f 5)+x*((f 6)+x*((f 7)+x*((f 8)+x*((f 9)+x*(f 10)))))))))))

/-- The integer table itself, with the spectral coordinate outermost. -/
def value {R : Type*} [Add R] [Mul R] (cast : ℤ → R) (x y u : R) : R :=
  horner u (fun k => horner x (fun i => horner y (fun j => cast (lookup raw i j k))))

def difference {R : Type*} [CommRing R] (x y t : R) : R :=
  let m := x+5
  let n := y+5
  let q := m*n
  9765625*forwardNumerator m n (q*t) -
    horizon n * (q*q*q*q*q) * value (fun a : ℤ => (a:R)) x y (5*t)


end WastlundRankFiveDirect

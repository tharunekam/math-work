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

theorem map_horner {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) (c : Dim → R) : f (horner x c) = horner (f x) (fun i => f (c i)) := by
  simp only [horner, map_add, map_mul]

theorem map_value {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y u : R) :
    f (value (fun a : ℤ => (a:R)) x y u) = value (fun a : ℤ => (a:S)) (f x) (f y) (f u) := by
  simp only [value, map_horner, map_intCast]

theorem map_difference {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y t : R) : f (difference x y t) = difference (f x) (f y) (f t) := by
  unfold difference forwardNumerator horizon
  simp only [map_value, map_add, map_sub, map_mul, map_ofNat, map_natCast, map_zero, map_one]

set_option maxRecDepth 65536
set_option maxHeartbeats 14000000

theorem zero_by_grid (d : ℕ) (p : ℂ[X]) (hd : p.natDegree ≤ d)
    (h : ∀ i : Fin (d+1), p.eval ((i.val : ℕ) : ℂ) = 0) (v : ℂ) : p.eval v = 0 := by
  have hf : Function.Injective (fun i : Fin (d+1) => ((i.val : ℕ) : ℂ)) := by
    intro i j hij
    change (i.val : ℂ) = (j.val : ℂ) at hij
    apply Fin.ext
    exact_mod_cast hij
  have hp := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hf h
    (by simpa using Nat.lt_succ_of_le hd)
  rw [hp, Polynomial.eval_zero]


structure Bounded where
  val : ℂ[X]
  upper : ℕ
  cert : val.natDegree ≤ upper

namespace Bounded

def con (v : ℂ) : Bounded := ⟨C v, 0, by simp⟩
def indet : Bounded := ⟨X, 1, by simp⟩
instance (n : ℕ) : OfNat Bounded n := ⟨⟨(n : ℂ[X]), 0, by simp⟩⟩
instance : Add Bounded := ⟨fun p q => ⟨p.val+q.val, max p.upper q.upper,
  (natDegree_add_le _ _).trans (max_le_max p.cert q.cert)⟩⟩
instance : Sub Bounded := ⟨fun p q => ⟨p.val-q.val, max p.upper q.upper,
  (natDegree_sub_le _ _).trans (max_le_max p.cert q.cert)⟩⟩
instance : Mul Bounded := ⟨fun p q => ⟨p.val*q.val, p.upper+q.upper,
  natDegree_mul_le_of_le p.cert q.cert⟩⟩
instance : Neg Bounded := ⟨fun p => ⟨-p.val, p.upper, by simpa using p.cert⟩⟩
def horizon (n : Bounded) : Bounded := (n-4)*(n-3)*(n-2)*(n-1)*n

def forwardNumerator (m n z : Bounded) : Bounded :=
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
  let n00 : Bounded := 1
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


def zcon (a : ℤ) : Bounded := ⟨(a : ℂ[X]), 0, by simp⟩

def difference (x y t : Bounded) : Bounded :=
  let m := x+5
  let n := y+5
  let q := m*n
  9765625*forwardNumerator m n (q*t) -
    horizon n * (q*q*q*q*q) * value zcon x y (5*t)

end Bounded

theorem degree_m (m n z : ℂ) :
    (difference (X : ℂ[X]) (C n : ℂ[X]) (C z : ℂ[X])).natDegree ≤ 15 := by
  exact (Bounded.difference (Bounded.indet) (Bounded.con n) (Bounded.con z)).cert

theorem degree_n (m n z : ℂ) :
    (difference (C m : ℂ[X]) (X : ℂ[X]) (C z : ℂ[X])).natDegree ≤ 20 := by
  exact (Bounded.difference (Bounded.con m) (Bounded.indet) (Bounded.con z)).cert

theorem degree_z (m n z : ℂ) :
    (difference (C m : ℂ[X]) (C n : ℂ[X]) (X : ℂ[X])).natDegree ≤ 15 := by
  exact (Bounded.difference (Bounded.con m) (Bounded.con n) (Bounded.indet)).cert

end WastlundRankFiveDirect

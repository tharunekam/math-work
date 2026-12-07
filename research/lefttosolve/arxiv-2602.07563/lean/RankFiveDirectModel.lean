import RankFiveBoxArithmetic
import RankFiveBoxRecurrence

noncomputable section
open Polynomial
open scoped Polynomial
namespace WastlundRankFiveDirect

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic

def horizon {R : Type*} [CommRing R] (n : R) : R := (n-4)*(n-3)*(n-2)*(n-1)*n

def forwardNumerator {R : Type*} [CommRing R] (m n z : R) : R :=
  WastlundRankFiveCircuit.node_n55 m n z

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

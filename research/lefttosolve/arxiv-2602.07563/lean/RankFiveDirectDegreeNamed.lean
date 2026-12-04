import RankFiveDirectModel
noncomputable section
open Polynomial
open scoped Polynomial
namespace WastlundRankFiveNodeGrades
open WastlundRankFiveDirect
open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 600000

private abbrev BD (a : ℂ[X]) (d : ℕ) := a.natDegree ≤ d
private theorem plus {a b : ℂ[X]} {i j : ℕ} (ha : BD a i) (hb : BD b j) :
    BD (a+b) (max i j) := natDegree_add_le_of_le ha hb
private theorem minus {a b : ℂ[X]} {i j : ℕ} (ha : BD a i) (hb : BD b j) :
    BD (a-b) (max i j) := natDegree_sub_le_of_le ha hb
private theorem times {a b : ℂ[X]} {i j : ℕ} (ha : BD a i) (hb : BD b j) :
    BD (a*b) (i+j) := natDegree_mul_le_of_le ha hb
private theorem number (k : ℕ) : BD (k : ℂ[X]) 0 := by simp [BD]

private theorem literalZero : BD (0 : ℂ[X]) 0 := by simp [BD]
private theorem literalOne : BD (1 : ℂ[X]) 0 := by simp [BD]

set_option linter.unusedVariables false

private def node_h1 {R : Type*} [CommRing R] (m n z : R) : R :=
  (n-4)
private def grade_h1 (dm dn dz : ℕ) : ℕ :=
  (max dn 0)
private theorem bound_h1 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_h1 m n z) (grade_h1 dm dn dz) := by
  unfold node_h1 grade_h1 <;> exact (minus hn (number 4))

private def node_h2 {R : Type*} [CommRing R] (m n z : R) : R :=
  (n-3)
private def grade_h2 (dm dn dz : ℕ) : ℕ :=
  (max dn 0)
private theorem bound_h2 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_h2 m n z) (grade_h2 dm dn dz) := by
  unfold node_h2 grade_h2 <;> exact (minus hn (number 3))

private def node_h3 {R : Type*} [CommRing R] (m n z : R) : R :=
  (n-2)
private def grade_h3 (dm dn dz : ℕ) : ℕ :=
  (max dn 0)
private theorem bound_h3 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_h3 m n z) (grade_h3 dm dn dz) := by
  unfold node_h3 grade_h3 <;> exact (minus hn (number 2))

private def node_h4 {R : Type*} [CommRing R] (m n z : R) : R :=
  (n-1)
private def grade_h4 (dm dn dz : ℕ) : ℕ :=
  (max dn 0)
private theorem bound_h4 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_h4 m n z) (grade_h4 dm dn dz) := by
  unfold node_h4 grade_h4 <;> exact (minus hn literalOne)

private def node_h5 {R : Type*} [CommRing R] (m n z : R) : R :=
  (n-0)
private def grade_h5 (dm dn dz : ℕ) : ℕ :=
  (max dn 0)
private theorem bound_h5 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_h5 m n z) (grade_h5 dm dn dz) := by
  unfold node_h5 grade_h5 <;> exact (minus hn literalZero)

private def node_d10 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-0)*(node_h1 m n z))-(1*z))
private def grade_d10 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h1 dm dn dz)) (0+dz))
private theorem bound_d10 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d10 m n z) (grade_d10 dm dn dz) := by
  unfold node_d10 grade_d10 <;> exact (minus (times (minus hm literalZero) (bound_h1 m n z dm dn dz hm hn hz)) (times literalOne hz))

private def node_d11 {R : Type*} [CommRing R] (m n z : R) : R :=
  (node_h1 m n z)
private def grade_d11 (dm dn dz : ℕ) : ℕ :=
  (grade_h1 dm dn dz)
private theorem bound_d11 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d11 m n z) (grade_d11 dm dn dz) := by
  unfold node_d11 grade_d11 <;> exact (bound_h1 m n z dm dn dz hm hn hz)

private def node_d20 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-0)*(node_h2 m n z))-(2*z))
private def grade_d20 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h2 dm dn dz)) (0+dz))
private theorem bound_d20 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d20 m n z) (grade_d20 dm dn dz) := by
  unfold node_d20 grade_d20 <;> exact (minus (times (minus hm literalZero) (bound_h2 m n z dm dn dz hm hn hz)) (times (number 2) hz))

private def node_d21 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-1)*(node_h2 m n z))-(1*z))
private def grade_d21 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h2 dm dn dz)) (0+dz))
private theorem bound_d21 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d21 m n z) (grade_d21 dm dn dz) := by
  unfold node_d21 grade_d21 <;> exact (minus (times (minus hm literalOne) (bound_h2 m n z dm dn dz hm hn hz)) (times literalOne hz))

private def node_d22 {R : Type*} [CommRing R] (m n z : R) : R :=
  (node_h2 m n z)
private def grade_d22 (dm dn dz : ℕ) : ℕ :=
  (grade_h2 dm dn dz)
private theorem bound_d22 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d22 m n z) (grade_d22 dm dn dz) := by
  unfold node_d22 grade_d22 <;> exact (bound_h2 m n z dm dn dz hm hn hz)

private def node_d30 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-0)*(node_h3 m n z))-(3*z))
private def grade_d30 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h3 dm dn dz)) (0+dz))
private theorem bound_d30 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d30 m n z) (grade_d30 dm dn dz) := by
  unfold node_d30 grade_d30 <;> exact (minus (times (minus hm literalZero) (bound_h3 m n z dm dn dz hm hn hz)) (times (number 3) hz))

private def node_d31 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-1)*(node_h3 m n z))-(2*z))
private def grade_d31 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h3 dm dn dz)) (0+dz))
private theorem bound_d31 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d31 m n z) (grade_d31 dm dn dz) := by
  unfold node_d31 grade_d31 <;> exact (minus (times (minus hm literalOne) (bound_h3 m n z dm dn dz hm hn hz)) (times (number 2) hz))

private def node_d32 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-2)*(node_h3 m n z))-(1*z))
private def grade_d32 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h3 dm dn dz)) (0+dz))
private theorem bound_d32 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d32 m n z) (grade_d32 dm dn dz) := by
  unfold node_d32 grade_d32 <;> exact (minus (times (minus hm (number 2)) (bound_h3 m n z dm dn dz hm hn hz)) (times literalOne hz))

private def node_d33 {R : Type*} [CommRing R] (m n z : R) : R :=
  (node_h3 m n z)
private def grade_d33 (dm dn dz : ℕ) : ℕ :=
  (grade_h3 dm dn dz)
private theorem bound_d33 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d33 m n z) (grade_d33 dm dn dz) := by
  unfold node_d33 grade_d33 <;> exact (bound_h3 m n z dm dn dz hm hn hz)

private def node_d40 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-0)*(node_h4 m n z))-(4*z))
private def grade_d40 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h4 dm dn dz)) (0+dz))
private theorem bound_d40 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d40 m n z) (grade_d40 dm dn dz) := by
  unfold node_d40 grade_d40 <;> exact (minus (times (minus hm literalZero) (bound_h4 m n z dm dn dz hm hn hz)) (times (number 4) hz))

private def node_d41 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-1)*(node_h4 m n z))-(3*z))
private def grade_d41 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h4 dm dn dz)) (0+dz))
private theorem bound_d41 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d41 m n z) (grade_d41 dm dn dz) := by
  unfold node_d41 grade_d41 <;> exact (minus (times (minus hm literalOne) (bound_h4 m n z dm dn dz hm hn hz)) (times (number 3) hz))

private def node_d42 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-2)*(node_h4 m n z))-(2*z))
private def grade_d42 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h4 dm dn dz)) (0+dz))
private theorem bound_d42 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d42 m n z) (grade_d42 dm dn dz) := by
  unfold node_d42 grade_d42 <;> exact (minus (times (minus hm (number 2)) (bound_h4 m n z dm dn dz hm hn hz)) (times (number 2) hz))

private def node_d43 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-3)*(node_h4 m n z))-(1*z))
private def grade_d43 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h4 dm dn dz)) (0+dz))
private theorem bound_d43 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d43 m n z) (grade_d43 dm dn dz) := by
  unfold node_d43 grade_d43 <;> exact (minus (times (minus hm (number 3)) (bound_h4 m n z dm dn dz hm hn hz)) (times literalOne hz))

private def node_d44 {R : Type*} [CommRing R] (m n z : R) : R :=
  (node_h4 m n z)
private def grade_d44 (dm dn dz : ℕ) : ℕ :=
  (grade_h4 dm dn dz)
private theorem bound_d44 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d44 m n z) (grade_d44 dm dn dz) := by
  unfold node_d44 grade_d44 <;> exact (bound_h4 m n z dm dn dz hm hn hz)

private def node_d50 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-0)*(node_h5 m n z))-(5*z))
private def grade_d50 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h5 dm dn dz)) (0+dz))
private theorem bound_d50 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d50 m n z) (grade_d50 dm dn dz) := by
  unfold node_d50 grade_d50 <;> exact (minus (times (minus hm literalZero) (bound_h5 m n z dm dn dz hm hn hz)) (times (number 5) hz))

private def node_d51 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-1)*(node_h5 m n z))-(4*z))
private def grade_d51 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h5 dm dn dz)) (0+dz))
private theorem bound_d51 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d51 m n z) (grade_d51 dm dn dz) := by
  unfold node_d51 grade_d51 <;> exact (minus (times (minus hm literalOne) (bound_h5 m n z dm dn dz hm hn hz)) (times (number 4) hz))

private def node_d52 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-2)*(node_h5 m n z))-(3*z))
private def grade_d52 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h5 dm dn dz)) (0+dz))
private theorem bound_d52 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d52 m n z) (grade_d52 dm dn dz) := by
  unfold node_d52 grade_d52 <;> exact (minus (times (minus hm (number 2)) (bound_h5 m n z dm dn dz hm hn hz)) (times (number 3) hz))

private def node_d53 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-3)*(node_h5 m n z))-(2*z))
private def grade_d53 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h5 dm dn dz)) (0+dz))
private theorem bound_d53 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d53 m n z) (grade_d53 dm dn dz) := by
  unfold node_d53 grade_d53 <;> exact (minus (times (minus hm (number 3)) (bound_h5 m n z dm dn dz hm hn hz)) (times (number 2) hz))

private def node_d54 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-4)*(node_h5 m n z))-(1*z))
private def grade_d54 (dm dn dz : ℕ) : ℕ :=
  (max ((max dm 0)+(grade_h5 dm dn dz)) (0+dz))
private theorem bound_d54 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d54 m n z) (grade_d54 dm dn dz) := by
  unfold node_d54 grade_d54 <;> exact (minus (times (minus hm (number 4)) (bound_h5 m n z dm dn dz hm hn hz)) (times literalOne hz))

private def node_d55 {R : Type*} [CommRing R] (m n z : R) : R :=
  (node_h5 m n z)
private def grade_d55 (dm dn dz : ℕ) : ℕ :=
  (grade_h5 dm dn dz)
private theorem bound_d55 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_d55 m n z) (grade_d55 dm dn dz) := by
  unfold node_d55 grade_d55 <;> exact (bound_h5 m n z dm dn dz hm hn hz)

private def node_n00 {R : Type*} [CommRing R] (m n z : R) : R :=
  1
private def grade_n00 (dm dn dz : ℕ) : ℕ :=
  0
private theorem bound_n00 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n00 m n z) (grade_n00 dm dn dz) := by
  unfold node_n00 grade_n00 <;> exact literalOne

private def node_n10 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((node_h1 m n z)*1)*(node_n00 m n z))
private def grade_n10 (dm dn dz : ℕ) : ℕ :=
  (((grade_h1 dm dn dz)+0)+(grade_n00 dm dn dz))
private theorem bound_n10 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n10 m n z) (grade_n10 dm dn dz) := by
  unfold node_n10 grade_n10 <;> exact (times (times (bound_h1 m n z dm dn dz hm hn hz) literalOne) (bound_n00 m n z dm dn dz hm hn hz))

private def node_n11 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((z*1)*(node_n10 m n z))+(((node_h1 m n z)*(node_d10 m n z))*(node_n00 m n z)))
private def grade_n11 (dm dn dz : ℕ) : ℕ :=
  (max ((dz+0)+(grade_n10 dm dn dz)) (((grade_h1 dm dn dz)+(grade_d10 dm dn dz))+(grade_n00 dm dn dz)))
private theorem bound_n11 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n11 m n z) (grade_n11 dm dn dz) := by
  unfold node_n11 grade_n11 <;> exact (plus (times (times hz literalOne) (bound_n10 m n z dm dn dz hm hn hz)) (times (times (bound_h1 m n z dm dn dz hm hn hz) (bound_d10 m n z dm dn dz hm hn hz)) (bound_n00 m n z dm dn dz hm hn hz)))

private def node_n20 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((node_h2 m n z)*(node_d11 m n z))*(node_n10 m n z))
private def grade_n20 (dm dn dz : ℕ) : ℕ :=
  (((grade_h2 dm dn dz)+(grade_d11 dm dn dz))+(grade_n10 dm dn dz))
private theorem bound_n20 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n20 m n z) (grade_n20 dm dn dz) := by
  unfold node_n20 grade_n20 <;> exact (times (times (bound_h2 m n z dm dn dz hm hn hz) (bound_d11 m n z dm dn dz hm hn hz)) (bound_n10 m n z dm dn dz hm hn hz))

private def node_n21 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h2 m n z)*(node_d20 m n z))*(node_n11 m n z))+((((2*(m-1))*z)*1)*(node_n20 m n z)))+((((m-1)*(node_h2 m n z))*((node_d11 m n z)*(node_d20 m n z)))*(node_n10 m n z)))
private def grade_n21 (dm dn dz : ℕ) : ℕ :=
  (max (max (((grade_h2 dm dn dz)+(grade_d20 dm dn dz))+(grade_n11 dm dn dz)) ((((0+(max dm 0))+dz)+0)+(grade_n20 dm dn dz))) ((((max dm 0)+(grade_h2 dm dn dz))+((grade_d11 dm dn dz)+(grade_d20 dm dn dz)))+(grade_n10 dm dn dz)))
private theorem bound_n21 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n21 m n z) (grade_n21 dm dn dz) := by
  unfold node_n21 grade_n21 <;> exact (plus (plus (times (times (bound_h2 m n z dm dn dz hm hn hz) (bound_d20 m n z dm dn dz hm hn hz)) (bound_n11 m n z dm dn dz hm hn hz)) (times (times (times (times (number 2) (minus hm literalOne)) hz) literalOne) (bound_n20 m n z dm dn dz hm hn hz))) (times (times (times (minus hm literalOne) (bound_h2 m n z dm dn dz hm hn hz)) (times (bound_d11 m n z dm dn dz hm hn hz) (bound_d20 m n z dm dn dz hm hn hz))) (bound_n10 m n z dm dn dz hm hn hz)))

private def node_n22 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((z*1)*(node_n21 m n z))+(((node_h2 m n z)*((node_d20 m n z)*(node_d21 m n z)))*(node_n11 m n z)))
private def grade_n22 (dm dn dz : ℕ) : ℕ :=
  (max ((dz+0)+(grade_n21 dm dn dz)) (((grade_h2 dm dn dz)+((grade_d20 dm dn dz)+(grade_d21 dm dn dz)))+(grade_n11 dm dn dz)))
private theorem bound_n22 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n22 m n z) (grade_n22 dm dn dz) := by
  unfold node_n22 grade_n22 <;> exact (plus (times (times hz literalOne) (bound_n21 m n z dm dn dz hm hn hz)) (times (times (bound_h2 m n z dm dn dz hm hn hz) (times (bound_d20 m n z dm dn dz hm hn hz) (bound_d21 m n z dm dn dz hm hn hz))) (bound_n11 m n z dm dn dz hm hn hz)))

private def node_n30 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((node_h3 m n z)*((node_d21 m n z)*(node_d22 m n z)))*(node_n20 m n z))
private def grade_n30 (dm dn dz : ℕ) : ℕ :=
  (((grade_h3 dm dn dz)+((grade_d21 dm dn dz)+(grade_d22 dm dn dz)))+(grade_n20 dm dn dz))
private theorem bound_n30 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n30 m n z) (grade_n30 dm dn dz) := by
  unfold node_n30 grade_n30 <;> exact (times (times (bound_h3 m n z dm dn dz hm hn hz) (times (bound_d21 m n z dm dn dz hm hn hz) (bound_d22 m n z dm dn dz hm hn hz))) (bound_n20 m n z dm dn dz hm hn hz))

private def node_n31 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h3 m n z)*((node_d22 m n z)*(node_d30 m n z)))*(node_n21 m n z))+((((3*(m-1))*z)*1)*(node_n30 m n z)))+((((m-1)*(node_h3 m n z))*(((node_d21 m n z)*(node_d22 m n z))*(node_d30 m n z)))*(node_n20 m n z)))
private def grade_n31 (dm dn dz : ℕ) : ℕ :=
  (max (max (((grade_h3 dm dn dz)+((grade_d22 dm dn dz)+(grade_d30 dm dn dz)))+(grade_n21 dm dn dz)) ((((0+(max dm 0))+dz)+0)+(grade_n30 dm dn dz))) ((((max dm 0)+(grade_h3 dm dn dz))+(((grade_d21 dm dn dz)+(grade_d22 dm dn dz))+(grade_d30 dm dn dz)))+(grade_n20 dm dn dz)))
private theorem bound_n31 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n31 m n z) (grade_n31 dm dn dz) := by
  unfold node_n31 grade_n31 <;> exact (plus (plus (times (times (bound_h3 m n z dm dn dz hm hn hz) (times (bound_d22 m n z dm dn dz hm hn hz) (bound_d30 m n z dm dn dz hm hn hz))) (bound_n21 m n z dm dn dz hm hn hz)) (times (times (times (times (number 3) (minus hm literalOne)) hz) literalOne) (bound_n30 m n z dm dn dz hm hn hz))) (times (times (times (minus hm literalOne) (bound_h3 m n z dm dn dz hm hn hz)) (times (times (bound_d21 m n z dm dn dz hm hn hz) (bound_d22 m n z dm dn dz hm hn hz)) (bound_d30 m n z dm dn dz hm hn hz))) (bound_n20 m n z dm dn dz hm hn hz)))

private def node_n32 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h3 m n z)*((node_d30 m n z)*(node_d31 m n z)))*(node_n22 m n z))+((((2*(m-2))*z)*1)*(node_n31 m n z)))+((((m-2)*(node_h3 m n z))*(((node_d22 m n z)*(node_d30 m n z))*(node_d31 m n z)))*(node_n21 m n z)))
private def grade_n32 (dm dn dz : ℕ) : ℕ :=
  (max (max (((grade_h3 dm dn dz)+((grade_d30 dm dn dz)+(grade_d31 dm dn dz)))+(grade_n22 dm dn dz)) ((((0+(max dm 0))+dz)+0)+(grade_n31 dm dn dz))) ((((max dm 0)+(grade_h3 dm dn dz))+(((grade_d22 dm dn dz)+(grade_d30 dm dn dz))+(grade_d31 dm dn dz)))+(grade_n21 dm dn dz)))
private theorem bound_n32 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n32 m n z) (grade_n32 dm dn dz) := by
  unfold node_n32 grade_n32 <;> exact (plus (plus (times (times (bound_h3 m n z dm dn dz hm hn hz) (times (bound_d30 m n z dm dn dz hm hn hz) (bound_d31 m n z dm dn dz hm hn hz))) (bound_n22 m n z dm dn dz hm hn hz)) (times (times (times (times (number 2) (minus hm (number 2))) hz) literalOne) (bound_n31 m n z dm dn dz hm hn hz))) (times (times (times (minus hm (number 2)) (bound_h3 m n z dm dn dz hm hn hz)) (times (times (bound_d22 m n z dm dn dz hm hn hz) (bound_d30 m n z dm dn dz hm hn hz)) (bound_d31 m n z dm dn dz hm hn hz))) (bound_n21 m n z dm dn dz hm hn hz)))

private def node_n33 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((z*1)*(node_n32 m n z))+(((node_h3 m n z)*(((node_d30 m n z)*(node_d31 m n z))*(node_d32 m n z)))*(node_n22 m n z)))
private def grade_n33 (dm dn dz : ℕ) : ℕ :=
  (max ((dz+0)+(grade_n32 dm dn dz)) (((grade_h3 dm dn dz)+(((grade_d30 dm dn dz)+(grade_d31 dm dn dz))+(grade_d32 dm dn dz)))+(grade_n22 dm dn dz)))
private theorem bound_n33 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n33 m n z) (grade_n33 dm dn dz) := by
  unfold node_n33 grade_n33 <;> exact (plus (times (times hz literalOne) (bound_n32 m n z dm dn dz hm hn hz)) (times (times (bound_h3 m n z dm dn dz hm hn hz) (times (times (bound_d30 m n z dm dn dz hm hn hz) (bound_d31 m n z dm dn dz hm hn hz)) (bound_d32 m n z dm dn dz hm hn hz))) (bound_n22 m n z dm dn dz hm hn hz)))

private def node_n40 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((node_h4 m n z)*(((node_d31 m n z)*(node_d32 m n z))*(node_d33 m n z)))*(node_n30 m n z))
private def grade_n40 (dm dn dz : ℕ) : ℕ :=
  (((grade_h4 dm dn dz)+(((grade_d31 dm dn dz)+(grade_d32 dm dn dz))+(grade_d33 dm dn dz)))+(grade_n30 dm dn dz))
private theorem bound_n40 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n40 m n z) (grade_n40 dm dn dz) := by
  unfold node_n40 grade_n40 <;> exact (times (times (bound_h4 m n z dm dn dz hm hn hz) (times (times (bound_d31 m n z dm dn dz hm hn hz) (bound_d32 m n z dm dn dz hm hn hz)) (bound_d33 m n z dm dn dz hm hn hz))) (bound_n30 m n z dm dn dz hm hn hz))

private def node_n41 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h4 m n z)*(((node_d32 m n z)*(node_d33 m n z))*(node_d40 m n z)))*(node_n31 m n z))+((((4*(m-1))*z)*1)*(node_n40 m n z)))+((((m-1)*(node_h4 m n z))*((((node_d31 m n z)*(node_d32 m n z))*(node_d33 m n z))*(node_d40 m n z)))*(node_n30 m n z)))
private def grade_n41 (dm dn dz : ℕ) : ℕ :=
  (max (max (((grade_h4 dm dn dz)+(((grade_d32 dm dn dz)+(grade_d33 dm dn dz))+(grade_d40 dm dn dz)))+(grade_n31 dm dn dz)) ((((0+(max dm 0))+dz)+0)+(grade_n40 dm dn dz))) ((((max dm 0)+(grade_h4 dm dn dz))+((((grade_d31 dm dn dz)+(grade_d32 dm dn dz))+(grade_d33 dm dn dz))+(grade_d40 dm dn dz)))+(grade_n30 dm dn dz)))
private theorem bound_n41 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n41 m n z) (grade_n41 dm dn dz) := by
  unfold node_n41 grade_n41 <;> exact (plus (plus (times (times (bound_h4 m n z dm dn dz hm hn hz) (times (times (bound_d32 m n z dm dn dz hm hn hz) (bound_d33 m n z dm dn dz hm hn hz)) (bound_d40 m n z dm dn dz hm hn hz))) (bound_n31 m n z dm dn dz hm hn hz)) (times (times (times (times (number 4) (minus hm literalOne)) hz) literalOne) (bound_n40 m n z dm dn dz hm hn hz))) (times (times (times (minus hm literalOne) (bound_h4 m n z dm dn dz hm hn hz)) (times (times (times (bound_d31 m n z dm dn dz hm hn hz) (bound_d32 m n z dm dn dz hm hn hz)) (bound_d33 m n z dm dn dz hm hn hz)) (bound_d40 m n z dm dn dz hm hn hz))) (bound_n30 m n z dm dn dz hm hn hz)))

private def node_n42 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h4 m n z)*(((node_d33 m n z)*(node_d40 m n z))*(node_d41 m n z)))*(node_n32 m n z))+((((3*(m-2))*z)*1)*(node_n41 m n z)))+((((m-2)*(node_h4 m n z))*((((node_d32 m n z)*(node_d33 m n z))*(node_d40 m n z))*(node_d41 m n z)))*(node_n31 m n z)))
private def grade_n42 (dm dn dz : ℕ) : ℕ :=
  (max (max (((grade_h4 dm dn dz)+(((grade_d33 dm dn dz)+(grade_d40 dm dn dz))+(grade_d41 dm dn dz)))+(grade_n32 dm dn dz)) ((((0+(max dm 0))+dz)+0)+(grade_n41 dm dn dz))) ((((max dm 0)+(grade_h4 dm dn dz))+((((grade_d32 dm dn dz)+(grade_d33 dm dn dz))+(grade_d40 dm dn dz))+(grade_d41 dm dn dz)))+(grade_n31 dm dn dz)))
private theorem bound_n42 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n42 m n z) (grade_n42 dm dn dz) := by
  unfold node_n42 grade_n42 <;> exact (plus (plus (times (times (bound_h4 m n z dm dn dz hm hn hz) (times (times (bound_d33 m n z dm dn dz hm hn hz) (bound_d40 m n z dm dn dz hm hn hz)) (bound_d41 m n z dm dn dz hm hn hz))) (bound_n32 m n z dm dn dz hm hn hz)) (times (times (times (times (number 3) (minus hm (number 2))) hz) literalOne) (bound_n41 m n z dm dn dz hm hn hz))) (times (times (times (minus hm (number 2)) (bound_h4 m n z dm dn dz hm hn hz)) (times (times (times (bound_d32 m n z dm dn dz hm hn hz) (bound_d33 m n z dm dn dz hm hn hz)) (bound_d40 m n z dm dn dz hm hn hz)) (bound_d41 m n z dm dn dz hm hn hz))) (bound_n31 m n z dm dn dz hm hn hz)))

private def node_n43 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h4 m n z)*(((node_d40 m n z)*(node_d41 m n z))*(node_d42 m n z)))*(node_n33 m n z))+((((2*(m-3))*z)*1)*(node_n42 m n z)))+((((m-3)*(node_h4 m n z))*((((node_d33 m n z)*(node_d40 m n z))*(node_d41 m n z))*(node_d42 m n z)))*(node_n32 m n z)))
private def grade_n43 (dm dn dz : ℕ) : ℕ :=
  (max (max (((grade_h4 dm dn dz)+(((grade_d40 dm dn dz)+(grade_d41 dm dn dz))+(grade_d42 dm dn dz)))+(grade_n33 dm dn dz)) ((((0+(max dm 0))+dz)+0)+(grade_n42 dm dn dz))) ((((max dm 0)+(grade_h4 dm dn dz))+((((grade_d33 dm dn dz)+(grade_d40 dm dn dz))+(grade_d41 dm dn dz))+(grade_d42 dm dn dz)))+(grade_n32 dm dn dz)))
private theorem bound_n43 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n43 m n z) (grade_n43 dm dn dz) := by
  unfold node_n43 grade_n43 <;> exact (plus (plus (times (times (bound_h4 m n z dm dn dz hm hn hz) (times (times (bound_d40 m n z dm dn dz hm hn hz) (bound_d41 m n z dm dn dz hm hn hz)) (bound_d42 m n z dm dn dz hm hn hz))) (bound_n33 m n z dm dn dz hm hn hz)) (times (times (times (times (number 2) (minus hm (number 3))) hz) literalOne) (bound_n42 m n z dm dn dz hm hn hz))) (times (times (times (minus hm (number 3)) (bound_h4 m n z dm dn dz hm hn hz)) (times (times (times (bound_d33 m n z dm dn dz hm hn hz) (bound_d40 m n z dm dn dz hm hn hz)) (bound_d41 m n z dm dn dz hm hn hz)) (bound_d42 m n z dm dn dz hm hn hz))) (bound_n32 m n z dm dn dz hm hn hz)))

private def node_n44 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((z*1)*(node_n43 m n z))+(((node_h4 m n z)*((((node_d40 m n z)*(node_d41 m n z))*(node_d42 m n z))*(node_d43 m n z)))*(node_n33 m n z)))
private def grade_n44 (dm dn dz : ℕ) : ℕ :=
  (max ((dz+0)+(grade_n43 dm dn dz)) (((grade_h4 dm dn dz)+((((grade_d40 dm dn dz)+(grade_d41 dm dn dz))+(grade_d42 dm dn dz))+(grade_d43 dm dn dz)))+(grade_n33 dm dn dz)))
private theorem bound_n44 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n44 m n z) (grade_n44 dm dn dz) := by
  unfold node_n44 grade_n44 <;> exact (plus (times (times hz literalOne) (bound_n43 m n z dm dn dz hm hn hz)) (times (times (bound_h4 m n z dm dn dz hm hn hz) (times (times (times (bound_d40 m n z dm dn dz hm hn hz) (bound_d41 m n z dm dn dz hm hn hz)) (bound_d42 m n z dm dn dz hm hn hz)) (bound_d43 m n z dm dn dz hm hn hz))) (bound_n33 m n z dm dn dz hm hn hz)))

private def node_n50 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((node_h5 m n z)*((((node_d41 m n z)*(node_d42 m n z))*(node_d43 m n z))*(node_d44 m n z)))*(node_n40 m n z))
private def grade_n50 (dm dn dz : ℕ) : ℕ :=
  (((grade_h5 dm dn dz)+((((grade_d41 dm dn dz)+(grade_d42 dm dn dz))+(grade_d43 dm dn dz))+(grade_d44 dm dn dz)))+(grade_n40 dm dn dz))
private theorem bound_n50 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n50 m n z) (grade_n50 dm dn dz) := by
  unfold node_n50 grade_n50 <;> exact (times (times (bound_h5 m n z dm dn dz hm hn hz) (times (times (times (bound_d41 m n z dm dn dz hm hn hz) (bound_d42 m n z dm dn dz hm hn hz)) (bound_d43 m n z dm dn dz hm hn hz)) (bound_d44 m n z dm dn dz hm hn hz))) (bound_n40 m n z dm dn dz hm hn hz))

private def node_n51 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h5 m n z)*((((node_d42 m n z)*(node_d43 m n z))*(node_d44 m n z))*(node_d50 m n z)))*(node_n41 m n z))+((((5*(m-1))*z)*1)*(node_n50 m n z)))+((((m-1)*(node_h5 m n z))*(((((node_d41 m n z)*(node_d42 m n z))*(node_d43 m n z))*(node_d44 m n z))*(node_d50 m n z)))*(node_n40 m n z)))
private def grade_n51 (dm dn dz : ℕ) : ℕ :=
  (max (max (((grade_h5 dm dn dz)+((((grade_d42 dm dn dz)+(grade_d43 dm dn dz))+(grade_d44 dm dn dz))+(grade_d50 dm dn dz)))+(grade_n41 dm dn dz)) ((((0+(max dm 0))+dz)+0)+(grade_n50 dm dn dz))) ((((max dm 0)+(grade_h5 dm dn dz))+(((((grade_d41 dm dn dz)+(grade_d42 dm dn dz))+(grade_d43 dm dn dz))+(grade_d44 dm dn dz))+(grade_d50 dm dn dz)))+(grade_n40 dm dn dz)))
private theorem bound_n51 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n51 m n z) (grade_n51 dm dn dz) := by
  unfold node_n51 grade_n51 <;> exact (plus (plus (times (times (bound_h5 m n z dm dn dz hm hn hz) (times (times (times (bound_d42 m n z dm dn dz hm hn hz) (bound_d43 m n z dm dn dz hm hn hz)) (bound_d44 m n z dm dn dz hm hn hz)) (bound_d50 m n z dm dn dz hm hn hz))) (bound_n41 m n z dm dn dz hm hn hz)) (times (times (times (times (number 5) (minus hm literalOne)) hz) literalOne) (bound_n50 m n z dm dn dz hm hn hz))) (times (times (times (minus hm literalOne) (bound_h5 m n z dm dn dz hm hn hz)) (times (times (times (times (bound_d41 m n z dm dn dz hm hn hz) (bound_d42 m n z dm dn dz hm hn hz)) (bound_d43 m n z dm dn dz hm hn hz)) (bound_d44 m n z dm dn dz hm hn hz)) (bound_d50 m n z dm dn dz hm hn hz))) (bound_n40 m n z dm dn dz hm hn hz)))

private def node_n52 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h5 m n z)*((((node_d43 m n z)*(node_d44 m n z))*(node_d50 m n z))*(node_d51 m n z)))*(node_n42 m n z))+((((4*(m-2))*z)*1)*(node_n51 m n z)))+((((m-2)*(node_h5 m n z))*(((((node_d42 m n z)*(node_d43 m n z))*(node_d44 m n z))*(node_d50 m n z))*(node_d51 m n z)))*(node_n41 m n z)))
private def grade_n52 (dm dn dz : ℕ) : ℕ :=
  (max (max (((grade_h5 dm dn dz)+((((grade_d43 dm dn dz)+(grade_d44 dm dn dz))+(grade_d50 dm dn dz))+(grade_d51 dm dn dz)))+(grade_n42 dm dn dz)) ((((0+(max dm 0))+dz)+0)+(grade_n51 dm dn dz))) ((((max dm 0)+(grade_h5 dm dn dz))+(((((grade_d42 dm dn dz)+(grade_d43 dm dn dz))+(grade_d44 dm dn dz))+(grade_d50 dm dn dz))+(grade_d51 dm dn dz)))+(grade_n41 dm dn dz)))
private theorem bound_n52 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n52 m n z) (grade_n52 dm dn dz) := by
  unfold node_n52 grade_n52 <;> exact (plus (plus (times (times (bound_h5 m n z dm dn dz hm hn hz) (times (times (times (bound_d43 m n z dm dn dz hm hn hz) (bound_d44 m n z dm dn dz hm hn hz)) (bound_d50 m n z dm dn dz hm hn hz)) (bound_d51 m n z dm dn dz hm hn hz))) (bound_n42 m n z dm dn dz hm hn hz)) (times (times (times (times (number 4) (minus hm (number 2))) hz) literalOne) (bound_n51 m n z dm dn dz hm hn hz))) (times (times (times (minus hm (number 2)) (bound_h5 m n z dm dn dz hm hn hz)) (times (times (times (times (bound_d42 m n z dm dn dz hm hn hz) (bound_d43 m n z dm dn dz hm hn hz)) (bound_d44 m n z dm dn dz hm hn hz)) (bound_d50 m n z dm dn dz hm hn hz)) (bound_d51 m n z dm dn dz hm hn hz))) (bound_n41 m n z dm dn dz hm hn hz)))

private def node_n53 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h5 m n z)*((((node_d44 m n z)*(node_d50 m n z))*(node_d51 m n z))*(node_d52 m n z)))*(node_n43 m n z))+((((3*(m-3))*z)*1)*(node_n52 m n z)))+((((m-3)*(node_h5 m n z))*(((((node_d43 m n z)*(node_d44 m n z))*(node_d50 m n z))*(node_d51 m n z))*(node_d52 m n z)))*(node_n42 m n z)))
private def grade_n53 (dm dn dz : ℕ) : ℕ :=
  (max (max (((grade_h5 dm dn dz)+((((grade_d44 dm dn dz)+(grade_d50 dm dn dz))+(grade_d51 dm dn dz))+(grade_d52 dm dn dz)))+(grade_n43 dm dn dz)) ((((0+(max dm 0))+dz)+0)+(grade_n52 dm dn dz))) ((((max dm 0)+(grade_h5 dm dn dz))+(((((grade_d43 dm dn dz)+(grade_d44 dm dn dz))+(grade_d50 dm dn dz))+(grade_d51 dm dn dz))+(grade_d52 dm dn dz)))+(grade_n42 dm dn dz)))
private theorem bound_n53 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n53 m n z) (grade_n53 dm dn dz) := by
  unfold node_n53 grade_n53 <;> exact (plus (plus (times (times (bound_h5 m n z dm dn dz hm hn hz) (times (times (times (bound_d44 m n z dm dn dz hm hn hz) (bound_d50 m n z dm dn dz hm hn hz)) (bound_d51 m n z dm dn dz hm hn hz)) (bound_d52 m n z dm dn dz hm hn hz))) (bound_n43 m n z dm dn dz hm hn hz)) (times (times (times (times (number 3) (minus hm (number 3))) hz) literalOne) (bound_n52 m n z dm dn dz hm hn hz))) (times (times (times (minus hm (number 3)) (bound_h5 m n z dm dn dz hm hn hz)) (times (times (times (times (bound_d43 m n z dm dn dz hm hn hz) (bound_d44 m n z dm dn dz hm hn hz)) (bound_d50 m n z dm dn dz hm hn hz)) (bound_d51 m n z dm dn dz hm hn hz)) (bound_d52 m n z dm dn dz hm hn hz))) (bound_n42 m n z dm dn dz hm hn hz)))

private def node_n54 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h5 m n z)*((((node_d50 m n z)*(node_d51 m n z))*(node_d52 m n z))*(node_d53 m n z)))*(node_n44 m n z))+((((2*(m-4))*z)*1)*(node_n53 m n z)))+((((m-4)*(node_h5 m n z))*(((((node_d44 m n z)*(node_d50 m n z))*(node_d51 m n z))*(node_d52 m n z))*(node_d53 m n z)))*(node_n43 m n z)))
private def grade_n54 (dm dn dz : ℕ) : ℕ :=
  (max (max (((grade_h5 dm dn dz)+((((grade_d50 dm dn dz)+(grade_d51 dm dn dz))+(grade_d52 dm dn dz))+(grade_d53 dm dn dz)))+(grade_n44 dm dn dz)) ((((0+(max dm 0))+dz)+0)+(grade_n53 dm dn dz))) ((((max dm 0)+(grade_h5 dm dn dz))+(((((grade_d44 dm dn dz)+(grade_d50 dm dn dz))+(grade_d51 dm dn dz))+(grade_d52 dm dn dz))+(grade_d53 dm dn dz)))+(grade_n43 dm dn dz)))
private theorem bound_n54 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n54 m n z) (grade_n54 dm dn dz) := by
  unfold node_n54 grade_n54 <;> exact (plus (plus (times (times (bound_h5 m n z dm dn dz hm hn hz) (times (times (times (bound_d50 m n z dm dn dz hm hn hz) (bound_d51 m n z dm dn dz hm hn hz)) (bound_d52 m n z dm dn dz hm hn hz)) (bound_d53 m n z dm dn dz hm hn hz))) (bound_n44 m n z dm dn dz hm hn hz)) (times (times (times (times (number 2) (minus hm (number 4))) hz) literalOne) (bound_n53 m n z dm dn dz hm hn hz))) (times (times (times (minus hm (number 4)) (bound_h5 m n z dm dn dz hm hn hz)) (times (times (times (times (bound_d44 m n z dm dn dz hm hn hz) (bound_d50 m n z dm dn dz hm hn hz)) (bound_d51 m n z dm dn dz hm hn hz)) (bound_d52 m n z dm dn dz hm hn hz)) (bound_d53 m n z dm dn dz hm hn hz))) (bound_n43 m n z dm dn dz hm hn hz)))

private def node_n55 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((z*1)*(node_n54 m n z))+(((node_h5 m n z)*(((((node_d50 m n z)*(node_d51 m n z))*(node_d52 m n z))*(node_d53 m n z))*(node_d54 m n z)))*(node_n44 m n z)))
private def grade_n55 (dm dn dz : ℕ) : ℕ :=
  (max ((dz+0)+(grade_n54 dm dn dz)) (((grade_h5 dm dn dz)+(((((grade_d50 dm dn dz)+(grade_d51 dm dn dz))+(grade_d52 dm dn dz))+(grade_d53 dm dn dz))+(grade_d54 dm dn dz)))+(grade_n44 dm dn dz)))
private theorem bound_n55 (m n z : ℂ[X]) (dm dn dz : ℕ)
    (hm : BD m dm) (hn : BD n dn) (hz : BD z dz) :
    BD (node_n55 m n z) (grade_n55 dm dn dz) := by
  unfold node_n55 grade_n55 <;> exact (plus (times (times hz literalOne) (bound_n54 m n z dm dn dz hm hn hz)) (times (times (bound_h5 m n z dm dn dz hm hn hz) (times (times (times (times (bound_d50 m n z dm dn dz hm hn hz) (bound_d51 m n z dm dn dz hm hn hz)) (bound_d52 m n z dm dn dz hm hn hz)) (bound_d53 m n z dm dn dz hm hn hz)) (bound_d54 m n z dm dn dz hm hn hz))) (bound_n44 m n z dm dn dz hm hn hz)))

set_option maxHeartbeats 2200000 in
private theorem forward_eq_node {R : Type*} [CommRing R] (m n z : R) :
    forwardNumerator m n z = node_n55 m n z := by rfl

private theorem horner_bd (x : ℂ[X]) (c : Dim → ℂ[X]) {dx da : ℕ}
    (hx : BD x dx) (hc : ∀ i, BD (c i) da) : BD (horner x c) (10*dx+da) := by
  let v0 := c 10
  have h0 : BD v0 (0*dx+da) := by simpa [v0] using hc 10
  let v1 := c 9+x*v0
  have h1 : BD v1 (1*dx+da) := by
    have g := plus (hc 9) (times hx h0)
    exact g.trans (by omega)
  let v2 := c 8+x*v1
  have h2 : BD v2 (2*dx+da) := by
    have g := plus (hc 8) (times hx h1)
    exact g.trans (by omega)
  let v3 := c 7+x*v2
  have h3 : BD v3 (3*dx+da) := by
    have g := plus (hc 7) (times hx h2)
    exact g.trans (by omega)
  let v4 := c 6+x*v3
  have h4 : BD v4 (4*dx+da) := by
    have g := plus (hc 6) (times hx h3)
    exact g.trans (by omega)
  let v5 := c 5+x*v4
  have h5 : BD v5 (5*dx+da) := by
    have g := plus (hc 5) (times hx h4)
    exact g.trans (by omega)
  let v6 := c 4+x*v5
  have h6 : BD v6 (6*dx+da) := by
    have g := plus (hc 4) (times hx h5)
    exact g.trans (by omega)
  let v7 := c 3+x*v6
  have h7 : BD v7 (7*dx+da) := by
    have g := plus (hc 3) (times hx h6)
    exact g.trans (by omega)
  let v8 := c 2+x*v7
  have h8 : BD v8 (8*dx+da) := by
    have g := plus (hc 2) (times hx h7)
    exact g.trans (by omega)
  let v9 := c 1+x*v8
  have h9 : BD v9 (9*dx+da) := by
    have g := plus (hc 1) (times hx h8)
    exact g.trans (by omega)
  let v10 := c 0+x*v9
  have h10 : BD v10 (10*dx+da) := by
    have g := plus (hc 0) (times hx h9)
    exact g.trans (by omega)
  exact h10

private theorem value_bd (x y t : ℂ[X]) {dx dy dt : ℕ} (hx : BD x dx) (hy : BD y dy) (ht : BD t dt) :
    BD (value (fun a : ℤ => (a : ℂ[X])) x y t) (10*(dx+dy+dt)) := by
  have base (i j k : Dim) : BD (lookup raw i j k : ℂ[X]) 0 := by simp [BD]
  have byy (i k : Dim) := horner_bd y (fun j => (lookup raw i j k : ℂ[X])) hy (fun j => base i j k)
  have bxx (k : Dim) := horner_bd x _ hx (fun i => byy i k)
  have g := horner_bd t _ ht bxx
  exact g.trans (by omega)

private theorem degree_keep (i : ℕ) : max i 0 ≤ i := by omega
private theorem degree_scalar (i : ℕ) : 0+i ≤ i := (Nat.zero_add i).le
private theorem degree_fivefold (i : ℕ) : i+i+i+i+i ≤ 5*i := by omega

private theorem difference_bd (x y t : ℂ[X]) {dx dy dt : ℕ}
    (hx : BD x dx) (hy : BD y dy) (ht : BD t dt) :
    BD (difference x y t) (max (grade_n55 dx dy (dx+dy+dt)) (5*dy+5*(dx+dy)+10*(dx+dy+dt))) := by
  let m := x+5
  let n := y+5
  let q := m*n
  have hm : BD m dx := (plus hx (number 5)).trans (degree_keep dx)
  have hn : BD n dy := (plus hy (number 5)).trans (degree_keep dy)
  have hq : BD q (dx+dy) := times hm hn
  have h5t : BD (5*t) dt := (times (number 5) ht).trans (degree_scalar dt)
  have hv := value_bd x y (5*t) hx hy h5t
  have hh1 : BD (n-1) dy := (minus hn literalOne).trans (degree_keep dy)
  have hh2 : BD (n-2) dy := (minus hn (number 2)).trans (degree_keep dy)
  have hh3 : BD (n-3) dy := (minus hn (number 3)).trans (degree_keep dy)
  have hh4 : BD (n-4) dy := (minus hn (number 4)).trans (degree_keep dy)
  have hhor : BD (horizon n) (5*dy) :=
    (times (times (times (times hh4 hh3) hh2) hh1) hn).trans (degree_fivefold dy)
  have hp : BD (q*q*q*q*q) (5*(dx+dy)) := (times (times (times (times hq hq) hq) hq) hq).trans (degree_fivefold (dx+dy))
  have hfor : BD (forwardNumerator m n (q*t)) (grade_n55 dx dy (dx+dy+dt)) := by
    rw [forward_eq_node]
    exact bound_n55 m n (q*t) dx dy (dx+dy+dt) hm hn (times hq ht)
  have hleft : BD (9765625*forwardNumerator m n (q*t)) (grade_n55 dx dy (dx+dy+dt)) :=
    (times (number 9765625) hfor).trans (degree_scalar _)
  exact minus hleft (times (times hhor hp) hv)

theorem degree_m (m n z : ℂ) :
    (difference X (C n) (C z)).natDegree ≤ 15 := by
  have grade : max (grade_n55 1 0 (1+0+0))
      (5*0+5*(1+0)+10*(1+0+0)) = 15 := by decide +kernel
  rw [← grade]
  exact difference_bd X (C n) (C z) (dx:=1) (dy:=0) (dt:=0)
    (by simp [BD]) (by simp [BD]) (by simp [BD])

theorem degree_n (m n z : ℂ) :
    (difference (C m) X (C z)).natDegree ≤ 20 := by
  have grade : max (grade_n55 0 1 (0+1+0))
      (5*1+5*(0+1)+10*(0+1+0)) = 20 := by decide +kernel
  rw [← grade]
  exact difference_bd (C m) X (C z) (dx:=0) (dy:=1) (dt:=0)
    (by simp [BD]) (by simp [BD]) (by simp [BD])

theorem degree_z (m n z : ℂ) :
    (difference (C m) (C n) X).natDegree ≤ 15 := by
  have grade : max (grade_n55 0 0 (0+0+1))
      (5*0+5*(0+0)+10*(0+0+1)) = 15 := by decide +kernel
  rw [← grade]
  exact difference_bd (C m) (C n) X (dx:=0) (dy:=0) (dt:=1)
    (by simp [BD]) (by simp [BD]) (by simp [BD])

end WastlundRankFiveNodeGrades

import Mathlib

namespace Erdos132.TwoGradeRankDepth

def gram3 {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  a*b*c + 2*d*e*f - a*f^2 - b*e^2 - c*d^2

theorem gram_factor {R : Type*} [CommRing R] (s u v w x y z : R) :
    gram3 (s*u) (s*v) w (s*x) y z =
      s*(s*u*v*w + 2*x*y*z - u*z^2 - v*y^2 - s*w*x^2) := by
  unfold gram3
  ring

/-- A repeated residue vector must have deeper norm when the other high
vector pairs nontrivially with the low vector. No discreteness or residue
degree assumption is needed. -/
theorem deeper_norm {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    (φ : R →+* F) (s u v w x y z : R)
    (hs : s ≠ 0) (hs0 : φ s = 0) (hy : φ y = 0) (hz : φ z ≠ 0)
    (hdet : gram3 (s*u) (s*v) w (s*x) y z = 0) :
    φ u = 0 := by
  rw [gram_factor] at hdet
  have hh := (mul_eq_zero.mp hdet).resolve_left hs
  have hm := congrArg φ hh
  have hp : φ u * (φ z)^2 = 0 := by
    simpa [hs0,hy] using hm
  exact (mul_eq_zero.mp hp).resolve_right (pow_ne_zero 2 hz)

/-- Twice-anchored Gram: the three internal squared lengths are s*u,s*v,s*q.
The three external squared lengths are t,tq,tr. -/
theorem triangle_depth {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    (φ : R →+* F) (s u v q t tq tr : R)
    (hs : s ≠ 0) (hs0 : φ s = 0) (h2 : φ 2 ≠ 0)
    (heq : φ t = φ tq) (hne : φ t ≠ φ tr)
    (hdet : gram3 (2*(s*u)) (2*(s*v)) (2*t)
      (s*u+s*v-s*q) (s*u+t-tq) (s*v+t-tr) = 0) :
    φ u = 0 := by
  have hy : φ (s*u+t-tq)=0 := by simp [hs0,heq]
  have hz : φ (s*v+t-tr)≠0 := by simpa [hs0] using sub_ne_zero.mpr hne
  have hdet' : gram3 (s*(2*u)) (s*(2*v)) (2*t)
      (s*(u+v-q)) (s*u+t-tq) (s*v+t-tr) = 0 := by
    convert hdet using 1 <;> ring
  have hh := deeper_norm φ s (2*u) (2*v) (2*t) (u+v-q)
    (s*u+t-tq) (s*v+t-tr) hs hs0 hy hz hdet'
  rw [map_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left h2

/-- Only the two anchor fibers have a minimum-grade edge between them. -/
def low (a b : Fin 3) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 0)

theorem low_self : ∀ k : Fin 3, low k k = false := by decide

theorem choose_witness : ∀ k : Fin 3, ∃ a b : Fin 3,
    low k a = false ∧ low k b ≠ low a b := by decide

theorem bool_separate {F : Type*} [Field F] (a b : Bool) (h : a ≠ b) :
    (if a then (1:F) else 0) ≠ (if b then 1 else 0) := by
  cases a <;> cases b <;> simp_all

/-- Finite configuration statement with exact Gram and valuation hypotheses.
The map c records the three occupied corners; d is squared distance and
scaled divides every nonminimum-grade distance by s. -/
theorem repeated_fiber_depth {ι R F : Type*} [CommRing R] [IsDomain R] [Field F]
    (φ : R →+* F) (s : R) (c : ι → Fin 3) (d scaled : ι → ι → R)
    (hs : s ≠ 0) (hs0 : φ s = 0) (h2 : φ 2 ≠ 0)
    (hsurj : Function.Surjective c)
    (hres : ∀ i j, φ (d i j) = if low (c i) (c j) then 1 else 0)
    (hscale : ∀ i j, low (c i) (c j) = false → d i j = s * scaled i j)
    (hdet : ∀ p q r t, gram3 (2*d p q) (2*d p r) (2*d p t)
      (d p q+d p r-d q r) (d p q+d p t-d q t)
      (d p r+d p t-d r t) = 0)
    (p q : ι) (hpq : c p = c q) :
    φ (scaled p q) = 0 := by
  obtain ⟨a,b,ha,hb⟩ := choose_witness (c p)
  obtain ⟨r,hr⟩ := hsurj a
  obtain ⟨t,ht⟩ := hsurj b
  have h1 : low (c p) (c q) = false := by rw [← hpq]; exact low_self _
  have h2' : low (c p) (c r) = false := by rw [hr]; exact ha
  have h3 : low (c q) (c r) = false := by rw [← hpq,hr]; exact ha
  have heq : φ (d p t) = φ (d q t) := by rw [hres p t,hres q t,hpq]
  have hne : φ (d p t) ≠ φ (d r t) := by
    rw [hres p t,hres r t,hr,ht]
    exact bool_separate _ _ hb
  have hd := hdet p q r t
  rw [hscale p q h1,hscale p r h2',hscale q r h3] at hd
  exact triangle_depth φ s (scaled p q) (scaled p r) (scaled q r)
    (d p t) (d q t) (d r t) hs hs0 h2 heq hne hd

/-- If the divided high labels are all units off the diagonal, each corner
contains just one original index. -/
theorem two_grade_card {ι R F : Type*} [Fintype ι] [CommRing R] [IsDomain R] [Field F]
    (φ : R →+* F) (s : R) (c : ι → Fin 3) (d scaled : ι → ι → R)
    (hs : s ≠ 0) (hs0 : φ s = 0) (h2 : φ 2 ≠ 0)
    (hsurj : Function.Surjective c)
    (hres : ∀ i j, φ (d i j) = if low (c i) (c j) then 1 else 0)
    (hscale : ∀ i j, low (c i) (c j) = false → d i j = s * scaled i j)
    (hdet : ∀ p q r t, gram3 (2*d p q) (2*d p r) (2*d p t)
      (d p q+d p r-d q r) (d p q+d p t-d q t)
      (d p r+d p t-d r t) = 0)
    (hunit : ∀ i j, i ≠ j → low (c i) (c j) = false → φ (scaled i j) ≠ 0) :
    Fintype.card ι ≤ 3 := by
  have hi : Function.Injective c := by
    intro i j hij
    by_contra hn
    have hl : low (c i) (c j)=false := by rw [← hij]; exact low_self _
    exact hunit i j hn hl (repeated_fiber_depth φ s c d scaled hs hs0 h2
      hsurj hres hscale hdet i j hij)
  simpa using Fintype.card_le_of_injective c hi

/-- The deeper-fiber condition permits a three-stage bound without assuming
a second rank-two quotient. -/
theorem fiber_sum {ι : Type*} [Fintype ι] (c : ι → Fin 3) (H : ℕ)
    (h : ∀ k : Fin 3, (Finset.univ.filter (fun i => c i=k)).card ≤ H) :
    Fintype.card ι ≤ 3*H := by
  classical
  let A := Finset.univ.filter (fun i => c i=0)
  let B := Finset.univ.filter (fun i => c i=1)
  let C := Finset.univ.filter (fun i => c i=2)
  have hall : A ∪ B ∪ C = Finset.univ := by
    ext i
    have hc : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 := by decide
    rcases hc (c i) with hi | hi | hi <;> simp [A,B,C,hi]
  have ha : A.card ≤ H := h 0
  have hb : B.card ≤ H := h 1
  have hc : C.card ≤ H := h 2
  have hab := Finset.card_union_add_card_inter A B
  have habc := Finset.card_union_add_card_inter (A ∪ B) C
  rw [hall,Finset.card_univ] at habc
  omega

end Erdos132.TwoGradeRankDepth

#print axioms Erdos132.TwoGradeRankDepth.gram_factor
#print axioms Erdos132.TwoGradeRankDepth.deeper_norm
#print axioms Erdos132.TwoGradeRankDepth.triangle_depth
#print axioms Erdos132.TwoGradeRankDepth.low_self
#print axioms Erdos132.TwoGradeRankDepth.choose_witness
#print axioms Erdos132.TwoGradeRankDepth.bool_separate
#print axioms Erdos132.TwoGradeRankDepth.repeated_fiber_depth
#print axioms Erdos132.TwoGradeRankDepth.two_grade_card
#print axioms Erdos132.TwoGradeRankDepth.fiber_sum

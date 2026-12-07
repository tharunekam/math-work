import Mathlib

namespace Erdos132.SplitEqualStep
abbrev Z := ZMod 16

/-- Odd residues have exactly two possibilities modulo four. -/
theorem odd_cases (a b : Z) (ha : 8*a=8) (hb : 8*b=8) :
    4*a=4*b ∨ 4*a= -(4*b) := by
  have h : ∀ x y : Z, 8*x=8 → 8*y=8 →
      4*x=4*y ∨ 4*x= -(4*y) := by decide
  exact h a b ha hb

theorem odd_square (a : Z) (h : 8*a=8) : 4*a*a=4 := by
  have h' : ∀ x : Z, 8*x=8 → 4*x*x=4 := by decide
  exact h' a h

theorem odd_neg (a : Z) (h : 8*a=8) : 8*(-a)=8 := by
  have h' : ∀ x : Z, 8*x=8 → 8*(-x)=8 := by decide
  exact h' a h

/-- Equal unit products propagate congruence in the other coordinate. -/
theorem other_congruence (a b c d : Z) (ha : 8*a=8) (hc : 8*c=8)
    (hp : a*b=c*d) (h : 4*a=4*c) : 4*b=4*d := by
  calc
    4*b = (4*a*a)*b := by rw [odd_square a ha]
    _ = a*(4*(a*b)) := by ring
    _ = a*(4*(c*d)) := by rw [hp]
    _ = (4*a)*(c*d) := by ring
    _ = (4*c)*(c*d) := by rw [h]
    _ = (4*c*c)*d := by ring
    _ = 4*d := by rw [odd_square c hc]

/-- Two oriented consecutive steps must agree modulo four unless
their two-step displacement is zero in both coordinates modulo four. -/
theorem consecutive (a b c d : Z) (ha : 8*a=8) (hc : 8*c=8)
    (hp : a*b=c*d)
    (sep : ¬ (4*(a+c)=0 ∧ 4*(b+d)=0)) :
    4*a=4*c ∧ 4*b=4*d := by
  rcases odd_cases a c ha hc with h|h
  · exact ⟨h,other_congruence a b c d ha hc hp h⟩
  · exfalso
    have hn : 4*a=4*(-c) := by simpa only [mul_neg] using h
    have hn' : 4*b=4*(-d) :=
      other_congruence a b (-c) (-d) ha (odd_neg c hc)
        (by simpa only [neg_mul_neg] using hp) hn
    apply sep
    constructor
    · linear_combination h
    · rw [mul_neg] at hn'
      linear_combination hn'

/-- Four congruent oriented increments close modulo four. -/
theorem four_steps (a b c d : Z) (hb : 4*a=4*b)
    (hc : 4*a=4*c) (hd : 4*a=4*d) : 4*(a+b+c+d)=0 := by
  calc
    4*(a+b+c+d) = 4*a+4*b+4*c+4*d := by ring
    _ = 4*a+4*a+4*a+4*a := by rw [←hb,←hc,←hd]
    _ = (16 : Z)*a := by ring
    _ = 0 := by have h : (16 : Z)=0 := by decide
                rw [h,zero_mul]

theorem four_annihilates_product (u v : Z) (hu : 4*u=0) (hv : 4*v=0) :
    u*v=0 := by
  have h : ∀ x y : Z, 4*x=0 → 4*y=0 → x*y=0 := by decide
  exact h u v hu hv

/-- For equal products and congruent odd chart directions, the
mixed expression is determined modulo sixteen. -/
theorem mixed (a b c d : Z) (hp : a*b=c*d)
    (hx : 4*a=4*c) (hy : 4*b=4*d) : a*d+b*c=2*a*b := by
  have h := four_annihilates_product (a-c) (b-d)
    (by linear_combination hx) (by linear_combination hy)
  linear_combination -h - hp

/-- Four equal-product increments all congruent modulo four
cannot close in both coordinates, if the first product is odd. -/
theorem no_four_cycle (a b c d e f g h : Z)
    (ha : 8*a=8) (hb : 8*b=8)
    (p1 : a*b=c*d) (p2 : a*b=e*f) (p3 : a*b=g*h)
    (x1 : 4*a=4*c) (x2 : 4*a=4*e) (x3 : 4*a=4*g)
    (y1 : 4*b=4*d) (y2 : 4*b=4*f) (y3 : 4*b=4*h)
    (sx : a+c+e+g=0) (sy : b+d+f+h=0) : False := by
  have m1 := mixed a b c d p1 x1 y1
  have m2 := mixed a b e f p2 x2 y2
  have m3 := mixed a b g h p3 x3 y3
  have hz : 8*(a*b)=0 := by linear_combination a*sy+b*sx-m1-m2-m3
  have hu : 8*(a*b)=8 := by calc
    8*(a*b) = (8*a)*b := by ring
    _ = 8 := by rw [ha,hb]
  have ne : (8 : Z)≠0 := by decide
  exact ne (hu.symm.trans hz)

/-- Among three odd chart directions two agree modulo four. -/
theorem odd_three (a b c : Z) (ha : 8*a=8) (hb : 8*b=8)
    (hc : 8*c=8) : 4*a=4*b ∨ 4*a=4*c ∨ 4*b=4*c := by
  rcases odd_cases a b ha hb with h|h
  · exact Or.inl h
  rcases odd_cases a c ha hc with j|j
  · exact Or.inr (Or.inl j)
  · exact Or.inr (Or.inr (by linear_combination j-h))

/-- On components with one to four vertices and at most v-1 edges,
the total number of edges is bounded by three quarters of the sites. -/
theorem component_budget {T : Type*} (S : Finset T) (v m : T → ℕ)
    (pos : ∀ t∈S, 1≤v t) (small : ∀ t∈S, v t≤4)
    (tree : ∀ t∈S, m t+1≤v t) :
    4*(∑ t∈S,m t)≤3*(∑ t∈S,v t) := by
  classical
  calc
    4*(∑ t∈S,m t) = ∑ t∈S,4*m t := by rw [Finset.mul_sum]
    _ ≤ ∑ t∈S,3*v t := Finset.sum_le_sum (fun t ht => by
      have a := pos t ht
      have b := small t ht
      have c := tree t ht
      omega)
    _ = 3*(∑ t∈S,v t) := by rw [Finset.mul_sum]

end Erdos132.SplitEqualStep

#print axioms Erdos132.SplitEqualStep.odd_cases
#print axioms Erdos132.SplitEqualStep.odd_square
#print axioms Erdos132.SplitEqualStep.odd_neg
#print axioms Erdos132.SplitEqualStep.other_congruence
#print axioms Erdos132.SplitEqualStep.consecutive
#print axioms Erdos132.SplitEqualStep.four_steps
#print axioms Erdos132.SplitEqualStep.four_annihilates_product
#print axioms Erdos132.SplitEqualStep.mixed
#print axioms Erdos132.SplitEqualStep.no_four_cycle
#print axioms Erdos132.SplitEqualStep.odd_three
#print axioms Erdos132.SplitEqualStep.component_budget

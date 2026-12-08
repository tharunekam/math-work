import Mathlib

namespace Erdos132.UnitGradeRank

theorem line_trace {F : Type*} [CommRing F] (h3 : (3:F)=0) (x y : F) :
    x*y+(x-1)*(y-1)+(x+1)*(y+1) = -1 := by
  linear_combination (x*y+1)*h3

/-- Orthogonal to the unit diagonal and zero split norm forces zero. -/
theorem zero_of_split_and_sum {F : Type*} [Field F] (x y : F)
    (hprod : x*y=0) (hsum : x+y=0) : x=0 ∧ y=0 := by
  rcases mul_eq_zero.mp hprod with h | h
  · exact ⟨h, by linear_combination hsum-h⟩
  · exact ⟨by linear_combination hsum-h, h⟩

/-- If the split norm to each of the three points on the prime-field unit line
is zero or one, the point belongs to that line's three-point support. -/
theorem unit_line_capture {F : Type*} [Field F] (h3 : (3:F)=0) (x y : F)
    (h0 : x*y=0 ∨ x*y=1)
    (h1 : (x-1)*(y-1)=0 ∨ (x-1)*(y-1)=1)
    (h2 : (x+1)*(y+1)=0 ∨ (x+1)*(y+1)=1) :
    (x=0 ∧ y=0) ∨ (x=1 ∧ y=1) ∨ (x= -1 ∧ y= -1) := by
  have ht := line_trace h3 x y
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rw [h0,h1,h2] at ht
  · have hh : (1:F)=0 := by linear_combination ht
    exact False.elim (one_ne_zero hh)
  · have hh : (1:F)=0 := by linear_combination h3-ht
    exact False.elim (one_ne_zero hh)
  · have hh : (1:F)=0 := by linear_combination h3-ht
    exact False.elim (one_ne_zero hh)
  · have hs : x+y=0 := by linear_combination h0-h1
    exact Or.inl (zero_of_split_and_sum x y h0 hs)
  · have hh : (1:F)=0 := by linear_combination h3-ht
    exact False.elim (one_ne_zero hh)
  · have hs : (x-1)+(y-1)=0 := by linear_combination h0-h1
    have hz := zero_of_split_and_sum (x-1) (y-1) h1 hs
    exact Or.inr (Or.inl ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩)
  · have hs : (x+1)+(y+1)=0 := by linear_combination h2-h0
    have hz := zero_of_split_and_sum (x+1) (y+1) h2 hs
    exact Or.inr (Or.inr ⟨by linear_combination hz.1, by linear_combination hz.2⟩)
  · have hh : (1:F)=0 := by linear_combination ht-h3
    exact False.elim (one_ne_zero hh)

/-- A third point at unit norm from both 0 and (1,1) is (-1,-1). -/
theorem third_unit_point {F : Type*} [Field F] (h3 : (3:F)=0) (x y : F)
    (h0 : x*y=1) (h1 : (x-1)*(y-1)=1) : x= -1 ∧ y= -1 := by
  have hs : x+y=1 := by linear_combination h0-h1
  have hp : (x+1)*(x+1)=0 := by linear_combination x*hs-h0+x*h3
  have hx : x+1=0 := (mul_eq_zero.mp hp).elim id id
  exact ⟨by linear_combination hx, by linear_combination hs-hx+h3⟩

theorem split_line_collinear {F : Type*} [CommRing F] (x y u v : F)
    (hx : x=y) (hu : u=v) : x*v-y*u=0 := by rw [hx,hu]; ring

theorem rank_two_singleton_and_five (n a b : ℕ)
    (h : n ≤ a*b) (ha : a ≤ 2) (hb : b ≤ 5) : n ≤ 10 := by
  exact h.trans (Nat.mul_le_mul ha hb)


/-- Squared norm in a split binary chart. -/
def splitNorm {F : Type*} [CommRing F] (p q : F × F) : F :=
  (p.1-q.1)*(p.2-q.2)

/-- Division-free normalization of a pair at unit norm. -/
def unitChart {F : Type*} [CommRing F] (a b p : F × F) : F × F :=
  ((p.1-a.1)*(b.2-a.2), (p.2-a.2)*(b.1-a.1))

theorem chart_norm {F : Type*} [CommRing F] (a b p q : F × F)
    (hab : splitNorm b a=1) :
    splitNorm (unitChart a b p) (unitChart a b q)=splitNorm p q := by
  unfold splitNorm unitChart at *
  dsimp
  linear_combination ((p.1-q.1)*(p.2-q.2))*hab

theorem chart_first {F : Type*} [CommRing F] (a b : F × F) :
    unitChart a b a=(0,0) := by
  simp [unitChart]

theorem chart_second {F : Type*} [CommRing F] (a b : F × F)
    (hab : splitNorm b a=1) : unitChart a b b=(1,1) := by
  have h : (b.1-a.1)*(b.2-a.2)=1 := hab
  apply Prod.ext
  · exact h
  · change (b.2-a.2)*(b.1-a.1)=1
    rw [mul_comm]
    exact h

/-- Actual split-chart application, not merely a normalized three-point
identity. A unit triangle forces every anchored two-column minor to vanish. -/
theorem unit_triangle_all_minors {F : Type*} [Field F] {ι : Type*}
    (h3 : (3:F)=0) (A : ι → F × F) (a b c : ι)
    (hab : splitNorm (A b) (A a)=1)
    (hca : splitNorm (A c) (A a)=1)
    (hcb : splitNorm (A c) (A b)=1)
    (hpal : ∀ i j, splitNorm (A i) (A j)=0 ∨ splitNorm (A i) (A j)=1) :
    ∀ i j,
      ((A i).1-(A a).1)*((A j).2-(A a).2) -
      ((A i).2-(A a).2)*((A j).1-(A a).1)=0 := by
  let C : ι → F × F := fun i => unitChart (A a) (A b) (A i)
  have hn (i j : ι) : splitNorm (C i) (C j)=splitNorm (A i) (A j) :=
    chart_norm (A a) (A b) (A i) (A j) hab
  have hpa : C a=(0,0) := chart_first (A a) (A b)
  have hpb : C b=(1,1) := chart_second (A a) (A b) hab
  have hpc0 : (C c).1*(C c).2=1 := by
    have h := (hn c a).trans hca
    simpa [splitNorm,hpa] using h
  have hpc1 : ((C c).1-1)*((C c).2-1)=1 := by
    have h := (hn c b).trans hcb
    simpa [splitNorm,hpb] using h
  have hc := third_unit_point h3 (C c).1 (C c).2 hpc0 hpc1
  have hpc : C c=(-1,-1) := Prod.ext hc.1 hc.2
  have hd (i : ι) : (C i).1=(C i).2 := by
    have ha := hpal i a
    have hb := hpal i b
    have hc' := hpal i c
    rw [← hn i a] at ha
    rw [← hn i b] at hb
    rw [← hn i c] at hc'
    have h0 : (C i).1*(C i).2=0 ∨ (C i).1*(C i).2=1 := by
      simpa [splitNorm,hpa] using ha
    have h1 : ((C i).1-1)*((C i).2-1)=0 ∨
        ((C i).1-1)*((C i).2-1)=1 := by
      simpa [splitNorm,hpb] using hb
    have h2 : ((C i).1+1)*((C i).2+1)=0 ∨
        ((C i).1+1)*((C i).2+1)=1 := by
      simpa [splitNorm,hpc,sub_neg_eq_add] using hc'
    rcases unit_line_capture h3 (C i).1 (C i).2 h0 h1 h2 with h | h | h
    · exact h.1.trans h.2.symm
    · exact h.1.trans h.2.symm
    · exact h.1.trans h.2.symm
  intro i j
  have hm := split_line_collinear (C i).1 (C i).2 (C j).1 (C j).2 (hd i) (hd j)
  dsimp [C,unitChart] at hm
  unfold splitNorm at hab
  linear_combination hm -
    (((A i).1-(A a).1)*((A j).2-(A a).2) -
      ((A i).2-(A a).2)*((A j).1-(A a).1))*hab

theorem rank_two_no_unit_triangle {F : Type*} [Field F] {ι : Type*}
    (h3 : (3:F)=0) (A : ι → F × F) (a b c : ι)
    (hab : splitNorm (A b) (A a)=1)
    (hca : splitNorm (A c) (A a)=1)
    (hcb : splitNorm (A c) (A b)=1)
    (hpal : ∀ i j, splitNorm (A i) (A j)=0 ∨ splitNorm (A i) (A j)=1)
    (hrank : ∃ i j,
      ((A i).1-(A a).1)*((A j).2-(A a).2) -
      ((A i).2-(A a).2)*((A j).1-(A a).1) ≠ 0) : False := by
  obtain ⟨i,j,hij⟩ := hrank
  exact hij (unit_triangle_all_minors h3 A a b c hab hca hcb hpal i j)

end Erdos132.UnitGradeRank

#print axioms Erdos132.UnitGradeRank.line_trace
#print axioms Erdos132.UnitGradeRank.zero_of_split_and_sum
#print axioms Erdos132.UnitGradeRank.unit_line_capture
#print axioms Erdos132.UnitGradeRank.third_unit_point
#print axioms Erdos132.UnitGradeRank.split_line_collinear
#print axioms Erdos132.UnitGradeRank.rank_two_singleton_and_five
#print axioms Erdos132.UnitGradeRank.chart_norm
#print axioms Erdos132.UnitGradeRank.chart_first
#print axioms Erdos132.UnitGradeRank.chart_second
#print axioms Erdos132.UnitGradeRank.unit_triangle_all_minors
#print axioms Erdos132.UnitGradeRank.rank_two_no_unit_triangle

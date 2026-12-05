import IrrationalChartTriples
import ScaledMoments

namespace Erdos132.Seven
open Erdos132.PlanarGram

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem sqrt3_root_gt_three (x : ℝ) (hx : 1 < x) (hm : x^2-4*x+1=0) : 3<x := by
  by_contra! h
  have hp : 0 ≤ x*(3-x) := mul_nonneg (by linarith) (sub_nonneg.mpr h)
  nlinarith only [hp,hm,hx]

theorem golden_root_gt_two (x : ℝ) (hx : 1 < x) (hm : x^2-3*x+1=0) : 2<x := by
  by_contra! h
  have hp : 0 ≤ x*(2-x) := mul_nonneg (by linarith) (sub_nonneg.mpr h)
  nlinarith only [hp,hm,hx]

/-- Normalize the squared distance to the third anchor before applying the
code-injectivity lemma. Two matching chart coordinates suffice. -/
theorem chart_difference_injective (o u v z t : Plane)
    (hdet : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2 ≠ 0)
    (hp : sqDist o z-sqDist u z=sqDist o t-sqDist u t)
    (hq : sqDist o z-sqDist v z=sqDist o t-sqDist v t) : z=t := by
  have h := pair_residual o u v z t
  have hp' : ipCode (sqDist o u) (sqDist o z) (sqDist u z) -
      ipCode (sqDist o u) (sqDist o t) (sqDist u t) = 0 := by
    unfold ipCode
    linarith only [hp]
  have hq' : ipCode (sqDist o v) (sqDist o z) (sqDist v z) -
      ipCode (sqDist o v) (sqDist o t) (sqDist v t) = 0 := by
    unfold ipCode
    linarith only [hq]
  rw [hp',hq'] at h
  have h0 : (4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2) *
      sqDist z t = 0 := by
    unfold residual at h
    linear_combination -h
  have hz := (mul_eq_zero.mp h0).resolve_left hdet
  have hd : dist z t ^ 2 = 0 := by simpa only [sqDist] using hz
  exact dist_eq_zero.mp ((sq_eq_zero_iff).mp hd)


/-- The adjacent irrational mask cannot accommodate three distinct extensions. -/
theorem sqrt3_adjacent_seven_impossible (o u v w : Plane) (x y : ℝ)
    (hx : 1 < x) (hy : x < y) (hm : x^2-4*x+1=0)
    (hou : sqDist o u=1) (hov : sqDist o v=1) (huv : sqDist u v=1)
    (how : sqDist o w=1) (huw : sqDist u w=x) (hvw : sqDist v w=x)
    (p : Fin 3 → Plane) (hinj : Function.Injective p)
    (cross : ∀ i, ∀ q ∈ ([o,u,v,w] : List Plane),
      sqDist q (p i)=1 ∨ sqDist q (p i)=x ∨ sqDist q (p i)=y)
    (inside : ∀ i j, i≠j → sqDist (p i) (p j)=1 ∨
      sqDist (p i) (p j)=x ∨ sqDist (p i) (p j)=y) : False := by
  have hx3 := sqrt3_root_gt_three x hx hm
  have codes (i : Fin 3) : y=2*x ∧
      ((sqDist o (p i)=x ∧ sqDist u (p i)=1 ∧ sqDist v (p i)=x ∧ sqDist w (p i)=y) ∨
       (sqDist o (p i)=x ∧ sqDist u (p i)=x ∧ sqDist v (p i)=1 ∧ sqDist w (p i)=y) ∨
       (sqDist o (p i)=x ∧ sqDist u (p i)=x ∧ sqDist v (p i)=y ∧ sqDist w (p i)=x) ∨
       (sqDist o (p i)=x ∧ sqDist u (p i)=y ∧ sqDist v (p i)=x ∧ sqDist w (p i)=x)) := by
    obtain ⟨hf,hg⟩ := four_code_vanish o u v w (p i)
    rw [hou,hov,huv] at hf
    rw [hou,hov,huv,how,huw,hvw] at hg
    exact irrational_adjacent_code_table x y _ _ _ _ hx3 hy hm
      (cross i o (by simp)) (cross i u (by simp)) (cross i v (by simp))
      (cross i w (by simp)) hf hg
  have hy2 := (codes 0).1
  have charts (i : Fin 3) : ∃ j : Fin 4,
      sqDist o (p i)-sqDist u (p i)=sqrt3_adjacent_P x j ∧
      sqDist o (p i)-sqDist v (p i)=sqrt3_adjacent_Q x j := by
    have h := (codes i).2
    rw [hy2] at h
    exact sqrt3_adjacent_code_chart x _ _ _ _ h
  choose idx hP hQ using charts
  have det : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2 ≠ 0 := by
    rw [hou,hov,huv]
    norm_num
  have idxinj : Function.Injective idx := by
    intro i j he
    have hp := (hP i).trans ((congrArg (sqrt3_adjacent_P x) he).trans (hP j).symm)
    have hq := (hQ i).trans ((congrArg (sqrt3_adjacent_Q x) he).trans (hQ j).symm)
    exact hinj (chart_difference_injective o u v _ _ det hp hq)
  have pair (i j : Fin 3) : residual 1 1 1
      (sqrt3_adjacent_P x (idx i)-sqrt3_adjacent_P x (idx j))
      (sqrt3_adjacent_Q x (idx i)-sqrt3_adjacent_Q x (idx j)) (sqDist (p i) (p j))=0 := by
    have h := pair_residual o u v (p i) (p j)
    rw [hou,hov,huv] at h
    have hp : ipCode 1 (sqDist o (p i)) (sqDist u (p i)) -
        ipCode 1 (sqDist o (p j)) (sqDist u (p j)) =
        sqrt3_adjacent_P x (idx i)-sqrt3_adjacent_P x (idx j) := by
      unfold ipCode
      linarith only [hP i,hP j]
    have hq : ipCode 1 (sqDist o (p i)) (sqDist v (p i)) -
        ipCode 1 (sqDist o (p j)) (sqDist v (p j)) =
        sqrt3_adjacent_Q x (idx i)-sqrt3_adjacent_Q x (idx j) := by
      unfold ipCode
      linarith only [hQ i,hQ j]
    rwa [hp,hq] at h
  have lens (i j : Fin 3) (hne : i≠j) : sqDist (p i) (p j)=1 ∨
      sqDist (p i) (p j)=x ∨ sqDist (p i) (p j)=2*x := by
    simpa only [hy2] using inside i j hne
  exact sqrt3_adjacent_no_three_charts x _ _ _ hx3 hm (idx 0) (idx 1) (idx 2)
    (idxinj.ne (by decide)) (idxinj.ne (by decide)) (idxinj.ne (by decide))
    (lens 0 1 (by decide)) (lens 0 2 (by decide)) (lens 1 2 (by decide))
    (pair 0 1) (pair 0 2) (pair 1 2)

/-- The complement irrational mask cannot accommodate three distinct extensions. -/
theorem sqrt3_complement_seven_impossible (o u v w : Plane) (x y : ℝ)
    (hx : 1 < x) (hy : x < y) (hm : x^2-4*x+1=0)
    (hou : sqDist o u=1) (hov : sqDist o v=1) (huv : sqDist u v=x)
    (how : sqDist o w=x) (huw : sqDist u w=x) (hvw : sqDist v w=x)
    (p : Fin 3 → Plane) (hinj : Function.Injective p)
    (cross : ∀ i, ∀ q ∈ ([o,u,v,w] : List Plane),
      sqDist q (p i)=1 ∨ sqDist q (p i)=x ∨ sqDist q (p i)=y)
    (inside : ∀ i j, i≠j → sqDist (p i) (p j)=1 ∨
      sqDist (p i) (p j)=x ∨ sqDist (p i) (p j)=y) : False := by
  have hx3 := sqrt3_root_gt_three x hx hm
  have codes (i : Fin 3) : y=2*x ∧
      ((sqDist o (p i)=1 ∧ sqDist u (p i)=1 ∧ sqDist v (p i)=x ∧ sqDist w (p i)=y) ∨
       (sqDist o (p i)=1 ∧ sqDist u (p i)=x ∧ sqDist v (p i)=1 ∧ sqDist w (p i)=y) ∨
       (sqDist o (p i)=x ∧ sqDist u (p i)=1 ∧ sqDist v (p i)=y ∧ sqDist w (p i)=x) ∨
       (sqDist o (p i)=x ∧ sqDist u (p i)=y ∧ sqDist v (p i)=1 ∧ sqDist w (p i)=x)) := by
    obtain ⟨hf,hg⟩ := four_code_vanish o u v w (p i)
    rw [hou,hov,huv] at hf
    rw [hou,hov,huv,how,huw,hvw] at hg
    exact irrational_complement_code_table x y _ _ _ _ hx3 hy hm
      (cross i o (by simp)) (cross i u (by simp)) (cross i v (by simp))
      (cross i w (by simp)) hf hg
  have hy2 := (codes 0).1
  have charts (i : Fin 3) : ∃ j : Fin 4,
      sqDist o (p i)-sqDist u (p i)=sqrt3_complement_P x j ∧
      sqDist o (p i)-sqDist v (p i)=sqrt3_complement_Q x j := by
    have h := (codes i).2
    rw [hy2] at h
    exact sqrt3_complement_code_chart x _ _ _ _ h
  choose idx hP hQ using charts
  have det : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2 ≠ 0 := by
    rw [hou,hov,huv]
    intro he
    nlinarith only [he,hm]
  have idxinj : Function.Injective idx := by
    intro i j he
    have hp := (hP i).trans ((congrArg (sqrt3_complement_P x) he).trans (hP j).symm)
    have hq := (hQ i).trans ((congrArg (sqrt3_complement_Q x) he).trans (hQ j).symm)
    exact hinj (chart_difference_injective o u v _ _ det hp hq)
  have pair (i j : Fin 3) : residual 1 1 x
      (sqrt3_complement_P x (idx i)-sqrt3_complement_P x (idx j))
      (sqrt3_complement_Q x (idx i)-sqrt3_complement_Q x (idx j)) (sqDist (p i) (p j))=0 := by
    have h := pair_residual o u v (p i) (p j)
    rw [hou,hov,huv] at h
    have hp : ipCode 1 (sqDist o (p i)) (sqDist u (p i)) -
        ipCode 1 (sqDist o (p j)) (sqDist u (p j)) =
        sqrt3_complement_P x (idx i)-sqrt3_complement_P x (idx j) := by
      unfold ipCode
      linarith only [hP i,hP j]
    have hq : ipCode 1 (sqDist o (p i)) (sqDist v (p i)) -
        ipCode 1 (sqDist o (p j)) (sqDist v (p j)) =
        sqrt3_complement_Q x (idx i)-sqrt3_complement_Q x (idx j) := by
      unfold ipCode
      linarith only [hQ i,hQ j]
    rwa [hp,hq] at h
  have lens (i j : Fin 3) (hne : i≠j) : sqDist (p i) (p j)=1 ∨
      sqDist (p i) (p j)=x ∨ sqDist (p i) (p j)=2*x := by
    simpa only [hy2] using inside i j hne
  exact sqrt3_complement_no_three_charts x _ _ _ hx3 hm (idx 0) (idx 1) (idx 2)
    (idxinj.ne (by decide)) (idxinj.ne (by decide)) (idxinj.ne (by decide))
    (lens 0 1 (by decide)) (lens 0 2 (by decide)) (lens 1 2 (by decide))
    (pair 0 1) (pair 0 2) (pair 1 2)

/-- Three different points cannot have only two possible exact triples of
squared anchor distances when the anchor Gram determinant is nonzero. -/
theorem three_sites_two_codes (o u v : Plane) (p : Fin 3 → Plane)
    (hinj : Function.Injective p)
    (det : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2 ≠ 0)
    (a b c d e f : ℝ)
    (codes : ∀ i, (sqDist o (p i)=a ∧ sqDist u (p i)=b ∧ sqDist v (p i)=c) ∨
      (sqDist o (p i)=d ∧ sqDist u (p i)=e ∧ sqDist v (p i)=f)) : False := by
  have same {i j : Fin 3} {A B C : ℝ} (hne : i≠j)
      (hi : sqDist o (p i)=A ∧ sqDist u (p i)=B ∧ sqDist v (p i)=C)
      (hj : sqDist o (p j)=A ∧ sqDist u (p j)=B ∧ sqDist v (p j)=C) : False := by
    exact hinj.ne hne (code_injective_of_det o u v _ _ det
      (hi.1.trans hj.1.symm) (hi.2.1.trans hj.2.1.symm) (hi.2.2.trans hj.2.2.symm))
  rcases codes 0 with h0 | h0 <;> rcases codes 1 with h1 | h1 <;> rcases codes 2 with h2 | h2
  all_goals first
    | exact same (i:=0) (j:=1) (by decide) h0 h1
    | exact same (i:=0) (j:=2) (by decide) h0 h2
    | exact same (i:=1) (j:=2) (by decide) h1 h2

/-- The golden-ratio path cannot extend by three different sites. At most
one of the three nonfree code types can coexist with the unique free code. -/
theorem golden_seven_impossible (o u v w : Plane) (x y : ℝ)
    (hx : 1 < x) (hy : x < y) (hm : x^2-3*x+1=0)
    (hou : sqDist o u=1) (hov : sqDist o v=1) (huv : sqDist u v=x)
    (how : sqDist o w=x) (huw : sqDist u w=1) (hvw : sqDist v w=x)
    (p : Fin 3 → Plane) (hinj : Function.Injective p)
    (cross : ∀ i, ∀ q ∈ ([o,u,v,w] : List Plane),
      sqDist q (p i)=1 ∨ sqDist q (p i)=x ∨ sqDist q (p i)=y) : False := by
  have hx2 := golden_root_gt_two x hx hm
  have codes (i : Fin 3) :
      (sqDist o (p i)=x ∧ sqDist u (p i)=x ∧ sqDist v (p i)=1 ∧ sqDist w (p i)=1) ∨
      (sqDist o (p i)=1 ∧ sqDist u (p i)=1 ∧ sqDist v (p i)=y ∧ sqDist w (p i)=y ∧
        y^2-(2+x)*y+x=0) ∨
      (sqDist o (p i)=x ∧ sqDist u (p i)=x ∧ sqDist v (p i)=y ∧ sqDist w (p i)=y ∧
        y=3*x-1) ∨
      (sqDist o (p i)=y ∧ sqDist u (p i)=y ∧ sqDist v (p i)=x ∧ sqDist w (p i)=x ∧
        y^2-(1+2*x)*y+x=0) := by
    obtain ⟨hf,hg⟩ := four_code_vanish o u v w (p i)
    rw [hou,hov,huv] at hf
    rw [hou,hov,huv,how,huw,hvw] at hg
    exact irrational_golden_code_table x y _ _ _ _ hx2 hy hm
      (cross i o (by simp)) (cross i u (by simp)) (cross i v (by simp))
      (cross i w (by simp)) hf hg
  have det : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2 ≠ 0 := by
    rw [hou,hov,huv]
    intro he
    nlinarith only [he,hm,hx]
  have disjoint := golden_nonfree_disjoint x y hx2 hy hm
  by_cases hA : y^2-(2+x)*y+x=0
  · have hB : y≠3*x-1 := fun h => disjoint (Or.inr (Or.inl ⟨h,hA⟩))
    have hC : y^2-(1+2*x)*y+x≠0 := fun h => disjoint (Or.inl ⟨hA,h⟩)
    apply three_sites_two_codes o u v p hinj det x x 1 1 1 y
    intro i
    rcases codes i with ⟨a,b,c,d⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩
    · exact Or.inl ⟨a,b,c⟩
    · exact Or.inr ⟨a,b,c⟩
    · exact (hB h).elim
    · exact (hC h).elim
  · by_cases hB : y=3*x-1
    · have hC : y^2-(1+2*x)*y+x≠0 := fun h => disjoint (Or.inr (Or.inr ⟨hB,h⟩))
      apply three_sites_two_codes o u v p hinj det x x 1 x x y
      intro i
      rcases codes i with ⟨a,b,c,d⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩
      · exact Or.inl ⟨a,b,c⟩
      · exact (hA h).elim
      · exact Or.inr ⟨a,b,c⟩
      · exact (hC h).elim
    · apply three_sites_two_codes o u v p hinj det x x 1 y y x
      intro i
      rcases codes i with ⟨a,b,c,d⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩
      · exact Or.inl ⟨a,b,c⟩
      · exact (hA h).elim
      · exact (hB h).elim
      · exact Or.inr ⟨a,b,c⟩

end Erdos132.Seven
#print axioms Erdos132.Seven.sqrt3_root_gt_three
#print axioms Erdos132.Seven.golden_root_gt_two
#print axioms Erdos132.Seven.chart_difference_injective
#print axioms Erdos132.Seven.sqrt3_adjacent_seven_impossible
#print axioms Erdos132.Seven.sqrt3_complement_seven_impossible
#print axioms Erdos132.Seven.three_sites_two_codes
#print axioms Erdos132.Seven.golden_seven_impossible

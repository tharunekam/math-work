import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.AffineHull

/-- The doubled-angle coordinates of an unoriented unit direction. -/
noncomputable def doubleDirection (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1^2 - p.2^2, 2*p.1*p.2)

theorem doubleDirection_cos_sin (t : ℝ) :
    doubleDirection (Real.cos t,Real.sin t) = (Real.cos (2*t),Real.sin (2*t)) := by
  apply Prod.ext
  · change Real.cos t ^ 2 - Real.sin t ^ 2 = Real.cos (2*t)
    rw [two_mul t,Real.cos_add]
    ring
  · change 2*Real.cos t*Real.sin t = Real.sin (2*t)
    rw [two_mul t,Real.sin_add]
    ring

private theorem alternatives_of_sq {a b : ℝ} (h : a^2=b^2) : a=b ∨ a = -b := by
  have product : (a-b)*(a+b)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp product with e|e
  · exact Or.inl (sub_eq_zero.mp e)
  · exact Or.inr (by linarith)

/-- On the unit circle the doubled coordinates identify precisely the two signs. -/
theorem doubleDirection_eq_iff {p q : ℝ × ℝ}
    (hp : p.1^2+p.2^2=1) (hq : q.1^2+q.2^2=1) :
    doubleDirection p = doubleDirection q ↔ p=q ∨ p=(-q.1,-q.2) := by
  constructor
  · intro h
    have hdiff := congrArg Prod.fst h
    have hprod := congrArg Prod.snd h
    change p.1^2-p.2^2=q.1^2-q.2^2 at hdiff
    change 2*p.1*p.2=2*q.1*q.2 at hprod
    have hx : p.1^2=q.1^2 := by linarith
    have hy : p.2^2=q.2^2 := by linarith
    rcases alternatives_of_sq hx with xp|xn <;> rcases alternatives_of_sq hy with yp|yn
    · exact Or.inl (Prod.ext xp yp)
    · rw [xp,yn] at hprod
      have zero : q.1*q.2=0 := by linarith
      rcases mul_eq_zero.mp zero with xzero|yzero
      · exact Or.inr (Prod.ext (by change p.1 = -q.1; linarith) yn)
      · exact Or.inl (Prod.ext xp (by linarith))
    · rw [xn,yp] at hprod
      have zero : q.1*q.2=0 := by linarith
      rcases mul_eq_zero.mp zero with xzero|yzero
      · exact Or.inl (Prod.ext (by linarith) yp)
      · exact Or.inr (Prod.ext xn (by change p.2 = -q.2; linarith))
    · exact Or.inr (Prod.ext xn yn)
  · rintro (h|h)
    · rw [h]
    · rw [h]
      apply Prod.ext <;> dsimp [doubleDirection] <;> ring

/-- The unit norm and one nonspherical quadratic level fix both squared
axis coordinates. This applies even when one axis coordinate is zero. -/
theorem level_fixes_axis_squares {A B : ℝ} (hgap : A^2 ≠ B^2) {p q : ℝ × ℝ}
    (hp : p.1^2+p.2^2=1) (hq : q.1^2+q.2^2=1)
    (hlevel : A^2*p.1^2 + B^2*p.2^2 = A^2*q.1^2 + B^2*q.2^2) :
    p.1^2=q.1^2 ∧ p.2^2=q.2^2 := by
  have zero : (A^2-B^2)*(p.1^2-q.1^2)=0 := by
    linear_combination hlevel - B^2*hp + B^2*hq
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr hgap))
  exact ⟨hx,by linarith⟩

/-- The two possible directions on one stretch level are mutual reflections
across the major axis in the doubled-angle circle. -/
theorem two_directions_one_stretch {A B : ℝ} (hgap : A^2 ≠ B^2) {p q : ℝ × ℝ}
    (hp : p.1^2+p.2^2=1) (hq : q.1^2+q.2^2=1)
    (hlevel : A^2*p.1^2+B^2*p.2^2=A^2*q.1^2+B^2*q.2^2) :
    doubleDirection p=doubleDirection q ∨
      doubleDirection p=((doubleDirection q).1,-(doubleDirection q).2) := by
  obtain ⟨hx,hy⟩ := level_fixes_axis_squares hgap hp hq hlevel
  have first : (doubleDirection p).1=(doubleDirection q).1 := by
    change p.1^2-p.2^2=q.1^2-q.2^2
    rw [hx,hy]
  have second : (doubleDirection p).2^2=(doubleDirection q).2^2 := by
    change (2*p.1*p.2)^2=(2*q.1*q.2)^2
    calc (2*p.1*p.2)^2 = 4*(p.1^2*p.2^2) := by ring
         _ = 4*(q.1^2*q.2^2) := by rw [hx,hy]
         _ = (2*q.1*q.2)^2 := by ring
  rcases alternatives_of_sq second with same|opposite
  · exact Or.inl (Prod.ext first same)
  · exact Or.inr (Prod.ext first opposite)

/-- A fixed step with at most k edges of each projective direction contributes
at most 2k edges to any single distance level. -/
theorem count_one_stretch {α : Type*} (s : Finset α) (v : α → ℝ × ℝ)
    {A B D : ℝ} (hgap : A^2 ≠ B^2)
    (unit : ∀ i ∈ s, (v i).1^2+(v i).2^2=1)
    (level : ∀ i ∈ s, A^2*(v i).1^2+B^2*(v i).2^2=D)
    (k : ℕ) (cap : ∀ w : ℝ × ℝ, (s.filter (fun i => doubleDirection (v i)=w)).card ≤ k) :
    s.card ≤ 2*k := by
  classical
  by_cases nonempty : s.Nonempty
  · obtain ⟨j,hj⟩ := nonempty
    let w := doubleDirection (v j)
    let z := (w.1,-w.2)
    let fiber (label : ℝ × ℝ) := s.filter (fun i => doubleDirection (v i)=label)
    have covered : s ⊆ fiber w ∪ fiber z := by
      intro i hi
      have same := (level i hi).trans (level j hj).symm
      rcases two_directions_one_stretch hgap (unit i hi) (unit j hj) same with e|e
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,e⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,e⟩)
    calc s.card ≤ (fiber w ∪ fiber z).card := Finset.card_le_card covered
         _ ≤ (fiber w).card+(fiber z).card := Finset.card_union_le _ _
         _ ≤ 2*k := by have hw : (fiber w).card ≤ k := cap w
                       have hz : (fiber z).card ≤ k := cap z
                       omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
    simp

/-- In terms of the actual chord phase, projective labels are angle doubled and
the squared scale factor of the ellipse is B²+(A²−B²)cos²(t). -/
theorem count_one_angular_stretch {α : Type*} (s : Finset α) (t : α → ℝ)
    {A B D : ℝ} (hgap : A^2 ≠ B^2)
    (level : ∀ i ∈ s, B^2+(A^2-B^2)*Real.cos (t i)^2=D)
    (k : ℕ) (cap : ∀ w : ℝ × ℝ,
      (s.filter (fun i => (Real.cos (2*t i),Real.sin (2*t i))=w)).card ≤ k) :
    s.card ≤ 2*k := by
  apply count_one_stretch s (fun i => (Real.cos (t i),Real.sin (t i))) hgap
    (D := D) (k := k)
  · intro i _
    change Real.cos (t i)^2+Real.sin (t i)^2=1
    linarith [Real.sin_sq_add_cos_sq (t i)]
  · intro i hi
    change A^2*Real.cos (t i)^2+B^2*Real.sin (t i)^2=D
    calc A^2*Real.cos (t i)^2+B^2*Real.sin (t i)^2 =
           B^2+(A^2-B^2)*Real.cos (t i)^2 := by
             linear_combination B^2 * Real.sin_sq_add_cos_sq (t i)
         _ = D := level i hi
  · intro w
    simpa only [doubleDirection_cos_sin] using cap w

end Erdos132.AffineHull
#print axioms Erdos132.AffineHull.doubleDirection_cos_sin
#print axioms Erdos132.AffineHull.doubleDirection_eq_iff
#print axioms Erdos132.AffineHull.level_fixes_axis_squares
#print axioms Erdos132.AffineHull.two_directions_one_stretch
#print axioms Erdos132.AffineHull.count_one_stretch
#print axioms Erdos132.AffineHull.count_one_angular_stretch

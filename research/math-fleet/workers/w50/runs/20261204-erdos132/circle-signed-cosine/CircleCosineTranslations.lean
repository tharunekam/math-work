import CircleGapCoefficients
import CircleRealTranslations

namespace Erdos132.CircleSignedGrid
open Finset
open scoped Classical
open Erdos132.CircleGapQuadratic

private theorem gap_bounds (f : ℕ→ℝ) (g i : ℕ) (large : 2≤g) (hi : i<g)
    (inside : ∀j≤g,f j∈Set.Icc (0:ℝ) Real.pi) (strict : StrictMonoOn f (Set.Iic g)) :
    0<f (i+1)-f i ∧ f (i+1)-f i<Real.pi := by
  have a := inside i hi.le
  have b := inside (i+1) hi
  have rise := strict hi.le hi (show i<i+1 by omega)
  refine ⟨by linarith,?_⟩
  by_cases zero : i=0
  · subst i
    have farther := strict (show 1≤g by omega) (le_rfl : g≤g) (show 1<g by omega)
    have cap := (inside g le_rfl).2
    linarith [a.1]
  · have before := strict (Nat.zero_le g) hi.le (show 0<i by omega)
    have floor := (inside 0 (Nat.zero_le _)).1
    linarith [b.2]

/-- The finite repeated-gap hypothesis in the real translated-grid
theorem follows from the cosine laws throughout a single sorted sign
class. It also handles equal radius sums of squares. -/
theorem cosine_gap_fiber (a b : ℝ) (bp : 0<b) (distinct : a≠0 ∨ b≠1)
    (x y : ℕ→ℝ) (g : ℕ)
    (xb : ∀i≤g,x i∈Set.Icc (0:ℝ) Real.pi) (yb : ∀i≤g,y i∈Set.Icc (0:ℝ) Real.pi)
    (xs : StrictMonoOn x (Set.Iic g)) (ys : StrictMonoOn y (Set.Iic g))
    (law : ∀i≤g,Real.cos (y i)=a+b*Real.cos (x i)) (w : ℝ×ℝ) :
    ((range g).filter (fun i => gap x y i=w)).card≤2 := by
  classical
  by_cases large : 2≤g
  · by_contra! count
    obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := two_lt_card_iff.mp count
    let H := w.1/2
    let K := w.2/2
    let F := (range g).filter (fun i => gap x y i=w)
    have before {p : ℕ} (hp : p∈F) : p<g := mem_range.mp (mem_filter.mp hp).1
    have step {p : ℕ} (hp : p∈F) : x (p+1)=x p+2*H ∧ y (p+1)=y p+2*K := by
      have eq := (mem_filter.mp hp).2
      have ex : x (p+1)-x p=w.1 := congrArg Prod.fst eq
      have ey : y (p+1)-y p=w.2 := congrArg Prod.snd eq
      dsimp [H,K]
      constructor <;> linarith
    obtain ⟨dx,dy⟩ := step hi
    obtain ⟨lx,ux⟩ := gap_bounds x g i large (before hi) xb xs
    obtain ⟨ly,uy⟩ := gap_bounds y g i large (before hi) yb ys
    have Hp : 0<H := by linarith
    have Kp : 0<K := by linarith
    have Hmax : H<Real.pi/2 := by linarith
    have Kmax : K<Real.pi/2 := by linarith
    have pip := Real.pi_pos
    have coeff := coefficients_nonzero a b H K bp distinct
      (Real.cos_pos_of_mem_Ioo ⟨by linarith,Hmax⟩).ne'
      (Real.sin_pos_of_pos_of_lt_pi Hp (by linarith)).ne'
      (Real.cos_pos_of_mem_Ioo ⟨by linarith,Kmax⟩).ne'
      (Real.sin_pos_of_pos_of_lt_pi Kp (by linarith)).ne'
    have poly {p : ℕ} (hp : p∈F) :
        A b H K*Real.cos (x p+H)^2+B a b H K*Real.cos (x p+H)+C a b H K=0 := by
      obtain ⟨ex,ey⟩ := step hp
      refine equation a b (x p+H) (y p+K) H K ?_ ?_
      · rw [show y p+K-K=y p by ring,show x p+H-H=x p by ring]
        exact law p (before hp).le
      · rw [show y p+K+K=y (p+1) by linarith,show x p+H+H=x (p+1) by linarith]
        exact law (p+1) (before hp)
    have mid {p : ℕ} (hp : p∈F) : x p+H∈Set.Icc (0:ℝ) Real.pi := by
      have start := (xb p (before hp).le).1
      have finish := (xb (p+1) (before hp)).2
      have eq := (step hp).1
      constructor <;> linarith
    have identify {p q : ℕ} (hp : p∈F) (hq : q∈F)
        (same : Real.cos (x p+H)=Real.cos (x q+H)) : p=q := by
      have eq := Real.strictAntiOn_cos.injOn (mid hp) (mid hq) same
      exact xs.injOn (before hp).le (before hq).le (by linarith)
    rcases roots_of_coefficients _ _ _ _ _ _ coeff (poly hi) (poly hj) (poly hk) with h|h|h
    · exact ij (identify hi hj h)
    · exact ik (identify hi hk h)
    · exact jk (identify hj hk h)
  · have small : ((range g).filter (fun i => gap x y i=w)).card≤g :=
      (card_le_card (filter_subset _ _)).trans (by simp)
    omega

/-- A direct cosine-law grid census: both translation sets and both
enclosing real grids may differ. -/
theorem cosine_translates (a b : ℝ) (bp : 0<b) (distinct : a≠0 ∨ b≠1)
    (U V X Y : Finset ℝ) (g M : ℕ) (x y : ℕ→ℝ)
    (widthX : X.card≤M) (widthY : Y.card≤M)
    (xb : ∀i≤g,x i∈Set.Icc (0:ℝ) Real.pi) (yb : ∀i≤g,y i∈Set.Icc (0:ℝ) Real.pi)
    (xs : StrictMonoOn x (Set.Iic g)) (ys : StrictMonoOn y (Set.Iic g))
    (law : ∀i≤g,Real.cos (y i)=a+b*Real.cos (x i))
    (coverX : ∀i≤g,∀v∈U,x i+v∈X) (coverY : ∀i≤g,∀v∈V,y i+v∈Y) :
    g^3*(U.card*V.card)≤100*M^4 :=
  real_translates U V X Y g M x y widthX widthY
    (fun i hi => xs hi.le hi (by omega)) (fun i hi => ys hi.le hi (by omega)) coverX coverY
    (cosine_gap_fiber a b bp distinct x y g xb yb xs ys law)

end Erdos132.CircleSignedGrid
#print axioms Erdos132.CircleSignedGrid.cosine_gap_fiber
#print axioms Erdos132.CircleSignedGrid.cosine_translates

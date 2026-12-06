import AffineShapeRare
import QuadraticLatticeHeight

namespace Erdos132.FixedRealLatticeHeight

open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.GaussianDyadic (Site)
open Erdos132.AffineGramTransfer (quad diff noncommensurate)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical BigOperators

/-- The common rational scaling of all lattice norms yields one integral
positive multiple of the entire Gram form. -/
theorem integral_coefficients {a b c : ℝ} (comm : ¬noncommensurate a b c) :
    ∃ (s : ℝ) (A B C : ℤ),0 < s ∧ (A:ℝ)=s*a ∧ (B:ℝ)=s*b ∧ (C:ℝ)=s*c := by
  classical
  unfold noncommensurate at comm
  push_neg at comm
  obtain ⟨s,sp,labels⟩ := comm
  obtain ⟨x,hx⟩ := labels (1,0)
  obtain ⟨z,hz⟩ := labels (0,1)
  obtain ⟨u,hu⟩ := labels (1,1)
  simp [quad] at hx hz hu
  let y : ℚ := u-x-z
  have hy : (y:ℝ)=s*b := by dsimp [y]; push_cast; rw [hu,hx,hz]; ring
  let S : Finset ℚ := {x,y,z}
  let T := ∏ r∈S,r.den
  have tp : 0 < T := Finset.prod_pos (fun r _ => r.den_pos)
  have lift (r : ℚ) (hr : r∈S) : ∃ j : ℤ,(j:ℝ)=(T:ℝ)*(r:ℝ) := by
    obtain ⟨v,hv⟩ := Finset.dvd_prod_of_mem Rat.den hr
    refine ⟨r.num*(v:ℤ),?_⟩
    change T = r.den*v at hv
    rw [Rat.cast_def, hv]
    push_cast
    have nz : (r.den:ℝ)≠0 := Nat.cast_ne_zero.mpr r.den_ne_zero
    field_simp [nz] <;> ring
  obtain ⟨i,hi⟩ := lift x (by simp [S])
  obtain ⟨j,hj⟩ := lift y (by simp [S])
  obtain ⟨k,hk⟩ := lift z (by simp [S])
  exact ⟨(T:ℝ)*s,i,j,k,by positivity,by rw [hi,hx]; ring,by rw [hj,hy]; ring,
    by rw [hk,hz]; ring⟩

theorem positive_form (a b c : ℝ) (ha : 0 < a) (det : 0 < 4*a*c-b^2)
    (z : Site) (nz : z≠(0,0)) : 0 < quad a b c z := by
  by_cases y : z.2=0
  · have x : z.1≠0 := fun eq => nz (Prod.ext eq y)
    have xr : (z.1:ℝ)≠0 := by exact_mod_cast x
    simpa [quad,y] using mul_pos ha (sq_pos_of_ne_zero xr)
  · have yr : (z.2:ℝ)≠0 := by exact_mod_cast y
    have pos := mul_pos det (sq_pos_of_ne_zero yr)
    have id : 4*a*quad a b c z=(2*a*z.1+b*z.2)^2+(4*a*c-b^2)*(z.2:ℝ)^2 := by
      unfold quad; ring
    exact pos_of_mul_pos_right (id.symm ▸ add_pos_of_nonneg_of_pos (sq_nonneg _) pos) (by positivity)

theorem integral_bound (a b c x y : ℤ) :
    a*x^2+b*x*y+c*y^2 ≤ ((abs a)+(abs b)+(abs c))*(x^2+y^2) := by
  have q : abs (x*y) ≤ x^2+y^2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  calc
    a*x^2+b*x*y+c*y^2 ≤ (abs a)*(x^2+y^2)+(abs b)*(x^2+y^2)+(abs c)*(x^2+y^2) := by
      have h₁ := mul_le_mul (le_abs_self a) (show x^2 ≤ x^2+y^2 by nlinarith [sq_nonneg y])
        (sq_nonneg x) (abs_nonneg a)
      have h₃ := mul_le_mul (le_abs_self c) (show y^2 ≤ x^2+y^2 by nlinarith [sq_nonneg x])
        (sq_nonneg y) (abs_nonneg c)
      have h₂ : b*(x*y) ≤ abs b*(x^2+y^2) := calc
        _ ≤ abs (b*(x*y)) := le_abs_self _
        _ = abs b*abs (x*y) := abs_mul b (x*y)
        _ ≤ _ := mul_le_mul_of_nonneg_left q (abs_nonneg b)
      linarith only [h₁,h₂,h₃,mul_assoc b x y]
    _ = _ := by ring

/-- For every fixed real planar lattice shape, polynomial coordinate diameter
forces the number of globally rare distances to diverge. Sites and overall
similarity scale may vary arbitrarily. -/
theorem eventually_many (a b c : ℝ) (ha : 0 < a) (det : 0 < 4*a*c-b^2) (D m : ℕ) :
    ∃ N : ℕ, ∀ A : Finset Plane, N ≤ A.card → ∀ (site : Plane → Site) (scale : ℝ),0 < scale →
    (∀ x∈A, ∀ y∈A, scale*(dist x y)^2=quad a b c (diff (site x) (site y))) →
    (∀ x∈A, ∀ y∈A, ((site x).1-(site y).1)^2+((site x).2-(site y).2)^2 ≤ (A.card^D:ℕ)) →
    m ≤ (rareDistances A).card := by
  classical
  by_cases shape : noncommensurate a b c
  · refine ⟨2^m+1,?_⟩
    intro A large site scale pos metric _
    have bound := AffineShapeRare.card_le_two_pow_rare A site a b c scale pos shape
      (positive_form a b c ha det) metric
    by_contra! few
    have upper := Nat.pow_le_pow_right (by decide : 0 < 2) few.le
    omega
  · obtain ⟨t,i,j,k,ht,hi,hj,hk⟩ := integral_coefficients shape
    have ip : 0 < i := by exact_mod_cast (show (0:ℝ) < i by rw [hi]; positivity)
    have disc : 0 < 4*i*k-j^2 := by
      have pos := mul_pos (sq_pos_of_pos ht) det
      exact_mod_cast (show (0:ℝ) < 4*(i:ℝ)*k-(j:ℝ)^2 by rw [hi,hj,hk]; nlinarith only [pos])
    obtain ⟨K,applyK⟩ := QuadraticLatticeHeight.of_binary_form i j k ip disc (D+1) m
    let M := (abs i)+(abs j)+(abs k)
    refine ⟨max K M.toNat,?_⟩
    intro A large site scale sp metric spread
    have coeff : M ≤ (A.card:ℤ) := by
      have hn := (le_max_right K M.toNat).trans large
      have nonnegative : (0 : ℤ) ≤ M := by dsimp [M]; positivity
      have lifted : (M.toNat : ℤ) ≤ (A.card : ℤ) := by exact_mod_cast hn
      simpa only [Int.toNat_of_nonneg nonnegative] using lifted
    have identify (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) :
        ((i*((site x).1-(site y).1)^2+j*((site x).1-(site y).1)*((site x).2-(site y).2)+
          k*((site x).2-(site y).2)^2:ℤ):ℝ)=(t*scale)*(dist x y)^2 := by
      rw [mul_assoc t scale ((dist x y)^2), metric x hx y hy]
      simp only [quad,diff,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_sub,hi,hj,hk]
      ring
    apply applyK A ((le_max_left _ _).trans large) (fun x => (site x).1) (fun x => (site x).2)
      (t*scale) (mul_pos ht sp) identify
    intro d hd
    obtain ⟨⟨x,y⟩,hm,heq⟩ := mem_image.mp (mem_filter.mp hd).1
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hm
    change dist x y=d at heq
    rw [←heq,←identify x hx y hy]
    have base := (integral_bound i j k ((site x).1-(site y).1) ((site x).2-(site y).2)).trans
      (mul_le_mul coeff (spread x hx y hy) (by positivity) (by positivity))
    have power : (A.card:ℤ)*(A.card^D:ℕ)=(A.card^(D+1):ℕ) := by push_cast; ring
    exact_mod_cast base.trans_eq power

end Erdos132.FixedRealLatticeHeight

#print axioms Erdos132.FixedRealLatticeHeight.integral_coefficients
#print axioms Erdos132.FixedRealLatticeHeight.positive_form
#print axioms Erdos132.FixedRealLatticeHeight.integral_bound
#print axioms Erdos132.FixedRealLatticeHeight.eventually_many

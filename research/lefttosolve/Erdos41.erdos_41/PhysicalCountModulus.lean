module

prelude
public import BilateralCountingEquivalence
public import CubicIntervalOccupancy

@[expose] public section
namespace Erdos41.PhysicalCountModulus
open Set CubicLimitBins CubicCountInterpolation CubicIntervalOccupancy
open BilateralCountingEquivalence TwoDilationCounting

noncomputable def root (x : ℕ) : ℝ := (x:ℝ)^(1/3:ℝ)

theorem root_nonneg (x : ℕ) : 0≤root x := Real.rpow_nonneg (Nat.cast_nonneg x) _

theorem root_pos {x : ℕ} (xp : 0<x) : 0<root x :=
  Real.rpow_pos_of_pos (by exact_mod_cast xp) _

theorem root_cube (x : ℕ) : (root x)^3=(x:ℝ) := by
  simpa only [root,one_div] using
    (Real.rpow_inv_natCast_pow (n:=3) (x:=(x:ℝ)) (by positivity) (by decide))

theorem root_mono {x y : ℕ} (h : x≤y) : root x≤root y :=
  Real.rpow_le_rpow (Nat.cast_nonneg x) (by exact_mod_cast h) (by norm_num)

private theorem cube_mono {a b : ℝ} (b₀ : 0≤b) (le : a^3≤b^3) : a≤b := by
  by_contra! bad
  have bad' : b^3<a^3 := by gcongr
  linarith

private theorem root_add (x h : ℕ) : root (x+h)≤root x+root h := by
  apply cube_mono (add_nonneg (root_nonneg x) (root_nonneg h))
  have a := mul_nonneg (sq_nonneg (root x)) (root_nonneg h)
  have b := mul_nonneg (root_nonneg x) (sq_nonneg (root h))
  rw [root_cube,Nat.cast_add,←root_cube x,←root_cube h]
  nlinarith only [a,b]

private theorem root_ceiling (h : ℕ) (hp : 0<h) : (ceiling h:ℝ)≤root h+1 := by
  let m := ceiling h
  have hc : h≤m^3 := ceiling_spec h
  have mp : 0<m := by
    by_contra! z
    have e : m=0 := by omega
    simp [e] at hc
    omega
  have before := ceiling_previous h mp
  have lower : ((m-1:ℕ):ℝ)≤root h := by
    apply cube_mono (root_nonneg h)
    rw [root_cube]
    exact_mod_cast before.le
  have pred : (((m-1:ℕ):ℝ)+1)=(m:ℝ) := by
    exact_mod_cast (show m-1+1=m by omega)
  change (m:ℝ)≤_
  linarith

private theorem count_balance (A : Set ℕ) (x : ℕ) (xp : 0<x) :
    root x*normalized A x=((prefix A x).card:ℝ) := by
  rw [card_prefix]
  change root x*(((A∩Icc 1 x).ncard:ℝ)/root x)=_
  field_simp [(root_pos xp).ne'] <;> ring

private theorem positive_bound (A : Set ℕ) (B3 : NtupleCondition A 3) (x : ℕ) (xp : 1<x) :
    normalized A x≤12 := by
  have bound := compare A x xp
  have cap := density_bound A B3 (ceiling x)
  change normalized A x≤_ at bound
  linarith

/-- Uniform modulus at the original integer radii. Continuous cube-root
normalization is retained, including at every nonsquare and noncube. -/
theorem increment (A : Set ℕ) (B3 : NtupleCondition A 3) (x h k : ℕ)
    (xp : 1<x) (kp : 0<k) (start : k^3≤x) (length : k^3*h≤x) :
    |normalized A (x+h)-normalized A x|≤12/(k:ℝ) := by
  by_cases hz : h=0
  · simp only [hz,Nat.add_zero,sub_self,abs_zero]
    positivity
  have hp : 0<h := by omega
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have xr := root_pos (show 0<x by omega)
  have hsmall : (k:ℝ)*root h≤root x := by
    apply cube_mono xr.le
    rw [mul_pow,root_cube,root_cube]
    exact_mod_cast length
  have ksmall : (k:ℝ)≤root x := by
    apply cube_mono xr.le
    rw [root_cube]
    exact_mod_cast start
  let m := ceiling h
  have hm : h≤m^3 := ceiling_spec h
  have mp : 0<m := by
    by_contra! z
    have e : m=0 := by omega
    simp [e] at hm
    omega
  have msmall : (k:ℝ)*m≤2*root x := by
    have c := mul_le_mul_of_nonneg_left (root_ceiling h hp) kr.le
    change (k:ℝ)*(m:ℝ)≤_
    nlinarith only [c,hsmall,ksmall]
  have add := root_add x h
  have root_increases := root_mono (show x≤x+h by omega)
  have ps : prefix A x⊆prefix A (x+h) := by
    intro n hn
    obtain ⟨a,b,c⟩ := member_prefix.mp hn
    exact member_prefix.mpr ⟨a,b,by omega⟩
  have nesting := Finset.card_le_card ps
  have cost := block_bound A B3 x (x+h) m mp (by omega)
  rw [card_block A _ _ (by omega)] at cost
  have raw : (prefix A (x+h)).card≤(prefix A x).card+6*m := by omega
  have R : ((prefix A (x+h)).card:ℝ)≤((prefix A x).card:ℝ)+6*(m:ℝ) := by exact_mod_cast raw
  have L : ((prefix A x).card:ℝ)≤((prefix A (x+h)).card:ℝ) := by exact_mod_cast nesting
  have xp' : 0<x := by omega
  have X := count_balance A x xp'
  have Y := count_balance A (x+h) (by omega)
  have nonneg : 0≤normalized A (x+h) := div_nonneg (Nat.cast_nonneg _) (root_nonneg _)
  have upper := positive_bound A B3 (x+h) (by omega)
  have up : root x*(normalized A (x+h)-normalized A x)≤6*(m:ℝ) := by
    have z := mul_le_mul_of_nonneg_right root_increases nonneg
    nlinarith only [z,X,Y,R]
  have down : root x*(normalized A x-normalized A (x+h))≤12*root h := by
    have z := mul_le_mul_of_nonneg_right add nonneg
    have t := mul_le_mul_of_nonneg_left upper (root_nonneg h)
    nlinarith only [z,t,X,Y,L]
  have U := mul_le_mul_of_nonneg_left up kr.le
  have D := mul_le_mul_of_nonneg_left down kr.le
  apply abs_le.mpr
  constructor
  · have neg : normalized A x-normalized A (x+h)≤12/(k:ℝ) := by
      apply (le_div_iff₀ kr).mpr
      apply (mul_le_mul_left xr).mp
      nlinarith only [D,hsmall]
    linarith
  · apply (le_div_iff₀ kr).mpr
    apply (mul_le_mul_left xr).mp
    nlinarith only [U,msmall]

theorem drift (A : Set ℕ) (B3 : NtupleCondition A 3) (q x h k : ℕ) (qp : 0<q)
    (xp : 1<x) (kp : 0<k) (start : k^3≤x) (length : k^3*h≤x) :
    |(normalized A (q*(x+h))-normalized A (x+h))-
      (normalized A (q*x)-normalized A x)|≤24/(k:ℝ) := by
  have xx : x≤q*x := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right x (show 1≤q by omega)
  have length' : k^3*(q*h)≤q*x := by
    have h := Nat.mul_le_mul_left q length
    nlinarith only [h]
  have a := abs_le.mp (increment A B3 x h k xp kp start length)
  have b := abs_le.mp (increment A B3 (q*x) (q*h) k (xp.trans_le xx) kp (start.trans xx) length')
  rw [←Nat.mul_add] at b
  have id : 24/(k:ℝ)=12/(k:ℝ)+12/(k:ℝ) := by ring
  rw [id]
  obtain ⟨a₁,a₂⟩ := a
  obtain ⟨b₁,b₂⟩ := b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Erdos41.PhysicalCountModulus
#print axioms Erdos41.PhysicalCountModulus.increment
#print axioms Erdos41.PhysicalCountModulus.drift

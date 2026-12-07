import Mathlib

open Filter Set Metric
open scoped Topology
namespace W57.RhombicShear

/-- Two different rational affine functions cannot take the same value at
an irrational argument unless their slopes coincide. -/
theorem equal_slope {a b m n : ℤ} {c : ℝ}
    (hc : ∀ q : ℚ, (q:ℝ) ≠ c)
    (h : (a:ℝ)+(m:ℝ)*c = (b:ℝ)+(n:ℝ)*c) : m=n := by
  by_contra hn
  have hd : (m:ℝ)-(n:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  apply hc (((b:ℚ)-(a:ℚ))/((m:ℚ)-(n:ℚ)))
  push_cast
  apply (div_eq_iff hd).mpr
  linarith only [h]

/-- At an irrational local minimum of the maximum of finitely many
integer affine functions, every active line is horizontal. -/
theorem active_slope_zero {ι : Type*} (S : Finset ι) (a m : ι → ℤ)
    {c : ℝ} (hc : ∀ q : ℚ, (q:ℝ) ≠ c) (i : ι)
    (hmax : ∀ j ∈ S, (a j:ℝ)+(m j:ℝ)*c ≤ (a i:ℝ)+(m i:ℝ)*c)
    (hmin : ∀ᶠ t in 𝓝 c, ∃ j ∈ S, (a i:ℝ)+(m i:ℝ)*c ≤ (a j:ℝ)+(m j:ℝ)*t) :
    m i=0 := by
  let f (j : ι) (t : ℝ) := (a j:ℝ)+(m j:ℝ)*t
  have stable : ∀ᶠ t in 𝓝 c, ∀ j ∈ S, f j t ≤ f i t := by
    apply S.eventually_all.mpr
    intro j hj
    rcases (hmax j hj).lt_or_eq with ht | he
    · have h₁ : Continuous (f j) := by dsimp [f]; fun_prop
      have h₂ : Continuous (f i) := by dsimp [f]; fun_prop
      filter_upwards [h₁.continuousAt.eventually_lt h₂.continuousAt ht] with t h
      exact h.le
    · have hs := equal_slope hc he
      have ha : (a j:ℝ)=(a i:ℝ) := by rw [hs] at he; linarith
      exact Eventually.of_forall (fun t => by simp [f,hs,ha])
  have lower : ∀ᶠ t in 𝓝 c, f i c ≤ f i t := by
    filter_upwards [stable,hmin] with t h k
    obtain ⟨j,hj,hle⟩ := k
    exact hle.trans (h j hj)
  obtain ⟨r,hr,hrb⟩ := Metric.eventually_nhds_iff.mp lower
  have plus := hrb (y:=c+r/2) (by rw [Real.dist_eq,show c+r/2-c=r/2 by ring,abs_of_pos (by positivity)]; linarith)
  have minus := hrb (y:=c-r/2) (by rw [Real.dist_eq,show c-r/2-c= -(r/2) by ring,abs_neg,abs_of_pos (by positivity)]; linarith)
  dsimp [f] at plus minus
  have hzero : (m i:ℝ)*r=0 := by linarith only [plus,minus]
  exact_mod_cast (mul_eq_zero.mp hzero).resolve_right hr.ne'

/-- For a finite family of integer-coordinate displacements in a unit rhombic
basis, a locally minimizing irrational cosine forces every diametral pair to
lie on a coordinate axis. -/
theorem active_axis {ι : Type*} (S : Finset ι) (x y : ι → ℤ) {c : ℝ}
    (hc : ∀ q : ℚ, (q:ℝ) ≠ c) (i : ι)
    (q : ι → ℝ → ℝ) (hq : ∀ j t, q j t = ((x j^2+y j^2:ℤ):ℝ)+((2*x j*y j:ℤ):ℝ)*t)
    (hmax : ∀ j ∈ S, q j c ≤ q i c)
    (hmin : ∀ᶠ t in 𝓝 c, ∃ j ∈ S, q i c ≤ q j t) : x i=0 ∨ y i=0 := by
  simp only [hq] at hmax hmin
  have h := active_slope_zero S (fun j => x j^2+y j^2) (fun j => 2*x j*y j) hc i hmax hmin
  simpa using h

#print axioms equal_slope
#print axioms active_slope_zero
#print axioms active_axis

end W57.RhombicShear

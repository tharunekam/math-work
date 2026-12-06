module

prelude
public import SmoothDriftGrid
public import MixedDriftGrid

@[expose] public section
namespace Erdos41.DirectedSmoothOrbit
open Finset DriftGrid DirectedGrid MixedDriftGrid SmoothDriftGrid SmoothOrbitBudget
open CubicDilationObstruction CubicSlowVariation
open scoped BigOperators

/-- Select the positive or negative orientation independently for each prime.
Density at the corresponding corner forces an edge in a chosen orientation. -/
theorem mixed_endpoints (P : ℕ) (pp : 0<P) :
    ∃n : ℕ,∃δ : ℝ,0<δ ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀v : ℕ,0<v →
      ∀sx sy : Bool,vertex v (corner sx n) (corner sy n)≤P*count A (vertex v (corner sx n) (corner sy n)) →
      ∃q∈square (n+1),δ≤oriented sx (dx (profile A v) q) ∨ δ≤oriented sy (dy (profile A v) q) := by
  obtain ⟨L,t,lp,tp,all⟩ := quadratic_energy (2*P) (Nat.mul_pos (by decide) pp)
  let M := 24*L*t+1
  let n := M*L
  have limit : 24*L*t≤M := by unfold M; omega
  have mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by unfold M; omega)
  have tr : (0:ℝ)<t := by exact_mod_cast tp
  have pr : (0:ℝ)<P := by exact_mod_cast pp
  let δ := min (1/(8*(P:ℝ)*((n:ℝ)+1))) ((M:ℝ)^2/(16*(t:ℝ)*((n:ℝ)^2+1)))
  have δp : 0<δ := lt_min (by positivity) (by positivity)
  have e₁ : δ*(8*(P:ℝ)*((n:ℝ)+1))≤1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have e₂ : δ*(16*(t:ℝ)*((n:ℝ)^2+1))≤(M:ℝ)^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have keep : 4*(P:ℝ)*(n:ℝ)*δ≤1 := by
    nlinarith only [e₁,show (0:ℝ)≤(P:ℝ)*δ by positivity,
      show (0:ℝ)≤(P:ℝ)*(n:ℝ)*δ by positivity]
  have escape : 4*(n:ℝ)^2*δ+12*(n:ℝ)<(M:ℝ)^2*(1/(t:ℝ)) := by
    rw [←div_eq_mul_one_div]
    apply (lt_div_iff₀ tr).mpr
    have sz : 24*(L:ℝ)*t≤M := by exact_mod_cast limit
    have margin := mul_le_mul_of_nonneg_left sz mp.le
    have nreal : (n:ℝ)=(M:ℝ)*(L:ℝ) := by simp [n]
    rw [nreal] at e₂ ⊢
    nlinarith only [e₂,margin,mul_pos tr δp,sq_pos_of_pos mp]
  have inherit (x y : ℝ) (dense : 1≤(P:ℝ)*x) (distance : x≤y+2*(n:ℝ)*δ) :
      1≤2*(P:ℝ)*y := by
    have h := mul_le_mul_of_nonneg_left distance pr.le
    nlinarith only [h,dense,keep]
  refine ⟨n,δ,δp,?_⟩
  intro A B3 v vp
  let F := profile A v
  have vpos (i j : ℕ) : 0<vertex v i j := by unfold vertex; positivity
  have coordinates (q : ℕ×ℕ) (hq : q∈square M) : q.1*L≤n ∧ q.2*L≤n := by
    obtain ⟨i,j⟩ := mem_product.mp hq
    exact ⟨Nat.mul_le_mul_right L (mem_range.mp i).le,Nat.mul_le_mul_right L (mem_range.mp j).le⟩
  intro sx sy dense_corner
  by_contra! absent
  have small (q : ℕ×ℕ) (hq : q∈square (n+1)) :
      oriented sx (dx F q)≤δ ∧ oriented sy (dy F q)≤δ :=
    ⟨(absent q hq).1.le,(absent q hq).2.le⟩
  have start : 1≤(P:ℝ)*F (corner sx n) (corner sy n) :=
    (dense_iff A P _ (vpos _ _)).mp dense_corner
  have corners : DenseCorners A (2*P) v M L := by
    intro q hq
    obtain ⟨ix,jy⟩ := coordinates q hq
    apply (dense_iff A (2*P) _ (vpos _ _)).mpr
    push_cast
    exact inherit _ _ start (from_corner F n _ _ ix jy sx sy δ δp.le small)
  have forced := all A B3 v M vp corners
  have cap (i j : ℕ) : 0≤F i j ∧ F i j≤6 :=
    ⟨TwoDilationCounting.density_pos A _,TwoDilationCounting.density_bound A B3 _⟩
  have upper := small_energy F n 6 δ δp.le cap sx sy small
  have combined := forced.trans upper
  nlinarith only [combined,escape]

/-- A dense lower-left endpoint alone forces a downward jump. A dense
upper-right endpoint alone forces an upward jump. The bounds work
uniformly for every B3 set and every base radius. -/
theorem endpoints (P : ℕ) (pp : 0<P) :
    ∃n : ℕ,∃δ : ℝ,0<δ ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀v : ℕ,0<v →
      (v≤P*count A v → ∃q∈square (n+1),δ≤-(dx (profile A v) q) ∨ δ≤-(dy (profile A v) q)) ∧
      (vertex v n n≤P*count A (vertex v n n) →
        ∃q∈square (n+1),δ≤dx (profile A v) q ∨ δ≤dy (profile A v) q) := by
  obtain ⟨n,δ,dp,all⟩ := mixed_endpoints P pp
  refine ⟨n,δ,dp,?_⟩
  intro A B3 v vp
  constructor
  · intro dense
    have base : vertex v (corner false n) (corner false n)≤
        P*count A (vertex v (corner false n) (corner false n)) := by simpa [corner,vertex] using dense
    simpa only [oriented,Bool.false_eq_true,if_false] using (all A B3 v vp false false base)
  · intro dense
    exact all A B3 v vp true true dense

end Erdos41.DirectedSmoothOrbit
#print axioms Erdos41.DirectedSmoothOrbit.mixed_endpoints
#print axioms Erdos41.DirectedSmoothOrbit.endpoints

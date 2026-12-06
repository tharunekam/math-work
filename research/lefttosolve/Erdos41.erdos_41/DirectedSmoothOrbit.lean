module

prelude
public import SmoothDriftGrid
public import DirectedGrid

@[expose] public section
namespace Erdos41.DirectedSmoothOrbit
open Finset DriftGrid DirectedGrid SmoothDriftGrid SmoothOrbitBudget
open CubicDilationObstruction CubicSlowVariation
open scoped BigOperators

/-- A dense lower-left endpoint alone forces a downward jump. A dense
upper-right endpoint alone forces an upward jump. The bounds work
uniformly for every B3 set and every base radius. -/
theorem endpoints (P : ℕ) (pp : 0<P) :
    ∃n : ℕ,∃δ : ℝ,0<δ ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀v : ℕ,0<v →
      (v≤P*count A v → ∃q∈square (n+1),δ≤-(dx (profile A v) q) ∨ δ≤-(dy (profile A v) q)) ∧
      (vertex v n n≤P*count A (vertex v n n) →
        ∃q∈square (n+1),δ≤dx (profile A v) q ∨ δ≤dy (profile A v) q) := by
  obtain ⟨L,t,lp,tp,all⟩ := both_directions (2*P) (Nat.mul_pos (by decide) pp)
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
  have escape : 2*(n:ℝ)^2*δ<(M:ℝ)^2/(4*(t:ℝ)) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith only [e₂,mul_pos tr δp,show (0:ℝ)≤(t:ℝ)*(n:ℝ)^2*δ by positivity]
  have inherit (x y : ℝ) (dense : 1≤(P:ℝ)*x) (distance : x≤y+2*(n:ℝ)*δ) :
      1≤2*(P:ℝ)*y := by
    have h := mul_le_mul_of_nonneg_left distance pr.le
    nlinarith only [h,dense,keep]
  refine ⟨n,δ,δp,?_⟩
  intro A B3 v vp
  let F := profile A v
  have vpos (i j : ℕ) : 0<vertex v i j := by unfold vertex; positivity
  have corner (q : ℕ×ℕ) (hq : q∈square M) : q.1*L≤n ∧ q.2*L≤n := by
    obtain ⟨i,j⟩ := mem_product.mp hq
    exact ⟨Nat.mul_le_mul_right L (mem_range.mp i).le,Nat.mul_le_mul_right L (mem_range.mp j).le⟩
  constructor
  · intro bottom
    by_contra! missing
    have small (q : ℕ×ℕ) (hq : q∈square (n+1)) : -(dx F q)≤δ ∧ -(dy F q)≤δ :=
      ⟨(missing q hq).1.le,(missing q hq).2.le⟩
    have start : 1≤(P:ℝ)*F 0 0 := by
      simpa [F,profile,vertex] using (dense_iff A P v vp).mp bottom
    have corners : DenseCorners A (2*P) v M L := by
      intro q hq
      obtain ⟨ix,jy⟩ := corner q hq
      apply (dense_iff A (2*P) _ (vpos _ _)).mpr
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact inherit _ _ start (reverse_path F n δ δp.le small 0 0 _ _
        (Nat.zero_le _) (Nat.zero_le _) ix jy)
    have bound := (all A B3 v M vp limit corners).2
    exact (not_le_of_gt escape) (bound.trans (small_fall F n δ δp.le small))
  · intro top
    by_contra! missing
    have small (q : ℕ×ℕ) (hq : q∈square (n+1)) : dx F q≤δ ∧ dy F q≤δ :=
      ⟨(missing q hq).1.le,(missing q hq).2.le⟩
    have finish : 1≤(P:ℝ)*F n n := (dense_iff A P _ (vpos n n)).mp top
    have corners : DenseCorners A (2*P) v M L := by
      intro q hq
      obtain ⟨ix,jy⟩ := corner q hq
      apply (dense_iff A (2*P) _ (vpos _ _)).mpr
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact inherit _ _ finish (path F n δ δp.le small _ _ n n ix jy (Nat.le_refl _) (Nat.le_refl _))
    have bound := (all A B3 v M vp limit corners).1
    exact (not_le_of_gt escape) (bound.trans (small_rise F n δ δp.le small))

end Erdos41.DirectedSmoothOrbit
#print axioms Erdos41.DirectedSmoothOrbit.endpoints

module

prelude
public import PhysicalDriftIntervals

@[expose] public section
namespace Erdos41.PhysicalDenseCutoff
open Set CubicCountInterpolation CubicDilationObstruction CubicSlowVariation BilateralCountingEquivalence

private theorem ceiling_bounds (N : ℕ) (Np : 1<N) :
    0<ceiling N ∧ N≤(ceiling N)^3 ∧ (ceiling N)^3≤8*N := by
  let c := ceiling N
  have hit : N≤c^3 := ceiling_spec N
  have cp : 1<c := by
    by_contra! bad
    have e := Nat.pow_le_pow_left bad 3
    norm_num at e
    omega
  have before := ceiling_previous N (show 0<c by omega)
  have twice : c≤2*(c-1) := by omega
  have cubed := Nat.pow_le_pow_left twice 3
  rw [Nat.mul_pow] at cubed
  norm_num at cubed
  change 0<c ∧ _
  exact ⟨by omega,hit,by omega⟩

/-- Every individually dense large integer radius yields two macroscopic
opposite-sign drift intervals at comparable physical radii. No hypothesis on
the counts at other radii is used. Both intervals use one common q=2 or 3. -/
theorem intervals (P : ℕ) (pp : 0<P) :
    ∃D : ℕ,∃ε : ℝ,0<D ∧ 0<ε ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀N : ℕ,D≤N →
      1≤(P:ℝ)*normalized A N → ∃q x y : ℕ,(q=2 ∨ q=3) ∧
      N≤D*x ∧ x≤D*N ∧ N≤D*y ∧ y≤D*N ∧
      ∀h : ℕ,D*h≤N →
        ε≤normalized A (q*(x+h))-normalized A (x+h) ∧
        normalized A (q*(y+h))-normalized A (y+h)≤ -ε := by
  obtain ⟨C,ε,cp,ep,all⟩ := PhysicalDriftIntervals.intervals (2*P) (by omega)
  let D := C^3+8*C+C+2
  have dc : C≤D := by unfold D; omega
  have eight : 8*C≤D := by unfold D; omega
  have cube : C^3≤D := by unfold D; omega
  have dp : 1<D := by unfold D; omega
  refine ⟨D,ε,by omega,ep,?_⟩
  intro A B3 N late dense
  have Np : 1<N := by omega
  let v := ceiling N
  obtain ⟨vp,hit,cap⟩ := ceiling_bounds N Np
  change 0<v at vp
  change N≤v^3 at hit
  change v^3≤8*N at cap
  have cv : C≤v := by
    by_contra! bad
    have e : v^3<C^3 := by gcongr
    omega
  have vr : 0<(v:ℝ) := by exact_mod_cast vp
  have comparison := compare A N Np
  change normalized A N≤2*((count A v:ℝ)/(v:ℝ)) at comparison
  have p₀ : (0:ℝ)≤P := by positivity
  have e := mul_le_mul_of_nonneg_left comparison p₀
  have dense' : 1≤(2*(P:ℝ)*(count A v:ℝ))/(v:ℝ) := by
    calc
      1 ≤ (P:ℝ)*normalized A N := dense
      _ ≤ (P:ℝ)*(2*((count A v:ℝ)/(v:ℝ))) := e
      _ = _ := by ring
  have bound := (le_div_iff₀ vr).mp dense'
  have vd : v≤(2*P)*count A v := by
    exact_mod_cast (show (v:ℝ)≤2*(P:ℝ)*(count A v:ℝ) by linarith)
  obtain ⟨q,x,y,prime,vx,xv,vy,yv,blocks⟩ := all A B3 v cv vd
  have extend (s : ℕ) (sv : s≤C*v^3) : s≤D*N := calc
    s ≤ C*(8*N) := sv.trans (Nat.mul_le_mul_left _ cap)
    _ = (8*C)*N := by ring
    _ ≤ D*N := Nat.mul_le_mul_right _ eight
  refine ⟨q,x,y,prime,hit.trans (vx.trans (Nat.mul_le_mul_right x dc)),extend x xv,
    hit.trans (vy.trans (Nat.mul_le_mul_right y dc)),extend y yv,?_⟩
  intro h len
  exact blocks h ((Nat.mul_le_mul_right h dc).trans (len.trans hit))

end Erdos41.PhysicalDenseCutoff
#print axioms Erdos41.PhysicalDenseCutoff.intervals

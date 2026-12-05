import RamseyGridRates
import ErdosFirstMomentLinear

namespace Erdos77Grid

open Filter Finset
open scoped Topology

/-- Complete all pairs from different rows and columns using A.
The colors of every other pair are prescribed by old. -/
def isAvoiding (N M t : ℕ) (old A : Finset (Finset (Vertex N M))) : Prop :=
  ∀S : Finset (Vertex N M), S.card=t →
    (¬∀e∈S.powersetCard 2,if e∈freshEdges N M then e∈A else e∈old) ∧
    (¬∀e∈S.powersetCard 2,¬(if e∈freshEdges N M then e∈A else e∈old))

noncomputable def avoidingFraction (N M t : ℕ) (old : Finset (Finset (Vertex N M))) : ℝ := by
  classical
  exact (((freshEdges N M).powerset.filter (isAvoiding N M t old)).card:ℝ)/
    (2:ℝ)^(freshEdges N M).card

theorem avoidingFraction_le_missed (N M t : ℕ) (old : Finset (Finset (Vertex N M))) :
    avoidingFraction N M t old≤missedFraction N M t := by
  classical
  unfold avoidingFraction missedFraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show ((freshEdges N M).powerset.filter (isAvoiding N M t old)).card≤
      ((freshEdges N M).powerset.filter (fun A=>hits N M t A=0)).card by
    apply card_le_card
    intro A hA
    obtain ⟨subset,avoids⟩:=mem_filter.mp hA
    refine mem_filter.mpr ⟨subset,?_⟩
    unfold hits
    apply sum_eq_zero
    intro P _
    have forbid:= (avoids (sites P) (sites_card P)).1
    have excluded : ¬(sites P).powersetCard 2⊆A :=fun h=>forbid ((old_colors_irrelevant P old A).2 h)
    simp only [if_neg excluded])

/-- At doubled clique index, graph order at the classical Erdős linear
first-moment lower bound already suffices for the random completion
barrier. The constant comes from using the elementary k/16 prefactor. -/
theorem critical_grid_rate (k N : ℕ) (large : 2048≤k)
    (side : SimpleGraph.diagonalRamsey k-1≤N) :
    missedFraction N N (2*k)≤8*(1024/(k:ℝ))^2 := by
  let s:=(k-6)/2
  have bounds : 2*s+6≤k ∧ k≤2*s+7 :=by dsimp only [s];omega
  have lower : k*2^s≤N := by
    have h:=Erdos77FirstMoment.linear_times_power_lt_ramsey s k bounds.1
    omega
  have grow (u : ℕ) : 16*(u+8)+56≤2^(u+8) := by
    induction u with
    | zero => decide
    | succ u ih => rw [show u+1+8=u+8+1 by omega,Nat.pow_succ];omega
  have bigseed : 8*k≤2^s :=by
    have h:=grow (s-8)
    rw [show s-8+8=s by omega] at h
    omega
  have room : 8*k^2≤N :=by
    have h:=Nat.mul_le_mul_left k bigseed
    nlinarith only [h,lower]
  have kp : 0<k:=by omega
  have nonempty : 0<N := lt_of_lt_of_le (Nat.mul_pos kp (Nat.two_pow_pos s)) lower
  have ratio : errorBase (2*k)*k≤1024*(N*N) :=by
    have ex : 2^k≤128*(2^s)^2 := by
      calc
        _ ≤ 2^(2*s+7) := Nat.pow_le_pow_right (by decide) bounds.2
        _ = _ :=by rw [Nat.pow_add,Nat.mul_comm 2 s,Nat.pow_mul];ring
    have h:=Nat.mul_le_mul_left (8*k*k) ex
    have sq:=Nat.mul_le_mul lower lower
    unfold errorBase
    rw [show (2*k+1)/2=k by omega]
    nlinarith only [h,sq]
  have small : 2*errorBase (2*k)≤N*N :=by
    apply Nat.le_of_mul_le_mul_left (c:=1024) _ (by decide)
    have h:=Nat.mul_le_mul_right (errorBase (2*k)) large
    nlinarith only [h,ratio]
  have range : 2*k≤N :=by nlinarith only [room,Nat.mul_le_mul_left k kp]
  have cover : 2*(2*k).choose 2≤N :=by
    have h:=Nat.mul_le_mul_left 2 (Nat.choose_le_pow (2*k) 2)
    nlinarith only [h,room]
  have f:=missedFraction_le (by omega : 2≤2*k) range range cover cover small
  have kpos : 0<(k:ℝ):=by exact_mod_cast kp
  have npos : 0<(N:ℝ):=by exact_mod_cast nonempty
  have rate : (errorBase (2*k):ℝ)/((N:ℝ)*N)≤1024/(k:ℝ) :=by
    apply (div_le_div_iff₀ (by positivity) kpos).2
    exact_mod_cast ratio
  exact f.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) rate 2) (by norm_num))

/-- A square product of actual maximum-order k-avoiders, completed by
fresh independent fair edge colors, avoids a monochromatic 2k-clique
with probability tending to zero, uniformly over all prescribed colors. -/
theorem critical_square_completion_fails
    (old : (k : ℕ)→Finset (Finset (Vertex (SimpleGraph.diagonalRamsey k-1) (SimpleGraph.diagonalRamsey k-1)))) :
    Tendsto (fun k=>avoidingFraction (SimpleGraph.diagonalRamsey k-1)
      (SimpleGraph.diagonalRamsey k-1) (2*k) (old k)) atTop (𝓝 0) := by
  have top : Tendsto (fun k : ℕ=>8*(1024/(k:ℝ))^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2≠0),mul_zero] using
      (tendsto_const_nhds (x:=(8:ℝ))).mul ((tendsto_const_div_atTop_nhds_zero_nat (1024:ℝ)).pow 2)
  apply squeeze_zero' (Eventually.of_forall fun k=>by unfold avoidingFraction;positivity) _ top
  filter_upwards [eventually_ge_atTop 2048] with k big
  exact (avoidingFraction_le_missed _ _ _ (old k)).trans (critical_grid_rate k _ big (Nat.le_refl _))

end Erdos77Grid

#print axioms Erdos77Grid.avoidingFraction_le_missed
#print axioms Erdos77Grid.critical_grid_rate
#print axioms Erdos77Grid.critical_square_completion_fails

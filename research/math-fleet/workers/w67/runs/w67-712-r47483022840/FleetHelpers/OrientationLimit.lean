import FleetHelpers.LocalDefects
import FleetHelpers.FourLocalLimit

noncomputable section
namespace FleetHelpers.OrientationLimit
open Finset Filter
open scoped Topology
open FleetHelpers.OrientationClasses (eligible)
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem normalized (r : V→V→Prop) (asym : ∀ {i j},r i j→¬r j i) (hn : 4≤Fintype.card V) :
    ((FourLocalOrientation.badFour r).card:ℝ)/(Fintype.card V).choose 4≤
      ((LocalDefects.badCycle r).card:ℝ)/(Fintype.card V).choose 4+
      4*(((LocalDefects.badThree r).card:ℝ)/(Fintype.card V).choose 3) := by
  let n := Fintype.card V
  have pos4 : 0<(n.choose 4:ℝ) := by exact_mod_cast Nat.choose_pos hn
  have pos3 : 0<(n.choose 3:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 3≤Fintype.card V)
  have natEq : n.choose 4*4=n.choose 3*(n-3) := by
    simpa using Nat.choose_mul (n:=n) (k:=4) (s:=3) (by decide)
  have realEq : (n.choose 4:ℝ)*4=(n.choose 3:ℝ)*((n-3:ℕ):ℝ) := by exact_mod_cast natEq
  have h : ((FourLocalOrientation.badFour r).card:ℝ)≤
      (LocalDefects.badCycle r).card+(LocalDefects.badThree r).card*((n-3:ℕ):ℝ) := by exact_mod_cast LocalDefects.bound r asym
  apply (div_le_iff₀ pos4).mpr
  rw [add_mul,div_mul_cancel₀ _ pos4.ne']
  have eq : (4*((LocalDefects.badThree r).card/(n.choose 3:ℝ)))*(n.choose 4:ℝ)=
      (LocalDefects.badThree r).card*((n-3:ℕ):ℝ) := by
    have d := congrArg (fun x : ℝ=>(LocalDefects.badThree r).card*x) realEq
    dsimp only at d
    field_simp [pos3.ne']
    linarith only [d]
  rw [eq]
  exact h

/-- A sequence may use arbitrary asymmetric orientations, without a global
partition. Vanishing densities of one-arc triples and induced directed
four-cycles suffice for the limiting five-ninths upper. -/
theorem limiting (H : (n : ℕ)→Finset (Finset (Fin n)))
    (r : (n : ℕ)→Fin n→Fin n→Prop) (d : ℝ)
    (represented : ∀ᶠ n in atTop,(∀ e∈H n,e.card=3) ∧
      (∀ {i j},r n i j→¬r n j i) ∧
      ∀ i j k,({i,j,k}:Finset (Fin n))∈H n→eligible (r n) i j k)
    (edges : Tendsto (fun n=>((H n).card:ℝ)/n.choose 3) atTop (𝓝 d))
    (triples : Tendsto (fun n=>((LocalDefects.badThree (r n)).card:ℝ)/n.choose 3) atTop (𝓝 0))
    (cycles : Tendsto (fun n=>((LocalDefects.badCycle (r n)).card:ℝ)/n.choose 4) atTop (𝓝 0)) :
    d≤5/9 := by
  apply FourLocalLimit.limiting H r d represented edges
  have up : Tendsto (fun n=>((LocalDefects.badCycle (r n)).card:ℝ)/n.choose 4 +
      4*(((LocalDefects.badThree (r n)).card:ℝ)/n.choose 3)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using cycles.add ((tendsto_const_nhds (x:=(4:ℝ))).mul triples)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) up
  · exact Filter.Eventually.of_forall fun _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [represented,eventually_ge_atTop 4] with n h hn
    simpa only [Fintype.card_fin] using normalized (r n) h.2.1 (by simpa only [Fintype.card_fin] using hn)

#print axioms normalized
#print axioms limiting
end FleetHelpers.OrientationLimit

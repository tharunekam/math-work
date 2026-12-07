import WilsonPlaquetteObservable
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace W9061591.WilsonConstruction

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false in
theorem nontrivial_image_of_simple (g : GaugeGroup) (simple : g.IsSimple) :
    ∃ u : g.image, u ≠ 1 := by
  obtain ⟨X,hX,Y,_,hcomm⟩ := simple.1
  have hx : X ≠ 0 := by
    intro he
    exact hcomm (by simp [he])
  by_contra! all
  let M := Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ
  have path : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => (1 : M) := by
    funext t
    obtain ⟨u,hu⟩ := (g.generates X).mp hX t
    rw [← hu, all u]
    rfl
  have derivative := hasDerivAt_exp_smul_const X (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at derivative
  rw [path] at derivative
  exact hx (derivative.unique (hasDerivAt_const 0 (1 : M)))

noncomputable def singleLink {g : GaugeGroup} {l : ℕ+} (x : Site l) (i : Axis) (u : g.image) :
    Configuration g l := fun e => if e=(x,i) then u else 1

theorem plaquette_singleLink {g : GaugeGroup} {l : ℕ+} (large : 1 < l.val)
    (x : Site l) (i j : Axis) (distinct : i ≠ j) (u : g.image) :
    plaquette (singleLink x i u) x i j = u := by
  have nonzero : (Pi.single j 1 : Site l) ≠ 0 := by
    intro h
    have hj := congrArg (fun y : Site l => y j) h
    have zero : (1 : ZMod l.val) = 0 := by simpa using hj
    exact (ne_of_gt large) (ZMod.one_eq_zero_iff.mp zero)
  have translated : x + Pi.single j 1 ≠ x := by
    intro h
    apply nonzero
    exact add_left_cancel (a := x) (show x+Pi.single j 1=x+0 by simpa only [add_zero] using h)
  have h2 : (x+Pi.single i 1,j) ≠ (x,i) := fun h => distinct (congrArg Prod.snd h).symm
  have h3 : (x+Pi.single j 1,i) ≠ (x,i) := fun h => translated (congrArg Prod.fst h)
  have h4 : (x,j) ≠ (x,i) := fun h => distinct (congrArg Prod.snd h).symm
  simp [plaquette,singleLink,h2,h3,h4]

theorem plaquette_surjective {g : GaugeGroup} {l : ℕ+} (large : 1 < l.val)
    (x : Site l) (i j : Axis) (distinct : i ≠ j) :
    Function.Surjective (fun U : Configuration g l => plaquette U x i j) :=
  fun u => ⟨singleLink x i u, plaquette_singleLink large x i j distinct u⟩

theorem actual_holonomy_nonconstant (g : GaugeGroup) (simple : g.IsSimple)
    (N p : ℕ) (x : Site (latticeSize N p)) (i j : Axis) (distinct : i ≠ j) :
    ∃ U V : Configuration g (latticeSize N p), plaquette U x i j ≠ plaquette V x i j := by
  have large : 1 < (latticeSize N p).val := by
    change 1 < (p+2)*(N+2)
    nlinarith
  obtain ⟨u,hu⟩ := nontrivial_image_of_simple g simple
  obtain ⟨U,hU⟩ := plaquette_surjective (g := g) large x i j distinct u
  obtain ⟨V,hV⟩ := plaquette_surjective (g := g) large x i j distinct 1
  exact ⟨U,V,by simpa only [hU,hV] using hu⟩
end W9061591.WilsonConstruction

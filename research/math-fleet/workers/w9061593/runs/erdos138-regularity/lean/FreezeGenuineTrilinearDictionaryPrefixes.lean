import OriginalTrilinearPrefixNumericBudget
import PolynomialOriginalPlanarHost

namespace E138Regularity.PhysicalProbeSampling

/-- Natural sizes used in the nested disjoint ordinary partitions for
one physical trilinear dictionary. Each entry is independent of both
the field size and the two as-yet unchosen coarse origins. -/
structure OriginalTrilinearGridSizes where
  k : ℕ
  linearPrecision : ℕ
  linearScale : ℕ
  innerWidth : ℕ
  squarePrecision : ℕ
  squareScale : ℕ
  outerWidth : ℕ
  mixedWeight : ℕ
  cubePrecision : ℕ
  cubeScale : ℕ

def originalTrilinearGridSizes (m J : ℕ) : OriginalTrilinearGridSizes :=
  let k := 2*J
  let u := 64*k
  let T := u^m
  let A := 2*T*J
  let v := 128*k*T*A
  let S := originalTaylorHorizon (Fintype.card (Fin m × Bool)) v
  let E := 2*S*A
  let N := 2*T*A*S^2*E+T*A^2*S^3
  let w := 64*k*N
  ⟨k,u,T,A,v,S,E,N,w,originalTaylorHorizon m w⟩

private theorem original_taylor_horizon_positive (m u : ℕ) (up : 0<u) : 0<originalTaylorHorizon m u := by
  unfold originalTaylorHorizon
  split
  · decide
  · rename_i nz
    have positive : 0<m := Nat.pos_of_ne_zero nz
    positivity

/-- All prefixes in an entire adaptive three-stage hierarchy are in
the genuine Bohr neighborhood. The cubic scale is fixed globally, the
square scale is fixed on each pair of coarse cells, and the final
linear scale is fixed on each pair of later cells. -/
theorem freeze_genuine_trilinear_dictionary_prefixes {p : ℕ} [Fact p.Prime]
    (m J : ℕ) (jp : 0<J) (A B C D : Fin m → ZMod p) (q : ZMod p) :
    let Z := originalTrilinearGridSizes m J
    ∃ r : ℕ, 0<r ∧ r≤Z.cubeScale ∧
      ∀ a b : ZMod p, ∃ s : ℕ, 0<s ∧ s≤Z.squareScale ∧
        ∀ e f : ℕ, e≤Z.outerWidth → f≤Z.outerWidth →
          ∃ t : ℕ, 0<t ∧ t≤Z.linearScale ∧ ∀ i (x y k : ℕ),
            x≤Z.innerWidth → y≤Z.innerWidth → k≤Z.k →
            let X := a+(r:ZMod p)*((e:ZMod p)+(s:ZMod p)*(x:ZMod p))
            let Y := b+(r:ZMod p)*((f:ZMod p)+(s:ZMod p)*(y:ZMod p))
            originalPhaseDisplacement ZMod.stdAddChar
              ((k:ZMod p)*(q*(r:ZMod p)*s*t*(A i+B i*X+C i*Y+D i*X*Y)))≤1 := by
  intro Z
  have kp : 0<Z.k := by change 0<2*J; positivity
  have up : 0<Z.linearPrecision := by change 0<64*Z.k; positivity
  have tp : 0<Z.linearScale := pow_pos up _
  have ap : 0<Z.innerWidth := by change 0<2*Z.linearScale*J; positivity
  have vp : 0<Z.squarePrecision := by change 0<128*Z.k*Z.linearScale*Z.innerWidth; positivity
  have sp : 0<Z.squareScale := original_taylor_horizon_positive _ _ vp
  have Np : 0<Z.mixedWeight := by
    change 0<2*Z.linearScale*Z.innerWidth*Z.squareScale^2*Z.outerWidth+
      Z.linearScale*Z.innerWidth^2*Z.squareScale^3
    positivity
  have wp : 0<Z.cubePrecision := by change 0<64*Z.k*Z.mixedWeight; positivity
  obtain ⟨r,rp,rc,outer⟩ := choose_genuine_trilinear_freezing_scales m A B C D q
    Z.linearPrecision Z.squarePrecision Z.cubePrecision up vp wp
  refine ⟨r,rp,rc,?_⟩
  intro a b
  obtain ⟨s,ss,bound,inner⟩ := outer a b
  refine ⟨s,ss,bound,?_⟩
  intro e f he hf
  obtain ⟨t,tt,small,local⟩ := inner e f
  refine ⟨t,tt,small,?_⟩
  intro i x y k hx hy hk X Y
  exact (local i x y k).trans (original_trilinear_prefix_numeric_budget
    Z.k Z.linearScale Z.innerWidth Z.squareScale Z.outerWidth kp tp ap sp hk small hx hy bound he hf)

end E138Regularity.PhysicalProbeSampling

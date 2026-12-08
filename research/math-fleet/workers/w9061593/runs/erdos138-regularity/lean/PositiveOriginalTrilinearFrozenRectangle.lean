import FreezeGenuineTrilinearDictionaryPrefixes
import ComposeGenuineMarkedRectangleRefinements

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher

def originalTrilinearParentWidth (m J : ℕ) : ℕ :=
  let Z := originalTrilinearGridSizes m J
  Z.cubeScale*(Z.squareScale*(Z.linearScale*J))

/-- For fixed dictionary dimension the entire adaptive trilinear cut
requires only a polynomial in the requested final side. -/
theorem polynomial_original_trilinear_parent_width (m : ℕ) :
    HasNaturalPolynomialBound (originalTrilinearParentWidth m) := by
  let Z := fun J => originalTrilinearGridSizes m J
  have K : HasNaturalPolynomialBound (fun J => (Z J).k) :=
    (natural_polynomial_bound_const 2).mul natural_polynomial_bound_id
  have T : HasNaturalPolynomialBound (fun J => (Z J).linearScale) :=
    ((natural_polynomial_bound_const 64).mul K).pow m
  have A : HasNaturalPolynomialBound (fun J => (Z J).innerWidth) :=
    ((natural_polynomial_bound_const 2).mul T).mul natural_polynomial_bound_id
  have V : HasNaturalPolynomialBound (fun J => (Z J).squarePrecision) :=
    (((natural_polynomial_bound_const 128).mul K).mul T).mul A
  have S : HasNaturalPolynomialBound (fun J => (Z J).squareScale) :=
    (polynomial_original_taylor_horizon _).comp V
  have E : HasNaturalPolynomialBound (fun J => (Z J).outerWidth) :=
    ((natural_polynomial_bound_const 2).mul S).mul A
  have N : HasNaturalPolynomialBound (fun J => (Z J).mixedWeight) :=
    (((((natural_polynomial_bound_const 2).mul T).mul A).mul (S.pow 2)).mul E).add ((T.mul (A.pow 2)).mul (S.pow 3))
  have U : HasNaturalPolynomialBound (fun J => (Z J).cubePrecision) := ((natural_polynomial_bound_const 64).mul K).mul N
  have R : HasNaturalPolynomialBound (fun J => (Z J).cubeScale) := (polynomial_original_taylor_horizon _).comp U
  exact R.mul (S.mul (T.mul natural_polynomial_bound_id))

/-- On a single genuine rectangle from the actual sparse marked parent,
one common stride freezes all original biaffine generator characters for
every marked direction and every later height prefix through 2J. -/
theorem positive_original_trilinear_frozen_rectangle {p W H : ℕ} [Fact p.Prime]
    (m J : ℕ) (jp : 0<J) (A B C D : Fin m → ZMod p) (q : ZMod p)
    (S₀ : Finset (Fin W × Fin H)) {δ : ℝ} (dp : 0<δ) (mass : δ*((W*H:ℕ):ℝ)≤S₀.card)
    (wroom : originalTrilinearParentWidth m J≤W) (hroom : originalTrilinearParentWidth m J≤H) :
    ∃ step : ℕ, 0<step ∧ step*J≤originalTrilinearParentWidth m J ∧
      ∃ R : OriginalMarkedRectangleRefinement step J S₀ δ, ∀ i (x : Fin R.w) (y : Fin R.h) (k : ℕ), k≤2*J →
        let X := ((R.x x).val:ZMod p)
        let Y := ((R.y y).val:ZMod p)
        originalPhaseDisplacement ZMod.stdAddChar
          ((k:ZMod p)*((step:ZMod p)*q)*(A i+B i*X+C i*Y+D i*X*Y))≤1 := by
  classical
  let Z := originalTrilinearGridSizes m J
  have up : 0<Z.linearPrecision := by change 0<64*(2*J); positivity
  have tp : 0<Z.linearScale := pow_pos up _
  have ap : 0<Z.innerWidth := by change 0<2*Z.linearScale*J; positivity
  have kp : 0<Z.k := by change 0<2*J; positivity
  have vp : 0<Z.squarePrecision := by change 0<128*Z.k*Z.linearScale*Z.innerWidth; positivity
  have sp : 0<Z.squareScale := original_taylor_horizon_positive _ _ vp
  obtain ⟨r,rp,rc,outer⟩ := freeze_genuine_trilinear_dictionary_prefixes m J jp A B C D q
  let L := Z.linearScale*J
  let G := Z.squareScale*L
  have lp : 0<L := Nat.mul_pos tp jp
  have gp : 0<G := Nat.mul_pos sp lp
  have rg : r*G≤originalTrilinearParentWidth m J := Nat.mul_le_mul_right G rc
  obtain ⟨P⟩ := select_genuine_marked_rectangle_step rp gp (rg.trans wroom) (rg.trans hroom) S₀ dp mass
  obtain ⟨s,ss,sc,inner⟩ := outer (P.x₀:ZMod p) (P.y₀:ZMod p)
  have sl : s*L≤G := Nat.mul_le_mul_right L sc
  obtain ⟨Q⟩ := select_genuine_marked_rectangle_step ss lp (sl.trans P.wlo) (sl.trans P.hlo) P.marks dp P.mass
  have emax : Z.outerWidth=2*(2*G) := by change 2*Z.squareScale*(2*Z.linearScale*J)=2*(2*(Z.squareScale*(Z.linearScale*J))); ring
  have cap : 2*G≤Z.outerWidth := by rw [emax]; omega
  have ex : Q.x₀≤Z.outerWidth := Q.xstart.le.trans (P.whi.le.trans cap)
  have ey : Q.y₀≤Z.outerWidth := Q.ystart.le.trans (P.hhi.le.trans cap)
  obtain ⟨t,tpos,tc,local⟩ := inner Q.x₀ Q.y₀ ex ey
  have tj : t*J≤L := Nat.mul_le_mul_right J tc
  obtain ⟨V⟩ := select_genuine_marked_rectangle_step tpos jp (tj.trans Q.wlo) (tj.trans Q.hlo) Q.marks dp Q.mass
  let R := (P.compose Q).compose V
  have stepCap : (r*s*t)*J≤originalTrilinearParentWidth m J := calc
    _ = r*(s*(t*J)) := by ring
    _ ≤ r*G := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left s tj).trans sl)
    _ ≤ _ := rg
  refine ⟨r*s*t,Nat.mul_pos (Nat.mul_pos rp ss) tpos,stepCap,R,?_⟩
  intro i x y k hk X Y
  have aimax : Z.innerWidth=2*L := by change 2*Z.linearScale*J=2*(Z.linearScale*J); ring
  have xx : (V.x x).val≤Z.innerWidth := by rw [aimax]; exact (V.x x).isLt.le.trans Q.whi.le
  have yy : (V.y y).val≤Z.innerWidth := by rw [aimax]; exact (V.y y).isLt.le.trans Q.hhi.le
  have frozen := local i (V.x x).val (V.y y).val k xx yy hk
  have cx : X=(P.x₀:ZMod p)+(r:ZMod p)*((Q.x₀:ZMod p)+(s:ZMod p)*((V.x x).val:ZMod p)) := by
    change ((P.x (Q.x (V.x x))).val:ZMod p)=_
    rw [P.xval,Q.xval]; push_cast; ring
  have cy : Y=(P.y₀:ZMod p)+(r:ZMod p)*((Q.y₀:ZMod p)+(s:ZMod p)*((V.y y).val:ZMod p)) := by
    change ((P.y (Q.y (V.y y))).val:ZMod p)=_
    rw [P.yval,Q.yval]; push_cast; ring
  rw [cx,cy]
  convert frozen using 1 <;> congr 1 <;> push_cast <;> ring

end E138Regularity.PhysicalProbeSampling

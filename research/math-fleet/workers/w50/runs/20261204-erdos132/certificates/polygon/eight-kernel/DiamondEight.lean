import DiamondPairEquations
import DiamondSemilinear

namespace Erdos132.DiamondElimination
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1500000

/-- Projection of a diamond and a coordinatewise doubled diamond has
at most eight distinct ordered pairs of nonzero coordinates. -/
theorem eight (S : Finset (ℂ×ℂ)) (a b c e h A B C₀ E H : ℂ)
    (an : a≠0) (bn : b≠0) (cn : c≠0) (en : e≠0) (hn : h≠0) (EN : E≠0)
    (nz : ∀p∈S,p.1≠0 ∧ p.2≠0)
    (old : ∀p∈S,DiamondPhysical.diamond a b c e h p.1 p.2=0)
    (newEq : ∀p∈S,DiamondPhysical.diamond A B C₀ E H (p.1^2) (p.2^2)=0) :
    S.card≤8 := by
  classical
  let L := DiamondBranch.line a b c
  let D := num A B C₀
  let d := e*h
  let u := E/e^2
  let v := H/h^2
  let M : ℂ[X] := L^2-C (2*d)*X^2
  let G := DiamondBranch.branch a b c d
  let J : ℂ[X] := C 2*D+C (u+v)*M
  let W : ℂ[X] := C (u-v)*L
  have dn : d≠0 := mul_ne_zero en hn
  have un : u≠0 := div_ne_zero EN (pow_ne_zero _ en)
  have data (x y : ℂ) (hp : (x,y)∈S) :
      L.eval x= -x*(e*y+h/y) ∧ (e*y)*(h/y)=d ∧
      D.eval x= -x^2*(u*(e*y)^2+v*(h/y)^2) :=
    relations a b c e h A B C₀ E H x y en hn (nz _ hp).1 (nz _ hp).2 (old _ hp) (newEq _ hp)
  have first (x y : ℂ) (hp : (x,y)∈S) :
      M.eval x = x^2*((e*y)^2+(h/y)^2) := by
    obtain ⟨hl,hr,_⟩ := data x y hp
    simp only [M,eval_sub,eval_mul,eval_C,eval_X,eval_pow,hl,←hr]
    ring
  have sign (x y : ℂ) (hp : (x,y)∈S) :
      J.eval x=x*W.eval x*(e*y-h/y) := by
    obtain ⟨hl,_,hd⟩ := data x y hp
    simp only [J,W,eval_add,eval_mul,eval_C,hd,first x y hp,hl]
    ring
  have branchEval (x y : ℂ) (hp : (x,y)∈S) :
      G.eval x=x^2*(e*y-h/y)^2 := by
    obtain ⟨hl,hr,_⟩ := data x y hp
    change ((L^2-C (4*d)*X^2) : ℂ[X]).eval x=_
    simp only [eval_sub,eval_mul,eval_C,eval_X,eval_pow,hl,←hr]
    ring
  have two (x : ℂ) : (S.filter (fun p => p.1=x)).card≤2 :=
    two_seconds S a b c e h en (fun p hp => (nz p hp).2) old x
  by_cases same : u=v
  · let Q : ℂ[X] := D+C u*M
    have vanish (x y : ℂ) (hp : (x,y)∈S) : Q.eval x=0 := by
      have hD := (data x y hp).2.2
      simp only [Q,eval_add,eval_mul,eval_C,hD,first x y hp,←same]
      ring
    have nonzero : Q≠0 := by
      intro z
      have slope : Q.derivative.eval 0=2*u*c*a := by
        simp [Q,D,num,M,L,DiamondBranch.line,derivative_mul,derivative_pow]
        <;> ring
      rw [z,derivative_zero,eval_zero] at slope
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) un) cn) an slope.symm
    have deg : Q.natDegree≤4 := by
      dsimp [Q,D,num,M,L,DiamondBranch.line]
      compute_degree
    let I := S.image Prod.fst
    have bound : I.card≤4 := by
      by_contra! large
      have check (x : ℂ) (hx : x∈I) : Q.eval x=0 := by
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
        exact vanish p.1 p.2 hp
      exact nonzero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q I check (by omega))
    have count : S.card≤2*I.card := card_le_mul_card_image_of_maps_to
      (fun p hp => mem_image_of_mem Prod.fst (show p∈S from hp)) 2 (fun x _ => two x)
    omega
  · let P : ℂ[X] := J^2-W^2*G
    have wn : W≠0 := by
      intro zero
      have constant : W.eval 0=(u-v)*c := by simp [W,L,DiamondBranch.line]
      rw [zero,eval_zero] at constant
      exact mul_ne_zero (sub_ne_zero.mpr same) cn constant.symm
    obtain ⟨z,sz⟩ := DiamondBranch.simple a b c d an bn cn dn
    have pn : P≠0 := DiamondBranch.difference_ne wn (show rootMultiplicity z G=1 from sz)
    have deg : P.natDegree≤8 := by
      dsimp [P,J,W,D,num,G,DiamondBranch.branch,M,L,DiamondBranch.line]
      compute_degree
    have vanish (x y : ℂ) (hp : (x,y)∈S) : P.eval x=0 := by
      simp only [P,eval_sub,eval_mul,eval_pow,sign x y hp,branchEval x y hp]
      ring
    apply le_trans _ deg
    apply DiamondBranch.charge S Prod.fst P pn (fun p hp => vanish p.1 p.2 hp)
    intro x
    let F := S.filter (fun p => p.1=x)
    change F.card≤rootMultiplicity x P
    by_cases nonempty : F.Nonempty
    · obtain ⟨⟨i,y⟩,hi⟩ := nonempty
      obtain ⟨iy,eqi⟩ := mem_filter.mp hi
      change i=x at eqi
      subst i
      have nx := (nz (x,y) iy).1
      have px : P.IsRoot x := vanish x y iy
      by_cases wx : W.eval x=0
      · have jz : J.eval x=0 := by rw [sign x y iy,wx];ring
        have derivative : P.derivative.IsRoot x := by
          change P.derivative.eval x=0
          simp [P,derivative_sub,derivative_pow,derivative_mul,jz,wx]
        exact (two x).trans ((one_lt_rootMultiplicity_iff_isRoot pn).mpr ⟨px,derivative⟩)
      · have single : F.card≤1 := by
          apply card_le_one.mpr
          rintro ⟨i,s⟩ hi ⟨j,t⟩ hj
          obtain ⟨hs,eqi⟩ := mem_filter.mp hi
          obtain ⟨jt,eqj⟩ := mem_filter.mp hj
          change i=x at eqi
          change j=x at eqj
          subst i
          subst j
          have sums : e*s+h/s=e*t+h/t := by
            apply mul_left_cancel₀ (neg_ne_zero.mpr nx)
            exact (data x s hs).1.symm.trans (data x t jt).1
          have diffs : e*s-h/s=e*t-h/t := by
            apply mul_left_cancel₀ (mul_ne_zero nx wx)
            exact (sign x s hs).symm.trans (sign x t jt)
          have close : e*s=e*t := by linear_combination (1/2 : ℂ)*sums+(1/2 : ℂ)*diffs
          exact Prod.ext rfl (mul_left_cancel₀ en close)
        exact single.trans ((rootMultiplicity_pos pn).mpr px)
    · rw [not_nonempty_iff_eq_empty.mp nonempty]
      simp

/-- The complete eight-pair bound on arbitrary complex coefficients at
odd regular roots, including transcendental physical observers. -/
theorem odd_grid {m : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (odd : Nat.Coprime 2 m) (small : 2<m) (S : Finset (ℂ×ℂ)) (a b c e h : ℂ)
    (an : a≠0) (bn : b≠0) (cn : c≠0) (en : e≠0) (hn : h≠0)
    (roots : ∀p∈S,p.1^m=1 ∧ p.2^m=1)
    (first : ∀p∈S,DiamondPhysical.diamond a b c e h p.1 p.2=0) : S.card≤8 := by
  obtain ⟨A,B,C₀,E,H,_,_,_,EN,_,second⟩ := DiamondSemilinear.powered prim odd small a b c e h an bn cn en hn
  have nz (w : ℂ) (wr : w^m=1) : w≠0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne m)] at wr
    exact zero_ne_one wr
  exact eight S a b c e h A B C₀ E H an bn cn en hn EN
    (fun p hp => ⟨nz _ (roots p hp).1,nz _ (roots p hp).2⟩) first
    (fun p hp => second _ _ (roots p hp).1 (roots p hp).2 (first p hp))

/-- Count ordered pairs of actual sites in the odd polygon giving equal
Euclidean spoke lengths to noncentral observers at unequal radii. -/
theorem physical_eight {m : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (odd : Nat.Coprime 2 m) (small : 2<m) (S : Finset (ℂ×ℂ)) (p q : ℂ)
    (pn : p≠0) (qn : q≠0) (unequal : ‖p‖≠‖q‖)
    (roots : ∀e∈S,e.1^m=1 ∧ e.2^m=1) :
    (S.filter (fun e => dist p e.1=dist q e.2)).card≤8 := by
  classical
  apply DiamondPhysical.ordered_bound S p q pn qn unequal
    (fun e he => ⟨Complex.norm_eq_one_of_pow_eq_one (roots e he).1 (NeZero.ne m),
      Complex.norm_eq_one_of_pow_eq_one (roots e he).2 (NeZero.ne m)⟩) 8
  intro a b c e h an bn cn en hn
  apply odd_grid prim odd small _ a b c e h an bn cn en hn
  · intro i hi
    exact roots i (mem_filter.mp hi).1
  · intro i hi
    exact (mem_filter.mp hi).2

end Erdos132.DiamondElimination
#print axioms Erdos132.DiamondElimination.eight
#print axioms Erdos132.DiamondElimination.odd_grid
#print axioms Erdos132.DiamondElimination.physical_eight

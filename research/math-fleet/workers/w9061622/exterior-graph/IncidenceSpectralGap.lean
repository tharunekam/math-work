module

public import CoreModeEnergy
public import CoreLabelEnumeration
public import ExteriorPairGraph

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem sum_nonneg {n : Nat} (f : Fin n → Int) (pos : ∀ i, 0≤f i) : 0≤isum f := by
  have go (l : List (Fin n)) : 0≤ionList f l := by
    induction l with
    | nil => exact Int.le_refl _
    | cons a l ih => exact Int.add_nonneg (pos a) ih
  exact go _

private theorem one_sq (x : Int) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem four_sum (f : Fin 4 → Int) : isum f=f 0+f 1+f 2+f 3 := by
  change f 0+(f 1+(f 2+(f 3+0)))=_
  omega

/-- The lower bound −2 for the leave form is an explicit sum of four
squares on each marked component. -/
theorem leave_form_lower (F : Family p s q) (x : Fin (4*p) → Int) :
    0 ≤ inner x (action (coreLeave F) x)+2*inner x x := by
  unfold inner
  rw [←isum_scale,←isum_add,←core_label_isum F]
  apply sum_nonneg
  intro i
  rw [four_sum]
  simp only [leave_action_on_square]
  let a := x (F.label i 0)
  let b := x (F.label i 1)
  let c := x (F.label i 2)
  let d := x (F.label i 3)
  change 0≤a*(b+d)+2*(a*a)+(b*(a+c)+2*(b*b))+(c*(b+d)+2*(c*c))+(d*(a+c)+2*(d*d))
  have id : a*(b+d)+2*(a*a)+(b*(a+c)+2*(b*b))+(c*(b+d)+2*(c*c))+(d*(a+c)+2*(d*d))=
      (a+b)*(a+b)+(b+c)*(b+c)+(c+d)*(c+d)+(d+a)*(d+a) := by grind only
  rw [id]
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (one_sq _) (one_sq _)) (one_sq _)) (one_sq _)

private theorem act_plus {m n : Nat} (A B : NatMatrix m n) (x : Fin n→Int) :
    action (plus A B) x=fun i => action A x i+action B x i := by
  funext i
  unfold action plus
  rw [←isum_add]
  exact isum_congr (fun j => by rw [Int.natCast_add,Int.add_mul])

private theorem act_diag {n : Nat} (k : Nat) (x : Fin n→Int) :
    action (diagonal k) x=fun i => (k:Int)*x i := by
  funext i
  unfold action diagonal
  rw [isum_congr (g:=fun j => if j=i then (k:Int)*x i else 0) (fun j => ?_),isum_delta]
  by_cases e : j=i
  · subst j; simp
  · simp [e,Ne.symm e]

private theorem dot_add {n : Nat} (x y z : Fin n→Int) :
    inner x (fun i => y i+z i)=inner x y+inner x z := by
  unfold inner
  rw [←isum_add]
  exact isum_congr (fun i => Int.mul_add ..)

private theorem dot_zero {n : Nat} (x : Fin n→Int) : inner x (fun _ => 0)=0 := by
  unfold inner
  simp only [Int.mul_zero]
  exact (show isum (fun _ : Fin n => ((0:Nat):Int))=0 by rw [←isum_cast,sum_const]; simp)

/-- The Gram of the original exterior incidence has centered quadratic
form at most (q+4) times the squared norm. -/
theorem centered_gram_bound (F : Family p s q) (x : Fin (4*p)→Int) (centered : isum x=0) :
    inner x (action (coreGram F) x)≤((q:Int)+4)*inner x x := by
  have id := congrArg (fun M => action M x) (core_gram_identity F)
  change action (plus (plus (product (coreAdj F) (coreAdj F)) (coreGram F)) (coreLeave F)) x =
    action (plus allOnes (diagonal (q+2))) x at id
  have jzero : action (allOnes : NatMatrix (4*p) (4*p)) x=fun _ => 0 := by
    funext i
    simpa [action,allOnes] using centered
  rw [act_plus,act_plus,act_plus,action_product,act_diag,jzero] at id
  have form := congrArg (inner x) id
  simp only [dot_add,Int.zero_add,inner_scale_right,Int.natCast_add] at form
  have sym : transposed (coreAdj F)=coreAdj F := by
    funext i j
    exact congrArg Bool.toNat (F.symmetric _ _)
  have pos := inner_self_nonnegative (action (coreAdj F) x)
  rw [adjoint_action,sym] at pos
  have lb := leave_form_lower F x
  grind only

/-- Integer functions constant across any common exterior endpoint. -/
def IncidenceConstant (F : Family p s q) (x : Fin (4*p)→Int) : Prop :=
  ∀ i j w, F.adjacent (.inl i) (.inr w)=true → F.adjacent (.inl j) (.inr w)=true → x i=x j

/-- The indicator of every union of edge-components, or any integer function
constant on those components, has the principal Gram eigenvalue. -/
theorem incidence_constant_eigen (F : Family p s q) (x : Fin (4*p)→Int) (h : IncidenceConstant F x) :
    action (coreGram F) x=fun i => ((4*p-(q*q+q+1):Nat):Int)*x i := by
  unfold coreGram
  rw [action_product]
  funext i
  change isum (fun w => (crossAdj F i w:Int)*action (transposed (crossAdj F)) x w)=_
  have point (w : Fin s) : (crossAdj F i w:Int)*action (transposed (crossAdj F)) x w =
      x i*((crossAdj F i w * coreNeighbors F w:Nat):Int) := by
    by_cases ed : F.adjacent (.inl i) (.inr w)=true
    · have active : crossAdj F i w=1 := by simp [crossAdj,ed]
      rw [active,Nat.one_mul]
      simp only [Int.natCast_one,Int.one_mul]
      unfold action transposed
      rw [show ((coreNeighbors F w):Int)=isum (fun j => (crossAdj F j w:Int)) from isum_cast _,←isum_scale]
      apply isum_congr
      intro j
      by_cases ej : F.adjacent (.inl j) (.inr w)=true
      · rw [h i j w ed ej,Int.mul_comm]
      · simp [crossAdj,Bool.eq_false_iff.mpr ej]
    · simp [crossAdj,Bool.eq_false_iff.mpr ed]
  rw [isum_congr point,isum_scale,←isum_cast,incidence_times_degree,Int.mul_comm]

private theorem norm_positive {n : Nat} (x : Fin n→Int) (u : Fin n) (hu : x u≠0) : 0<inner x x := by
  have nonnegative (a : Fin n) : 0≤x a*x a-(if a=u then x u*x u else 0) := by
    by_cases e : a=u
    · subst a; simp
    · simpa [e] using one_sq (x a)
  have part := sum_nonneg _ nonnegative
  have add (a : Fin n) : x a*x a=(x a*x a-(if a=u then x u*x u else 0))+
      (if a=u then x u*x u else 0) := by omega
  unfold inner
  rw [isum_congr add,isum_add,isum_delta]
  have neq : x u*x u≠0 := fun h => (Int.mul_eq_zero.mp h).elim hu hu
  have ns := one_sq (x u)
  omega

/-- If the principal Gram eigenvalue exceeds q+4 then all core vertices
belong to the same edge-component of the exterior incidence. This
formulation uses its exact equivalent property for integer observables. -/
theorem incidence_constants_are_constant (F : Family p s q) (gap : q+4<4*p-(q*q+q+1))
    (x : Fin (4*p)→Int) (h : IncidenceConstant F x) (i j : Fin (4*p)) : x i=x j := by
  let n : Int := (4*p:Nat)
  let y := fun u => n*x u-isum x
  have constantSum (c : Int) : isum (fun _ : Fin (4*p) => c)=n*c := by
    have ones := isum_cast (fun _ : Fin (4*p) => 1)
    rw [sum_const] at ones
    simp only [Nat.mul_one,Int.natCast_one] at ones
    rw [show (fun _ : Fin (4*p) => c)=(fun _ : Fin (4*p) => c*(1:Int)) from funext (fun _ => (Int.mul_one _).symm),
      isum_scale,←ones,Int.mul_comm]
  have centered : isum y=0 := by
    change isum (fun u => n*x u+ -(isum x))=0
    rw [isum_add,isum_scale,constantSum,Int.mul_neg]; omega
  have hY : IncidenceConstant F y := fun a b w ha hb => by simp [y,h a b w ha hb]
  have bound := centered_gram_bound F y centered
  rw [incidence_constant_eigen F y hY,inner_scale_right] at bound
  have both (u : Fin (4*p)) : y u=0 := by
    apply Classical.byContradiction
    intro ne
    have normpos := norm_positive y u ne
    have intGap : ((q:Int)+4)<((4*p-(q*q+q+1):Nat):Int) := by omega
    exact (Int.not_le.mpr (Int.mul_lt_mul_of_pos_right intGap normpos)) bound
  have zeroI := both i
  have zeroJ := both j
  have nz : n≠0 := by dsimp [n]; have hi := i.isLt; omega
  exact Int.eq_of_mul_eq_mul_left nz (by show n*x i=n*x j; dsimp [y] at zeroI zeroJ; omega)

#print axioms centered_gram_bound
#print axioms incidence_constant_eigen
#print axioms incidence_constants_are_constant

end Erdos552.ExteriorGraph

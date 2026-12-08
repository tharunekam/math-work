module

public import IncidenceSpectralGap
import all IncidenceSpectralGap
import all CoreModeEnergy

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem sum_const_int {n : Nat} (c : Int) : isum (fun _ : Fin n => c)=(n:Int)*c := by
  have ones := isum_cast (fun _ : Fin n => 1)
  rw [sum_const] at ones
  simp only [Nat.mul_one,Int.natCast_one] at ones
  rw [show (fun _ : Fin n => c)=(fun _ : Fin n => c*(1:Int)) from funext (fun _ => (Int.mul_one _).symm),
    isum_scale,←ones,Int.mul_comm]

private theorem leave_sum (F : Family p s q) (x : Fin (4*p)→Int) :
    isum (action (coreLeave F) x)=2*isum x := by
  let one : Fin (4*p) → Int := fun _ => 1
  have reg : action (coreLeave F) one=fun _ => 2 := by
    funext u
    obtain ⟨i,j,rfl⟩ := F.cover u
    rw [leave_action_on_square]; rfl
  have h := adjoint_action (coreLeave F) x one
  rw [coreLeave_symmetric,reg,inner_constant] at h
  rw [inner_constant,Int.one_mul] at h
  exact h

private theorem positive_projection (F : Family p s q) (x : Fin (4*p)→Int) (i : Fin p) :
    action (coreLeave F) (action (coreLeave F) x) (F.label i 0)+2*action (coreLeave F) x (F.label i 0) =
    2*isum (fun a => x (F.label i a)) := by
  simp only [leave_action_on_square]
  change (x (F.label i 0)+x (F.label i 2)+(x (F.label i 0)+x (F.label i 2)))+
    2*(x (F.label i 1)+x (F.label i 3))=2*(x (F.label i 0)+(x (F.label i 1)+(x (F.label i 2)+(x (F.label i 3)+0))))
  omega

/-- A gap above q forces each incidence-component observable to have
exactly the same sum on every marked square, even when λ≤q+4. -/
theorem incidence_square_sums (F : Family p s q) (gap : q<4*p-(q*q+q+1))
    (x : Fin (4*p)→Int) (cx : IncidenceConstant F x) (i j : Fin p) :
    isum (fun a => x (F.label i a))=isum (fun a => x (F.label j a)) := by
  let n : Int := (4*p:Nat)
  let y (u) := n*x u-isum x
  let l : Int := (4*p-(q*q+q+1):Nat)
  let L := coreLeave F
  let H := coreGram F
  let first := action L y
  let second := action L first
  let z (u) := second u+2*first u
  have centered : isum y=0 := by
    change isum (fun u => n*x u+ -(isum x))=0
    rw [isum_add,isum_scale,sum_const_int,Int.mul_neg]
    dsimp [n]; omega
  have cy : IncidenceConstant F y := fun a b w ha hb => by simp [y,cx a b w ha hb]
  have ey : action H y=fun v => l*y v := incidence_constant_eigen F y cy
  have comm (t : Fin (4*p)→Int) : action H (action L t)=action L (action H t) := by
    rw [←action_product,←action_product,gram_commutes_leave F]
  have e1 : action H first=fun v => l*first v := by
    change action H (action L y)=_
    rw [comm,ey,action_scale]
  have e2 : action H second=fun v => l*second v := by
    change action H (action L first)=_
    rw [comm,e1,action_scale]
  have ez : action H z=fun v => l*z v := by
    change action H (fun v => second v+2*first v)=_
    rw [action_add,action_scale,e1,e2]
    funext v
    dsimp [z]; grind only
  have mode : IsLeaveMode F 2 z := by
    change action L (fun u => second u+2*first u)=_
    rw [action_add,action_scale,show action L second=fun u => 4*first u from leave_cubic_action F y]
    funext u
    change 4*first u+2*second u=2*(second u+2*first u); omega
  have c1 : isum first=0 := by change isum (action (coreLeave F) y)=_; rw [leave_sum,centered,Int.mul_zero]
  have c2 : isum second=0 := by change isum (action (coreLeave F) first)=_; rw [leave_sum,c1,Int.mul_zero]
  have cz : isum z=0 := by change isum (fun u => second u+2*first u)=_; rw [isum_add,isum_scale,c1,c2]; decide
  have bound := mode_energy F z mode
  have gram : inner (action (transposed (crossAdj F)) z) (action (transposed (crossAdj F)) z)=l*inner z z := by
    rw [adjoint_action,←action_product]
    change inner z (action H z)=_
    rw [ez,inner_scale_right]
  rw [gram,cz] at bound
  have nonneg := inner_self_nonnegative (action (coreAdj F) z)
  have upper : l*inner z z≤(q:Int)*inner z z := by
    simp only [Int.add_sub_cancel] at bound
    omega
  have zzero (v) : z v=0 := by
    apply Classical.byContradiction
    intro ne
    have pos := norm_positive z v ne
    exact (Int.not_le.mpr (Int.mul_lt_mul_of_pos_right (show (q:Int)<l by dsimp [l]; omega) pos)) upper
  have avg (k : Fin p) : 2*isum (fun a => y (F.label k a))=0 := (positive_projection F y k).symm.trans (zzero _)
  have a := avg i
  have b := avg j
  change 2*isum (fun a => n*x (F.label i a)+ -(isum x))=0 at a
  change 2*isum (fun a => n*x (F.label j a)+ -(isum x))=0 at b
  rw [isum_add,isum_scale,sum_const_int] at a b
  have nz : n≠0 := by dsimp [n]; have := i.isLt; omega
  exact Int.eq_of_mul_eq_mul_left nz (by omega)

#print axioms incidence_square_sums

end Erdos552.ExteriorGraph

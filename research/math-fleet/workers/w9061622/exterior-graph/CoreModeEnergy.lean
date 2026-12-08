module

public import CoreLeaveModes

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem action_plus {m n : Nat} (A B : NatMatrix m n) (x : Fin n → Int) :
    action (plus A B) x=fun i => action A x i+action B x i := by
  funext i
  unfold action plus
  rw [←isum_add]
  apply isum_congr
  intro j
  rw [Int.natCast_add,Int.add_mul]

private theorem action_ones {m n : Nat} (x : Fin n → Int) :
    action (allOnes : NatMatrix m n) x=fun _ => isum x := by
  funext i
  unfold action allOnes
  apply isum_congr
  intro j
  simp

private theorem action_diag {n : Nat} (c : Nat) (x : Fin n → Int) :
    action (diagonal c) x=fun i => (c : Int)*x i := by
  funext i
  unfold action diagonal
  calc _ = isum (fun j => if j=i then (c : Int)*x i else 0) := by
             apply isum_congr
             intro j
             by_cases h : j=i
             · subst j; simp
             · simp [h,Ne.symm h]
       _ = _ := isum_delta i _

/-- On a leave eigenvector the graph Gram becomes a scalar matrix minus
core adjacency squared, plus the contribution of the coordinate sum. -/
theorem mode_gram_action (F : Family p s q) (x : Fin (4*p) → Int) {a : Int}
    (mode : IsLeaveMode F a x) (i : Fin (4*p)) :
    action (coreGram F) x i+action (coreAdj F) (action (coreAdj F) x) i =
      isum x+((q:Int)+2-a)*x i := by
  have matrix := congrArg (fun M => action M x) (core_gram_identity F)
  change action (plus (plus (product (coreAdj F) (coreAdj F)) (coreGram F)) (coreLeave F)) x =
    action (plus allOnes (diagonal (q+2))) x at matrix
  rw [action_plus,action_plus,action_plus,action_product,mode,action_ones,action_diag] at matrix
  have scalar := congrFun matrix i
  change action (coreAdj F) (action (coreAdj F) x) i+action (coreGram F) x i+a*x i =
    isum x+((q+2 : Nat) : Int)*x i at scalar
  rw [Int.natCast_add] at scalar
  grind only

private theorem inner_add {n : Nat} (x y z : Fin n → Int) :
    inner x (fun i => y i+z i)=inner x y+inner x z := by
  unfold inner
  rw [←isum_add]
  exact isum_congr (fun i => Int.mul_add _ _ _)

private theorem inner_constant {n : Nat} (x : Fin n → Int) (a : Int) :
    inner x (fun _ => a)=a*isum x := by
  unfold inner
  rw [←isum_scale]
  exact isum_congr (fun _ => Int.mul_comm _ _)

private theorem core_selfadjoint (F : Family p s q) : transposed (coreAdj F)=coreAdj F := by
  funext i j
  exact congrArg Bool.toNat (F.symmetric (.inl j) (.inl i))

private theorem ag_nonnegative {T : Type} (vs : List T) (x : T → Int) :
    0≤ionList (fun i => x i*x i) vs := by
  induction vs with
  | nil => exact Int.le_refl _
  | cons i vs ih =>
    change 0≤x i*x i+ionList (fun z => x z*x z) vs
    have pos : 0≤x i*x i := by
      by_cases h : 0≤x i
      · exact Int.mul_nonneg h h
      · have g : x i≤0 := by omega
        exact Int.mul_nonneg_of_nonpos_of_nonpos g g
    omega

theorem inner_self_nonnegative {n : Nat} (x : Fin n → Int) : 0≤inner x x :=
  ag_nonnegative (List.finRange n) x

/-- Exact sum-of-squares identity on each of the three rational leave
spaces, derived from the original graph. -/
theorem mode_energy (F : Family p s q) (x : Fin (4*p) → Int) {a : Int}
    (mode : IsLeaveMode F a x) :
    inner (action (transposed (crossAdj F)) x) (action (transposed (crossAdj F)) x)+
      inner (action (coreAdj F) x) (action (coreAdj F) x) =
      (isum x)^2+((q:Int)+2-a)*inner x x := by
  have point := funext (mode_gram_action F x mode)
  have identity := congrArg (inner x) point
  rw [inner_add,inner_add,inner_constant,inner_scale_right] at identity
  have gram : inner (action (transposed (crossAdj F)) x) (action (transposed (crossAdj F)) x) =
      inner x (action (coreGram F) x) := by
    rw [adjoint_action,←action_product]
    rfl
  have core := adjoint_action (coreAdj F) x (action (coreAdj F) x)
  rw [core_selfadjoint] at core
  rw [gram,core,identity]
  grind only

/-- A nonconstant leave mode has zero coordinate sum when its eigenvalue
differs from two, the valency of a leave square. -/
theorem mode_sum_zero (F : Family p s q) (x : Fin (4*p) → Int) {a : Int}
    (different : a≠2) (mode : IsLeaveMode F a x) : isum x=0 := by
  let one : Fin (4*p) → Int := fun _ => 1
  have reg : action (coreLeave F) one=fun i => 2*one i := by
    funext u
    obtain ⟨i,j,rfl⟩ := F.cover u
    rw [leave_action_on_square]
    rfl
  have adj := adjoint_action (coreLeave F) x one
  rw [mode,coreLeave_symmetric,reg,inner_scale_left,inner_scale_right] at adj
  change a*inner x (fun _ => 1)=2*inner x (fun _ => 1) at adj
  rw [inner_constant] at adj
  simp only [Int.one_mul] at adj
  have zero : (a-2)*isum x=0 := by rw [Int.sub_mul,adj,Int.sub_self]
  exact (Int.mul_eq_zero.mp zero).resolve_left (by omega)

/-- The centered core adjacency is bounded in square norm by q, q+4 or q+2,
according to the leave eigenvalue. -/
theorem centered_core_bound (F : Family p s q) (x : Fin (4*p) → Int) {a : Int}
    (mode : IsLeaveMode F a x) (centered : isum x=0) :
    inner (action (coreAdj F) x) (action (coreAdj F) x)≤((q:Int)+2-a)*inner x x := by
  have eq := mode_energy F x mode
  rw [centered] at eq
  have nonnegative := inner_self_nonnegative (action (transposed (crossAdj F)) x)
  omega

end Erdos552.ExteriorGraph

#print axioms Erdos552.ExteriorGraph.mode_gram_action
#print axioms Erdos552.ExteriorGraph.mode_energy
#print axioms Erdos552.ExteriorGraph.mode_sum_zero
#print axioms Erdos552.ExteriorGraph.centered_core_bound

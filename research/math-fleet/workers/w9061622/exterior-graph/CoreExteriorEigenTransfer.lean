module

public import CoreModeEnergy

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem symC (F : Family p s q) : transposed (coreAdj F)=coreAdj F := by
  funext i j
  exact congrArg Bool.toNat (F.symmetric (.inl j) (.inl i))

private theorem symE (F : Family p s q) : transposed (exteriorAdj F)=exteriorAdj F := by
  funext i j
  exact congrArg Bool.toNat (F.symmetric (.inr j) (.inr i))

private theorem intsum_zero {n : Nat} : isum (fun _ : Fin n => (0 : Int))=0 := by
  have eq := isum_cast (fun _ : Fin n => 0)
  rw [sum_const,Nat.mul_zero] at eq
  exact eq.symm

private theorem act_zero {m n : Nat} (M : NatMatrix m n) :
    action M (fun _ => (0:Int))=fun _ => 0 := by
  funext i
  unfold action
  simp only [Int.mul_zero]
  exact intsum_zero

private theorem inner_one {n : Nat} (f : Fin n → Int) : inner f (fun _ => 1)=isum f := by
  unfold inner
  simp

/-- Integral action of EBᵀ+BᵀC=J, including noncentered core inputs. -/
theorem exterior_action_transfer (F : Family p s q) (x : Fin (4*p) → Int) (w : Fin s) :
    action (exteriorAdj F) (action (transposed (crossAdj F)) x) w+
    action (transposed (crossAdj F)) (action (coreAdj F) x) w=isum x := by
  let C := coreAdj F
  let B := crossAdj F
  let E := exteriorAdj F
  let T := transposed B
  have cross : plus (product C B) (product B E)=allOnes := by
    funext i j; exact cross_block_identity F i j
  have back := congrArg transposed cross
  change plus (transposed (product C B)) (transposed (product B E))=allOnes at back
  rw [transpose_product,transpose_product] at back
  change plus (product T (transposed (coreAdj F))) (product (transposed (exteriorAdj F)) T)=allOnes at back
  rw [symC,symE] at back
  change action E (action T x) w+action T (action C x) w=isum x
  rw [←action_product,←action_product]
  unfold action
  rw [←isum_add]
  apply isum_congr
  intro u
  have entry := congrFun (congrFun back w) u
  change product T C w u+product E T w u=1 at entry
  have z := congrArg (fun n : Nat => (n:Int)) entry
  change ((product T C w u+product E T w u : Nat) : Int) = 1 at z
  rw [Int.natCast_add] at z
  grind only

/-- Bᵀ carries a centered C-eigenvector to an E-eigenvector of opposite
eigenvalue, allowing zero image. -/
theorem transfer_eigenvector (F : Family p s q) (x : Fin (4*p) → Int) (t : Int)
    (centered : isum x=0) (coreEigen : action (coreAdj F) x=fun u => t*x u) :
    action (exteriorAdj F) (action (transposed (crossAdj F)) x)=
      fun w => (-t)*action (transposed (crossAdj F)) x w := by
  funext w
  have identity := exterior_action_transfer F x w
  rw [coreEigen,action_scale,centered] at identity
  change action (exteriorAdj F) (action (transposed (crossAdj F)) x) w+
    t*action (transposed (crossAdj F)) x w=0 at identity
  grind only

theorem core_action_sum (F : Family p s q) (x : Fin (4*p) → Int) :
    isum (action (coreAdj F) x)=((q:Int)+1)*isum x := by
  let one : Fin (4*p) → Int := fun _ => 1
  have reg : action (coreAdj F) one=fun _ => ((q:Int)+1) := by
    funext i
    unfold action
    change isum (fun z => (coreAdj F i z : Int)*1)=(q:Int)+1
    simp only [Int.mul_one]
    rw [←isum_cast,core_degree,Int.natCast_add]; rfl
  have eq := adjoint_action (coreAdj F) x one
  rw [symC,reg] at eq
  change inner (action (coreAdj F) x) (fun _ => 1)=inner x (fun _ => ((q:Int)+1)) at eq
  rw [inner_one] at eq
  rw [eq]
  unfold inner
  rw [←isum_scale]
  exact isum_congr (fun i => Int.mul_comm _ _)

theorem core_preserves_leave_mode (F : Family p s q) {a : Int} {x : Fin (4*p) → Int}
    (mode : IsLeaveMode F a x) : IsLeaveMode F a (action (coreAdj F) x) := by
  unfold IsLeaveMode at *
  rw [←action_product,←core_commutes_leave F,action_product,mode,action_scale]

/-- The common kernel of the exterior incidence transpose on each centered
leave eigenspace is invariant under core adjacency. -/
theorem residual_kernel_invariant (F : Family p s q) (x : Fin (4*p) → Int) {a : Int}
    (mode : IsLeaveMode F a x) (centered : isum x=0)
    (zero : action (transposed (crossAdj F)) x=fun _ => 0) :
    IsLeaveMode F a (action (coreAdj F) x) ∧ isum (action (coreAdj F) x)=0 ∧
      action (transposed (crossAdj F)) (action (coreAdj F) x)=fun _ => 0 := by
  refine ⟨core_preserves_leave_mode F mode,?_,?_⟩
  · rw [core_action_sum,centered,Int.mul_zero]
  · funext w
    have eq := exterior_action_transfer F x w
    rw [zero,act_zero,centered] at eq
    exact (Int.zero_add _).symm.trans eq

/-- On the centered incidence kernel C² satisfies the exact scalar
polynomial used to obtain conjugate endpoint eigenvalues. -/
theorem residual_kernel_square (F : Family p s q) (x : Fin (4*p) → Int) {a : Int}
    (mode : IsLeaveMode F a x) (centered : isum x=0)
    (zero : action (transposed (crossAdj F)) x=fun _ => 0) :
    action (coreAdj F) (action (coreAdj F) x)=fun i => ((q:Int)+2-a)*x i := by
  have gram : action (coreGram F) x=fun _ => 0 := by
    unfold coreGram
    rw [action_product,zero,act_zero]
  funext u
  have eq := mode_gram_action F x mode u
  rw [gram,centered] at eq
  simpa only [Int.zero_add] using eq

end Erdos552.ExteriorGraph

#print axioms Erdos552.ExteriorGraph.exterior_action_transfer
#print axioms Erdos552.ExteriorGraph.transfer_eigenvector
#print axioms Erdos552.ExteriorGraph.residual_kernel_invariant
#print axioms Erdos552.ExteriorGraph.residual_kernel_square

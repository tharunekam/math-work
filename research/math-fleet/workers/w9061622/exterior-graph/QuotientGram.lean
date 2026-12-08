module

public import RegularSquareQuotient
public import CoreLeaveModes

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

/-- Exterior multiplicities of the four vertices in each component. -/
def componentRows (F : Family p s q) {n : Nat} (A : NatMatrix (4*p) n) : NatMatrix p n :=
  fun i z => finiteSum (fun a => A (F.label i a) z)

private def compress (F : Family p s q) (A : NatMatrix (4*p) (4*p)) : NatMatrix p p :=
  fun i j => finiteSum (fun a => finiteSum (fun b => A (F.label i a) (F.label j b)))

private theorem compress_plus (F : Family p s q) (M N : NatMatrix (4*p) (4*p)) (i j : Fin p) :
    compress F (plus M N) i j=compress F M i j+compress F N i j := by
  unfold compress plus
  simp only [sum_add]

private theorem inner_sum {m n : Nat} (a : Fin m → Nat) (b : Fin n → Nat) :
    finiteSum (fun x => finiteSum (fun y => a x*b y))=finiteSum a*finiteSum b := by
  simp only [sum_scale]
  rw [sum_congr (fun x => Nat.mul_comm (a x) (finiteSum b)),sum_scale,Nat.mul_comm]

private theorem compress_gram (F : Family p s q) {n : Nat} (A : NatMatrix (4*p) n) (i j : Fin p) :
    compress F (product A (transposed A)) i j =
      product (componentRows F A) (transposed (componentRows F A)) i j := by
  unfold compress product transposed componentRows
  calc
    _ = finiteSum (fun a => finiteSum (fun z => finiteSum (fun b => A (F.label i a) z * A (F.label j b) z))) :=
      sum_congr (fun _ => sum_swap _)
    _ = _ := (sum_swap _).trans (sum_congr (fun z => inner_sum _ _))

private theorem at_label (F : Family p s q) (i j : Fin p) (a : Fin 4) (k : Nat) :
    finiteSum (fun b => if F.label i a=F.label j b then k else 0) = if i=j then k else 0 := by
  by_cases eq : i=j
  · subst j
    have elt (b : Fin 4) : (if F.label i a=F.label i b then k else 0) = k*(if b=a then 1 else 0) := by
      by_cases e : b=a
      · simp [e]
      · have ne : F.label i a ≠ F.label i b := fun h => e (F.injective i h).symm
        simp [ne,e]
    rw [sum_congr elt,sum_scale,sum_delta]
    simp
  · have ne (b) : F.label i a≠F.label j b := fun e => eq (core_label_injective F e).1
    simp [ne,eq,sum_const]

private theorem compress_diagonal (F : Family p s q) (i j : Fin p) (k : Nat) :
    compress F (diagonal k) i j=if i=j then 4*k else 0 := by
  unfold compress diagonal
  rw [sum_congr (fun a => at_label F i j a k),sum_const]
  split <;> simp

private theorem compress_leave (F : Family p s q) (i j : Fin p) :
    compress F (coreLeave F) i j=if i=j then 8 else 0 := by
  unfold compress
  have row (a : Fin 4) :
      finiteSum (fun b => coreLeave F (F.label i a) (F.label j b))=
        (if i=j then 1 else 0)+(if i=j then 1 else 0) := by
    rw [sum_congr (fun b => coreLeave_row F i a (F.label j b)),sum_add]
    simp only [Eq.comm (a:=F.label j _),at_label]
  rw [sum_congr row,sum_const]
  split <;> decide

noncomputable def quotientWithLoops (F : Family p s q) : NatMatrix p p :=
  plus (diagonal 1) (quotientAdj F)

private theorem component_core (F : Family p s q) (even : q%2=0) (i k : Fin p) (b : Fin 4) :
    componentRows F (coreAdj F) i (F.label k b)=quotientWithLoops F i k := by
  unfold componentRows coreAdj
  rw [sum_congr (fun a => congrArg Bool.toNat (F.symmetric (.inl (F.label i a)) (.inl (F.label k b))))]
  change finiteSum (fun a => (squareBlock F k i b a).toNat)=_
  rw [square_row_count F even,((quotient_simple F).2.1 k i)]
  rfl

private theorem loop_symm (F : Family p s q) (i j : Fin p) :
    quotientWithLoops F i j=quotientWithLoops F j i := by
  simp only [quotientWithLoops,plus,diagonal,(quotient_simple F).2.1 i j,Eq.comm (a:=i) (b:=j)]

private theorem compress_core (F : Family p s q) (even : q%2=0) (i j : Fin p) :
    compress F (product (coreAdj F) (coreAdj F)) i j=4*product (quotientWithLoops F) (quotientWithLoops F) i j := by
  have symm : coreAdj F=transposed (coreAdj F) := by
    funext x y
    exact congrArg Bool.toNat (F.symmetric _ _)
  rw [show product (coreAdj F) (coreAdj F)=product (coreAdj F) (transposed (coreAdj F)) from
    congrArg (product (coreAdj F)) symm,compress_gram]
  unfold product transposed
  rw [←core_label_reindex F]
  simp only [component_core F even,sum_const,←sum_scale]
  apply sum_congr
  intro k
  rw [loop_symm F j k]

/-- The complete Gram identity on the component-constant subspace, in
natural numbers. It holds on and off the diagonal. -/
theorem component_gram (F : Family p s q) (even : q%2=0) (i j : Fin p) :
    4 * product (quotientWithLoops F) (quotientWithLoops F) i j +
      product (componentRows F (crossAdj F)) (transposed (componentRows F (crossAdj F))) i j +
      (if i=j then 8 else 0) = 16 + (if i=j then 4*(q+2) else 0) := by
  have h := congrArg (fun M => compress F M i j) (core_gram_identity F)
  rw [compress_plus,compress_plus,compress_core F even,show coreGram F=product (crossAdj F) (transposed (crossAdj F)) from rfl,
    compress_gram,compress_leave,compress_plus,compress_diagonal] at h
  exact h

#print axioms component_gram

end Erdos552.ExteriorGraph

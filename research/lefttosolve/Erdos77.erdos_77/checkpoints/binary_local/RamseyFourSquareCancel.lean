import RamseyRationalFrames
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

namespace Erdos77RationalFrames

/-- A square rational row table with mutually orthogonal rows of prescribed norm. -/
def ScaledFrame (N : ℕ) (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  ∃F : X → X → ℚ,∀i j,dot (F i) (F j)=if i=j then (N:ℚ) else 0

theorem reindex_frame {N : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (frame : ScaledFrame N X) :
    ScaledFrame N Y := by
  obtain ⟨F,h⟩:=frame
  refine ⟨fun i j=>F (e.symm i) (e.symm j),?_⟩
  intro i j
  have move:=e.symm.sum_comp (fun z=>F (e.symm i) z*F (e.symm j) z)
  change dot (fun z=>F (e.symm i) (e.symm z)) (fun z=>F (e.symm j) (e.symm z))=
    dot (F (e.symm i)) (F (e.symm j)) at move
  rw [move,h]
  simp

/-- Four-square identity with both its row and its column orthogonality
relations. The entries are explicitly rational integers. -/
theorem four_square_block (N : ℕ) : ∃P : Fin 4 → Fin 4 → ℚ,
    (∀i j,dot (P i) (P j)=if i=j then (N:ℚ) else 0) ∧
    (∀i j,dot (fun t=>P t i) (fun t=>P t j)=if i=j then (N:ℚ) else 0) := by
  obtain ⟨a,b,c,d,sq⟩:=Nat.sum_four_squares N
  have sumQ : (a:ℚ)^2+b^2+c^2+d^2=N:=by exact_mod_cast sq
  let P : Fin 4 → Fin 4 → ℚ:=
    ![![(a:ℚ),b,c,d],![-(b:ℚ),a,-(d:ℚ),c],
      ![-(c:ℚ),d,a,-(b:ℚ)],![-(d:ℚ),-(c:ℚ),b,a]]
  refine ⟨P,?_,?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [P,dot,Fin.sum_univ_succ] <;> nlinarith only [sumQ]

private theorem dot_sum {X Y : Type*} [Fintype X] [Fintype Y] (x y : X⊕Y→ℚ) :
    dot x y=dot (fun i=>x (Sum.inl i)) (fun i=>y (Sum.inl i))+
      dot (fun j=>x (Sum.inr j)) (fun j=>y (Sum.inr j)) :=
  Fintype.sum_sum_type _

private theorem zero_of_orthogonal_block {N : ℕ} (pos : 0<N) (P : Fin 4→Fin 4→ℚ)
    (columns : ∀i j,dot (fun t=>P t i) (fun t=>P t j)=if i=j then (N:ℚ) else 0)
    (z : Fin 4→ℚ) (perp : ∀i,dot z (P i)=0) (t : Fin 4) : z t=0 := by
  have eqn : z t*(N:ℚ)=0 := calc
    _ = ∑j,z j*(if j=t then (N:ℚ) else 0) := by simp [mul_ite]
    _ = ∑j,z j*dot (fun i=>P i j) (fun i=>P i t) := by simp_rw [columns]
    _ = ∑i,P i t*dot z (P i) := by
      simp only [dot,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by simp [perp]
  exact (mul_eq_zero.mp eqn).resolve_right (by exact_mod_cast pos.ne')

/-- Cancel four rows and four coordinates from a rational similitude.
Align the first four rows with the padded quaternion block. Its orthogonal
complement has zero in all four designated coordinates. -/
theorem drop_four {N : ℕ} (pos : 0<N) (X : Type*) [Fintype X] [DecidableEq X]
    (frame : ScaledFrame N (Fin 4⊕X)) : ScaledFrame N X := by
  obtain ⟨F,h⟩:=frame
  obtain ⟨P,rows,cols⟩:=four_square_block N
  let pad:=fun (i : Fin 4)=>Sum.elim (P i) (fun _ : X=>(0:ℚ))
  have padded (i j : Fin 4) : dot (pad i) (pad j)=if i=j then (N:ℚ) else 0 := by
    rw [dot_sum]
    change dot (P i) (P j)+dot (fun _ : X=>(0:ℚ)) (fun _ : X=>0)=_
    rw [rows]
    simp [dot]
  have matching (i j : Fin 4) : dot (F (Sum.inl i)) (F (Sum.inl j))=dot (pad i) (pad j) := by
    rw [h,padded]
    simp
  obtain ⟨U,isom,aligned⟩:=align_on (fun i=>F (Sum.inl i)) pad matching Finset.univ
  let W:=fun j : X=>U (F (Sum.inr j))
  have orth (j : X) (i : Fin 4) : dot (W j) (pad i)=0 := calc
    _ = dot (U (F (Sum.inr j))) (U (F (Sum.inl i))) := by rw [aligned i (Finset.mem_univ i)]
    _ = dot (F (Sum.inr j)) (F (Sum.inl i)) := isom _ _
    _ = 0 := by simpa only [Sum.inr_ne_inl,if_false] using h (Sum.inr j) (Sum.inl i)
  have restricted (j : X) (i : Fin 4) : dot (fun t=>W j (Sum.inl t)) (P i)=0 := by
    have p:=orth j i
    rw [dot_sum] at p
    change dot (fun t=>W j (Sum.inl t)) (P i)+dot (fun t=>W j (Sum.inr t)) (fun _=>0)=0 at p
    simpa only [dot,mul_zero,Finset.sum_const_zero,add_zero] using p
  have vanish (j : X) (t : Fin 4) : W j (Sum.inl t)=0 :=
    zero_of_orthogonal_block pos P cols _ (restricted j) t
  refine ⟨fun j t=>W j (Sum.inr t),?_⟩
  intro i j
  have full:= (isom (F (Sum.inr i)) (F (Sum.inr j))).trans (h (Sum.inr i) (Sum.inr j))
  change dot (W i) (W j)=_ at full
  rw [dot_sum] at full
  have left : dot (fun u=>W i (Sum.inl u)) (fun u=>W j (Sum.inl u))=0:=by simp [dot,vanish]
  rw [left,zero_add] at full
  simpa only [Sum.inr.injEq] using full

/-- A rational orthogonal frame in dimension 2 modulo 4 represents its
squared row norm by two rational squares. -/
theorem rational_two_squares_of_frame {N : ℕ} (pos : 0<N) (b : ℕ)
    (frame : ScaledFrame N (Fin (4*b+2))) : ∃u v : ℚ,u^2+v^2=N := by
  induction b with
  | zero =>
    obtain ⟨F,h⟩:=frame
    refine ⟨F 0 0,F 0 1,?_⟩
    have e:=h 0 0
    change (∑i : Fin 2,F 0 i*F 0 i)=if (0:Fin 2)=0 then (N:ℚ) else 0 at e
    simpa only [Fin.sum_univ_two,if_pos rfl,pow_two] using e
  | succ b ih =>
    let e : Fin (4*(b+1)+2) ≃ (Fin 4⊕Fin (4*b+2)):=Fintype.equivOfCardEq
      (by simp only [Fintype.card_fin,Fintype.card_sum];omega)
    exact ih (drop_four pos _ (reindex_frame e frame))

end Erdos77RationalFrames

#print axioms Erdos77RationalFrames.reindex_frame
#print axioms Erdos77RationalFrames.four_square_block
#print axioms Erdos77RationalFrames.drop_four
#print axioms Erdos77RationalFrames.rational_two_squares_of_frame

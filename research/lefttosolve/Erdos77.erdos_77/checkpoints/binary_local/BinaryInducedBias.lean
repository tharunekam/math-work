prelude
import RamseyInducedBias
import RamseySwitchedMatrix

namespace Erdos77BinaryInduced

open Erdos77Binary (Cube)
open Erdos77BinarySwitch (dim entry entry_symm entry_sign)
open Erdos77CubeEnum (decode)
open Erdos77SwitchedMatrix (order matrix)
open Erdos77TripleEnergy (total total_add total_congr)
open Erdos77InducedBias (offdiag order_under_offdiag_cap)

/-- The zero vector is excluded. Only the values on 0 ≤ i < 2^(2t) are summed. -/
def selected (A : Nat → Bool) (i : Nat) : Int := if i≠0 ∧ A i=true then 1 else 0

def card (t : Nat) (A : Nat → Bool) : Int := total (order t) (selected A)

private noncomputable def bit (p : Prop) : Int := @ite Int p (Classical.propDecidable p) 1 0

/-- Number of retained vertices adjacent to i in the indicated color of the actual
loopless switched graph. False is blue and true is red. -/
noncomputable def degree (t : Nat) (A : Nat → Bool) (i : Nat) (c : Bool) : Int :=
  total (order t) (fun j => bit (selected A j=1 ∧
    Erdos77BinarySwitch.Edge t c (decode (dim t) i) (decode (dim t) j)))

private theorem binary_weight (A : Nat → Bool) (i : Nat) : selected A i=0 ∨ selected A i=1 := by
  unfold selected
  split <;> simp

private theorem nonzero_vertex {t i : Nat} (A : Nat → Bool) (hi : i<order t) (sel : selected A i=1) :
    decode (dim t) i ≠ Erdos77Binary.origin (dim t) := by
  have ne : i≠0 := by rintro rfl; simp [selected] at sel
  intro eq
  exact ne (Erdos77SwitchedMatrix.decode_injective hi (Nat.two_pow_pos (dim t))
    (eq.trans (Erdos77SwitchedMatrix.first_vertex _).symm))

/-- The signed off-diagonal row sum is exactly blue degree minus red degree
inside the retained set of nonzero vertices. -/
theorem offdiag_degrees {t i : Nat} (A : Nat → Bool) (hi : i<order t) (si : selected A i=1) :
    offdiag (order t) (matrix t) (selected A) i = degree t A i false-degree t A i true := by
  have hl : offdiag (order t) (matrix t) (selected A) i + degree t A i true = degree t A i false := by
    unfold offdiag degree
    rw [←total_add]
    apply total_congr
    intro j hj
    by_cases eq : i=j
    · subst j
      simp [bit,Erdos77BinarySwitch.Edge]
    · have distinct : decode (dim t) i ≠ decode (dim t) j :=
        fun h => eq (Erdos77SwitchedMatrix.decode_injective hi hj h)
      have iu:=nonzero_vertex A hi si
      rcases binary_weight A j with zero|one
      · simp [eq,zero,bit]
      · have ju:=nonzero_vertex A hj one
        cases c : Erdos77BinarySwitch.color t (decode (dim t) i) (decode (dim t) j) <;>
          simp [eq,one,bit,Erdos77BinarySwitch.Edge,iu,ju,distinct,matrix,entry,c,Erdos77BinarySwitch.phase]
  omega

private theorem column_sum (t j : Nat) :
    total (order t) (fun i => matrix t i j)=(2:Int)^t := by
  calc
    _ = total (order t) (matrix t j) := by
      apply total_congr
      intro i _
      exact entry_symm t _ _
    _ = _ := Erdos77SwitchedMatrix.row_sum t j

private theorem root_square (t : Nat) : (2:Int)^t*(2:Int)^t=(order t:Int) := by
  change (2:Int)^t*(2:Int)^t=(2:Int)^(dim t)
  rw [Erdos77BinarySwitch.dim_eq,show 2*t=t+t by omega,Int.pow_add]

/-- Any nonempty induced subgraph satisfying blue degree minus red degree ≤ B
at every retained vertex has 2s ≤ q+√q(B+1), where q is the full cube order.
All edges and all degrees in the hypothesis are computed after deleting vertices. -/
theorem order_of_degree_cap (t : Nat) (A : Nat → Bool) (B : Int) (nonempty : 0<card t A)
    (cap : ∀i, i<order t → selected A i=1 → degree t A i false-degree t A i true≤B) :
    2*card t A ≤ (order t:Int)+(2:Int)^t*(B+1) := by
  apply order_under_offdiag_cap (n:=order t) (a:=matrix t) (g:=(2:Int)^t) (B:=B)
    (Nat.two_pow_pos _) (Int.pow_nonneg (by decide)) (root_square t)
    (fun j _ => column_sum t j) (fun _ hi _ hj => Erdos77SwitchedMatrix.index_gram t hi hj)
    (v:=selected A)
  · intro i _
    have h:=entry_sign t (decode (dim t) i) (decode (dim t) i)
    change entry t (decode (dim t) i) (decode (dim t) i)≤1
    omega
  · intro i _
    exact binary_weight A i
  · exact nonempty
  · intro i hi si
    rw [offdiag_degrees A hi si]
    exact cap i hi si

/-- An induced set larger than the explicit cap contains a retained vertex
whose blue degree exceeds its red degree by more than B. -/
theorem exists_blue_heavy (t : Nat) (A : Nat → Bool) (B : Int) (nonempty : 0<card t A)
    (large : (order t:Int)+(2:Int)^t*(B+1)<2*card t A) :
    ∃i, i<order t ∧ selected A i=1 ∧ B<degree t A i false-degree t A i true := by
  apply Classical.byContradiction
  intro no
  have cap (i : Nat) (hi : i<order t) (si : selected A i=1) : degree t A i false-degree t A i true≤B := by
    by_cases h : B<degree t A i false-degree t A i true
    · exact (no ⟨i,hi,si,h⟩).elim
    · omega
  have hc:=order_of_degree_cap t A B nonempty cap
  omega

end Erdos77BinaryInduced

#print axioms Erdos77BinaryInduced.offdiag_degrees
#print axioms Erdos77BinaryInduced.order_of_degree_cap
#print axioms Erdos77BinaryInduced.exists_blue_heavy

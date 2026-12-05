import BoundaryLift
import RingFullHalf
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

/-! The exact largest minimum class degree of a quadrilateral-free full
matching lift over F₂ × F, for every finite field F of order at least nine. -/
namespace Ramsey552.BoundaryRingExact
noncomputable section
open BoundaryClasses BoundaryLift

abbrev ProductRing (F : Type u) := ZMod 2 × F

def bit : Bool → ZMod 2
  | false => 0
  | true => 1

private theorem bit_inj : Function.Injective bit := by
  intro a b eq
  cases a <;> cases b <;> simp [bit] at *

private def bits : Bool ≃ ZMod 2 where
  toFun := bit
  invFun z := decide (z≠0)
  left_inv b := by cases b <;> decide
  right_inv := by decide

private def labels (F : Type u) : Class F ≃ ProductRing F := bits.prodCongr (Equiv.refl F)

private noncomputable def numbering (F : Type u) [Fintype F] :
    Fin (Fintype.card (ProductRing F)) ≃ Class F :=
  (Fintype.equivFin (ProductRing F)).symm.trans (labels F).symm

private def coordinate {L K : Type*} [Field K] (label : L→K) (inj : Function.Injective label) :
    Coordinate L K where
  next a b x := label a*label b-x
  twice a b x := by ring
  separate a b c d x y ab cd p q := by
    have invariant : (label a-label b)*(label c-label d)=0 := calc
      _ = ((label a*label c-x)-(label b*label c-y))-((label a*label d-x)-(label b*label d-y)) := by ring
      _ = 0 := by simp only [p,q,sub_self]
    exact (mul_ne_zero (sub_ne_zero.mpr (fun h=>ab (inj h))) (sub_ne_zero.mpr (fun h=>cd (inj h)))) invariant

variable (F : Type u) [Field F] [Fintype F]

private noncomputable def label (i : Fin (Fintype.card (ProductRing F))) : ProductRing F :=
  (labels F) (numbering F i)

private def shift (x : F) := x+1
private def back (x : F) := x-1

private theorem advance_back (x : F) : shift F (back F x)=x := by simp [shift,back]
private theorem back_advance (x : F) : back F (shift F x)=x := by simp [shift,back]
private theorem shift_free (x : F) : shift F x≠x := by simp [shift]
private theorem shift_inj : Function.Injective (shift F) := fun _ _ h=>add_right_cancel h

private def edges (i j : Fin (Fintype.card (ProductRing F))) : Prop :=
  Edge (shift F) (numbering F i) (numbering F j)

private noncomputable instance : DecidableRel (edges F) := Classical.decRel _

private def move (x : DenseTable.Vertex (Fintype.card (ProductRing F)) (ProductRing F)) :
    BoundaryLift.Vertex F (ZMod 2) F := (numbering F x.1,x.2)

private theorem move_inj : Function.Injective (move F) := by
  intro x y h
  have first : numbering F x.1 = numbering F y.1 :=
    congrArg (fun z : BoundaryLift.Vertex F (ZMod 2) F => z.1) h
  have second : x.2 = y.2 :=
    congrArg (fun z : BoundaryLift.Vertex F (ZMod 2) F => z.2) h
  exact Prod.ext ((numbering F).injective first) second

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem matching {x y : DenseTable.Vertex (Fintype.card (ProductRing F)) (ProductRing F)}
    (edge : DenseTable.Adj (·+·) (fun i j=>label F i*label F j) (edges F) x y) :
    BoundaryLift.Adj (coordinate bit bit_inj) (coordinate (id : F→F) Function.injective_id)
      (shift F) (move F x) (move F y) := by
  refine ⟨edge.1,Prod.ext ?_ ?_⟩
  · have h:=congrArg Prod.fst edge.2
    change x.2.1+y.2.1=bit (numbering F x.1).1*bit (numbering F y.1).1 at h
    change bit (numbering F x.1).1*bit (numbering F y.1).1-x.2.1=y.2.1
    rw [←h];abel
  · have h:=congrArg Prod.snd edge.2
    change x.2.2+y.2.2=(numbering F x.1).2*(numbering F y.1).2 at h
    change (numbering F x.1).2*(numbering F y.1).2-x.2.2=y.2.2
    rw [←h];abel

private theorem counts {q : Nat} {V : Type*} [Fintype V] (E : Fin q→Prop) [DecidablePred E]
    (f : V→Fin q) (inj : Function.Injective f) (image : ∀ j,E j ↔ ∃ a,f a=j) :
    (List.finRange q).countP (fun j=>decide (E j))=Fintype.card V := by
  classical
  let g (a : V) : {j // E j} := ⟨f a,(image _).mpr ⟨a,rfl⟩⟩
  have gInj : Function.Injective g := fun _ _ h=>inj (congrArg Subtype.val h)
  have gSurj : Function.Surjective g := by
    rintro ⟨j,hj⟩
    obtain ⟨a,ha⟩:=(image j).mp hj
    exact ⟨a,Subtype.ext ha⟩
  have card:=Fintype.card_congr (Equiv.ofBijective g ⟨gInj,gSurj⟩)
  have c:= (List.nodup_finRange q).card_eq_countP (P:=E)
  rw [List.toFinset_finRange] at c
  rw [card]
  exact c.symm.trans (Fintype.card_subtype E).symm

private theorem class_degree (i : Fin (Fintype.card (ProductRing F))) :
    (List.finRange (Fintype.card (ProductRing F))).countP (fun j=>decide (edges F i j))=Fintype.card F+1 := by
  classical
  let c:=numbering F i
  let raw:=neighbor (shift F) (back F) c.1 c.2
  let f (a : Sum {j : F // j≠c.2} Bool) := (numbering F).symm (raw a)
  have inj : Function.Injective f := fun a b h=>
    neighbor_injective (shift F) (back F) (advance_back F) (shift_free F) c.1 c.2 a b ((numbering F).symm.injective h)
  have image (j) : edges F i j ↔ ∃ a,f a=j := by
    change Edge (shift F) (c.1,c.2) (numbering F j) ↔ _
    rw [neighbor_image (shift F) (back F) (advance_back F) (back_advance F)]
    constructor
    · rintro ⟨a,h⟩
      exact ⟨a,(numbering F).symm_apply_eq.mpr h⟩
    · rintro ⟨a,h⟩
      exact ⟨a,(numbering F).symm_apply_eq.mp h⟩
  rw [counts (edges F i) f inj image,Fintype.card_sum,Fintype.card_bool]
  have v : Fintype.card {j : F // j≠c.2}=Fintype.card F-1 := by
    rw [Fintype.card_subtype_compl (fun j : F=>j=c.2),Fintype.card_subtype_eq]
  rw [v]
  have pos:=Fintype.card_pos (α:=F)
  omega

/-- A realizable minimum class degree in a full multiplication-table lift
with no distinct pair of common neighbors. -/
def Feasible (R : Type*) [CommRing R] [Fintype R] (k : Nat) : Prop :=
  ∃ (L : Fin (Fintype.card R)→R) (E : Fin (Fintype.card R)→Fin (Fintype.card R)→Prop) (D : DecidableRel E),
    (∀ i,k≤(List.finRange (Fintype.card R)).countP (fun j=>@decide (E i j) (D i j))) ∧
    ∀ x y z w : DenseTable.Vertex (Fintype.card R) R, x≠y →
      DenseTable.Adj (·+·) (fun i j=>L i*L j) E x z → DenseTable.Adj (·+·) (fun i j=>L i*L j) E y z →
      DenseTable.Adj (·+·) (fun i j=>L i*L j) E x w → DenseTable.Adj (·+·) (fun i j=>L i*L j) E y w → z=w

theorem lower : Feasible (ProductRing F) (Fintype.card F+1) := by
  refine ⟨label F,edges F,inferInstance,fun i=>(class_degree F i).ge,?_⟩
  intro x y z w xy xz yz xw yw
  apply move_inj F
  exact BoundaryLift.common_unique _ _ (shift F) (fun _ _ equal => shift_inj F equal)
    (fun e=>xy (move_inj F e)) (matching F xz) (matching F yz) (matching F xw) (matching F yw)

private theorem nonfield : ¬IsField (ProductRing F) := by
  intro hf
  have nz : ((0,1):ProductRing F)≠0 := by
    intro e
    exact one_ne_zero (congrArg Prod.snd e)
  obtain ⟨v,ev⟩:=hf.mul_inv_cancel nz
  have bad:=congrArg Prod.fst ev
  change (0:ZMod 2)*v.1=1 at bad
  simpa only [zero_mul,zero_ne_one] using bad

/-- At every ring order 2|F|≥18, |F|+1 is the exact maximum among all
full lifts, allowing arbitrary labels and class-edge relations. -/
theorem maximum (large : 9≤Fintype.card F) :
    Feasible (ProductRing F) (Fintype.card F+1) ∧ ∀ k, Feasible (ProductRing F) k → k≤Fintype.card F+1 := by
  refine ⟨lower F,?_⟩
  rintro k ⟨L,E,D,degree,free⟩
  letI := D
  have size : Fintype.card (ProductRing F)=2*Fintype.card F := by simp [ProductRing,Fintype.card_prod]
  by_contra! bad
  obtain ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩ :=
    RingFullHalf.nonfield (nonfield F) (by omega) (by omega) L E degree
  exact zw (free x y z w xy xz yz xw yw)

#print axioms lower
#print axioms maximum
end
end Ramsey552.BoundaryRingExact

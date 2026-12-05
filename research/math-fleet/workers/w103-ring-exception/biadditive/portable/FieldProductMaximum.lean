import ProductIndex
import ProductRingCore
import BoundaryLift
import UniversalRingBound

/-! Sharpness of the half-order bound over F₂ × F for every finite field,
including small fields. -/
namespace Ramsey552.FieldProductMaximum
open Lean.Grind PrincipalColors ProductIndex BoundaryClasses BoundaryLift

abbrev Product (F:Type u) := Fin 2 × F

local instance {F:Type u} [CommRing F] : CommRing (Product F) := ProductRingCore.structureOn (Fin 2) F

def bit : Bool→Fin 2
  | false=>0
  | true=>1

private def flag (z:Fin 2):Bool := decide (z=1)
private theorem flag_bit : ∀ b,flag (bit b)=b := by decide
private theorem bit_flag : ∀ z,bit (flag z)=z := by decide

private def toProduct (c:Class F) : Product F := (bit c.1,c.2)
private def toClass (x:Product F) : Class F := (flag x.1,x.2)

private theorem to_from (c:Class F) : toClass (toProduct c)=c := Prod.ext (flag_bit _) rfl
private theorem from_to (x:Product F) : toProduct (toClass x)=x := Prod.ext (bit_flag _) rfl

def numbering (N:Numbering F n) : Numbering (Product F) (2*n) where
  value i := toProduct (decode N i)
  index x := encode N (toClass x)
  left i := by rw [to_from,encode_decode]
  right x := by rw [decode_encode,from_to]

private theorem sub_zero {K:Type v} [CommRing K] {a b:K} (h:a-b=0) : a=b := by grind

private def coordinate {K:Type u} [CommRing K] (units:∀ x:K,x≠0→∃ y,x*y=1)
    (L:I→K) (inj:∀ i j,L i=L j→i=j) : Coordinate I K where
  next a b x := L a*L b-x
  twice a b x := by grind
  separate a b c d x y ab cd one two := by
    have nz:L a-L b≠0 := fun h=>ab (inj _ _ (sub_zero h))
    obtain ⟨v,hv⟩:=units _ nz
    have z:(L a-L b)*(L c-L d)=0 := by grind
    apply cd
    apply inj
    apply sub_zero
    calc
      L c-L d=(L c-L d)*((L a-L b)*v) := by rw [hv];grind
      _=v*((L a-L b)*(L c-L d)) := by grind
      _=0 := by rw [z];grind

private theorem binary_units : ∀ x:Fin 2,x≠0→∃ y,x*y=1 := by decide
private theorem bit_injective : ∀ b c,bit b=bit c→b=c := by decide

variable {F:Type u} [CommRing F] {n:Nat}

private def shift (x:F):=x+1
private def back (x:F):=x-1

private def row (N:Numbering F n) (i j:Fin (2*n)) : Prop := Edge (shift (F:=F)) (decode N i) (decode N j)
private noncomputable instance (N:Numbering F n) : DecidableRel (row N) := fun _ _=>Classical.propDecidable _
private def label (N:Numbering F n) (i:Fin (2*n)) : Product F := toProduct (decode N i)
private def move (N:Numbering F n) (x:DenseTable.Vertex (2*n) (Product F)) : Vertex F (Fin 2) F := (decode N x.1,x.2)

omit [CommRing F] in
private theorem move_inj (N:Numbering F n) {x y:DenseTable.Vertex (2*n) (Product F)} (h:move N x=move N y) :
    x=y := Prod.ext ((encode_decode N _).symm.trans
      ((congrArg (encode N) (congrArg Prod.fst h)).trans (encode_decode N _))) (congrArg (fun v:Vertex F (Fin 2) F=>v.2) h)

private theorem matching (N:Numbering F n) (units:∀ x:F,x≠0→∃ y,x*y=1)
    {x y:DenseTable.Vertex (2*n) (Product F)}
    (h:DenseTable.Adj (·+·) (fun i j=>label N i*label N j) (row N) x y) :
    BoundaryLift.Adj (coordinate binary_units bit bit_injective)
      (coordinate units (fun x:F=>x) (fun _ _ h=>h)) shift (move N x) (move N y) := by
  refine ⟨h.1,Prod.ext ?_ ?_⟩
  · have e:=congrArg Prod.fst h.2
    change x.2.1+y.2.1=bit (decode N x.1).1*bit (decode N y.1).1 at e
    change bit (decode N x.1).1*bit (decode N y.1).1-x.2.1=y.2.1
    grind
  · have e:=congrArg Prod.snd h.2
    change x.2.2+y.2.2=(decode N x.1).2*(decode N y.1).2 at e
    change (decode N x.1).2*(decode N y.1).2-x.2.2=y.2.2
    grind

private theorem undo (i:F):shift (back i)=i := by unfold shift back;grind
private theorem redo (i:F):back (shift i)=i := by unfold shift back;grind
private theorem free (nontrivial:(1:F)≠0) (i:F):shift i≠i := by
  intro eq
  unfold shift at eq
  apply nontrivial
  calc
    (1:F)=(i+1)-i := by grind
    _=0 := by rw [eq];grind

/-- The upper value n+1 is attained for every finite field of order n. -/
theorem lower (N:Numbering F n) (nontrivial:(1:F)≠0) (units:∀ x:F,x≠0→∃ y,x*y=1) :
    UniversalRingBound.Feasible (Product F) (2*n) (n+1) := by
  refine ⟨label N,row N,inferInstance,?_,?_⟩
  · intro i
    have e:=class_degree N shift back undo redo (free nontrivial) i (D:=fun j=>(inferInstance : Decidable (row N i j)))
    exact Nat.le_of_eq e.symm
  · intro x y z w xy xz yz xw yw
    apply move_inj N
    apply BoundaryLift.common_unique _ _ shift (fun i j e=>by unfold shift at e;grind) (fun e=>xy (move_inj N e))
    · exact matching N units xz
    · exact matching N units yz
    · exact matching N units xw
    · exact matching N units yw

/-- The construction uses every product-ring element exactly once as a class
label and gives an ordinary simple regular graph on (2n)² vertices. -/
theorem regular (N:Numbering F n) (nontrivial:(1:F)≠0) (units:∀ x:F,x≠0→∃ y,x*y=1) :
    ∃ (L:Numbering (Product F) (2*n)) (E:Fin (2*n)→Fin (2*n)→Prop),
    let A:=DenseTable.Adj (·+·) (fun i j=>L.value i*L.value j) E
    (∀ x,¬A x x) ∧ (∀ x y,A x y→A y x) ∧
    (∀ x y z w,x≠y→A x z→A y z→A x w→A y w→z=w) ∧
    (∀ x,∃ code:Fin (n+1)→DenseTable.Vertex (2*n) (Product F),
      (∀ a b,code a=code b→a=b) ∧ ∀ y,A x y↔∃ a,code a=y) := by
  refine ⟨numbering N,row N,?_,?_,?_,?_⟩
  · intro x h
    exact BoundaryClasses.loopless shift (decode N x.1) h.1
  · intro x y h
    refine ⟨BoundaryClasses.symmetric shift _ _ h.1,?_⟩
    have e:=h.2
    change x.2+y.2=label N x.1*label N y.1 at e
    change y.2+x.2=label N y.1*label N x.1
    grind
  · intro x y z w xy xz yz xw yw
    exact move_inj N (BoundaryLift.common_unique _ _ shift (fun i j e=>by unfold shift at e;grind)
      (fun e=>xy (move_inj N e)) (matching N units xz) (matching N units yz)
      (matching N units xw) (matching N units yw))
  · intro x
    obtain ⟨target,inj,image⟩:=class_slots N shift back undo redo (free nontrivial) x.1
    let code (a:Fin (n+1)):DenseTable.Vertex (2*n) (Product F):=(target a,label N x.1*label N (target a)-x.2)
    refine ⟨code,fun a b e=>inj a b (congrArg Prod.fst e),?_⟩
    intro y
    constructor
    · intro h
      obtain ⟨a,ha⟩:=(image y.1).mp h.1
      refine ⟨a,Prod.ext ha ?_⟩
      change label N x.1*label N (target a)-x.2=y.2
      rw [ha]
      have e:=h.2
      change x.2+y.2=label N x.1*label N y.1 at e
      grind
    · rintro ⟨a,rfl⟩
      refine ⟨(image _).mpr ⟨a,rfl⟩,?_⟩
      change x.2+(label N x.1*label N (target a)-x.2)=label N x.1*label N (target a)
      grind

private theorem nonfield (nontrivial:(1:F)≠0) : UniversalRingBound.Nonfield (Product F) := by
  let a:Product F := (0,1)
  have nz:a≠0 := fun h=>nontrivial (congrArg Prod.snd h)
  refine ⟨a,nz,?_⟩
  intro v eq
  have h:=congrArg Prod.fst eq
  change (0:Fin 2)*v.1=1 at h
  exact (by decide : (0:Fin 2)≠1) (by grind)

/-- For F₂ × F the exact maximum possible minimum class degree is
|F|+1, with no lower cutoff on the field size. -/
theorem maximum (N:Numbering F n) (nontrivial:(1:F)≠0) (units:∀ x:F,x≠0→∃ y,x*y=1) :
    UniversalRingBound.Feasible (Product F) (2*n) (n+1) ∧
      ∀ k,UniversalRingBound.Feasible (Product F) (2*n) k→k≤n+1 := by
  refine ⟨lower N nontrivial units,?_⟩
  intro k realized
  have h:=UniversalRingBound.upper (numbering N) (nonfield nontrivial) (by omega : 2*n≠9) realized
  omega

#print axioms regular
#print axioms lower
#print axioms maximum
end Ramsey552.FieldProductMaximum

import PrincipalColors
import FactorOrientation
import FullTableExceptNine
import NineExactLift

/-! Uniform limits on full-ring and partial-class matching lifts.
The exceptional order-nine bound is attained in every such ring. -/
namespace Ramsey552.UniversalRingBound
open Lean.Grind PrincipalColors

variable {R:Type u} [CommRing R]

abbrev Nonfield (R:Type u) [CommRing R] := NineExactLift.Nonfield R

def Repeated {t:Nat} (L:Fin t→R) (E:Fin t→Fin t→Prop) : Prop :=
  ∃ x y z w:DenseTable.Vertex t R,x≠y ∧ z≠w ∧
    DenseTable.Adj (·+·) (fun i j=>L i*L j) E x z ∧ DenseTable.Adj (·+·) (fun i j=>L i*L j) E y z ∧
    DenseTable.Adj (·+·) (fun i j=>L i*L j) E x w ∧ DenseTable.Adj (·+·) (fun i j=>L i*L j) E y w

def Feasible (R:Type u) [CommRing R] (q k:Nat) : Prop :=
  ∃ (L:Fin q→R) (E:Fin q→Fin q→Prop) (D:DecidableRel E),
    (∀ i,k≤(List.finRange q).countP (fun j=>@decide (E i j) (D i j))) ∧
    ∀ x y z w:DenseTable.Vertex q R,x≠y →
      DenseTable.Adj (·+·) (fun i j=>L i*L j) E x z → DenseTable.Adj (·+·) (fun i j=>L i*L j) E y z →
      DenseTable.Adj (·+·) (fun i j=>L i*L j) E x w → DenseTable.Adj (·+·) (fun i j=>L i*L j) E y w → z=w

private theorem differences {q t:Nat} (N:Numbering R q) (nf:Nonfield R) (L:Fin t→R) :
    ∃ (r s:Nat) (A:Fin t→Fin r) (B:Fin t→Fin s), r*s=q ∧ 2≤r ∧ 2≤s ∧
      (∀ i j u v,A i=A j → B u=B v → L j*L u-L i*L u=L j*L v-L i*L v) ∧
       ∀ i j u v,B i=B j → A u=A v → L j*L u-L i*L u=L j*L v-L i*L v := by
  obtain ⟨a,nz,nu⟩:=nf
  obtain ⟨r,s,A,B,size,hr,hs,kill⟩:=PrincipalColors.factors N a nz nu
  refine ⟨r,s,fun i=>A (L i),fun i=>B (L i),size,hr,hs,?_,?_⟩
  · intro i j u v hA hB
    have h:=kill (L i) (L j) (L u) (L v) hA hB
    grind
  · intro i j u v hB hA
    have h:=kill (L u) (L v) (L i) (L j) hA hB
    grind

/-- The original three-quarters obstruction at arbitrary finite nonfield orders. -/
theorem three_quarters {q t k:Nat} (N:Numbering R q) (nf:Nonfield R)
    (rows:k≤t) (classes:t≤q) (dense:3*q<4*k) (L:Fin t→R) (E:Fin t→Fin t→Prop) [DecidableRel E]
    (degree:∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) : Repeated L E := by
  obtain ⟨r,s,A,B,size,hr,hs,h,_⟩:=differences N nf L
  have h1:=Nat.mul_le_mul_left r hs
  rw [Nat.mul_comm r 2] at h1
  have h2:=Nat.mul_le_mul_right s hr
  exact DenseTable.witness (0:R) (·+·) (·-·) (fun _=>by grind) (fun _ _=>by grind)
    (fun i j=>L i*L j) E A B h (by omega) (by omega) degree

/-- If more than half the classes are used, overlap above the square
root of the ring order forces two distinct common neighbors. -/
theorem partial_bound {q t k:Nat} (N:Numbering R q) (nf:Nonfield R)
    (rows:q<2*t) (overlap:t+q.sqrt<2*k) (L:Fin t→R) (E:Fin t→Fin t→Prop) [DecidableRel E]
    (degree:∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) : Repeated L E := by
  obtain ⟨r,s,A,B,size,hr,hs,h,g⟩:=differences N nf L
  exact FactorOrientation.witness size hr hs rows overlap (0:R) (·+·) (·-·)
    (fun _=>by grind) (fun _ _=>by grind) (fun i j=>L i*L j) E A B h g degree

/-- Full use of every ring class sharpens the upper bound to q/2+1
at every order except nine. Labels and directed rows are arbitrary. -/
theorem full_obstruction {q k:Nat} (N:Numbering R q) (nf:Nonfield R) (except:q≠9) (dense:q+2<2*k)
    (L:Fin q→R) (E:Fin q→Fin q→Prop) [DecidableRel E]
    (degree:∀ i,k≤(List.finRange q).countP (fun j=>decide (E i j))) : Repeated L E := by
  obtain ⟨r,s,A,B,size,hr,hs,h,g⟩:=differences N nf L
  exact FullTableExceptNine.witness size hr hs except dense (0:R) (·+·) (·-·)
    (fun _=>by grind) (fun _ _=>by grind) (fun i j=>L i*L j) E A B h g degree

theorem upper {q k:Nat} (N:Numbering R q) (nf:Nonfield R) (except:q≠9) (realized:Feasible R q k) :
    k≤q/2+1 := by
  obtain ⟨L,E,D,degree,free⟩:=realized
  letI:=D
  apply Classical.byContradiction
  intro no
  obtain ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩:=full_obstruction N nf except (by omega : q+2<2*k) L E degree
  exact zw (free x y z w xy xz yz xw yw)

/-- The order-nine value is attained for every nonfield of that order;
the upper bound holds for all finite orders, including sixteen. -/
theorem classification {q:Nat} (N:Numbering R q) (nf:Nonfield R) :
    (∀ k,Feasible R q k→k≤(if q=9 then 6 else q/2+1)) ∧ (q=9→Feasible R q 6) := by
  by_cases h:q=9
  · subst q
    have mx:=NineExactLift.maximum (R:=R) ⟨N.value,N.index,N.left,N.right⟩ nf
    refine ⟨?_,fun _=>mx.1⟩
    intro k realized
    exact mx.2 k realized
  · refine ⟨?_,fun impossible=>False.elim (h impossible)⟩
    intro k realized
    simp only [if_neg h]
    exact upper N nf h realized

private theorem trivial_order {q:Nat} (N:Numbering R q) (trivial:(1:R)=0) : q=1 := by
  have pos:0<q := by have:= (N.index 0).isLt;omega
  apply Classical.byContradiction
  intro different
  have two:1<q := by omega
  let i:Fin q:=⟨0,pos⟩
  let j:Fin q:=⟨1,two⟩
  have collapse (x:R) : x=0 := calc
    x=x*1 := by grind
    _=x*0 := congrArg (x*·) trivial
    _=0 := by grind
  have equal:N.value i=N.value j := (collapse _).trans (collapse _).symm
  have impossible:i=j := (N.left i).symm.trans ((congrArg N.index equal).trans (N.left j))
  have bad:=congrArg Fin.val impossible
  change 0=1 at bad
  contradiction

/-- The same full-degree result with the one-element ring included.
A finite commutative ring fails the field axioms when 1=0 or some
nonzero element has no multiplicative inverse. -/
theorem all_nonfields {q:Nat} (N:Numbering R q) (nf:(1:R)=0 ∨ Nonfield R) :
    (∀ k,Feasible R q k→k≤(if q=9 then 6 else q/2+1)) ∧ (q=9→Feasible R q 6) := by
  rcases nf with trivial|usual
  · have small:=trivial_order N trivial
    refine ⟨?_,fun nine=>False.elim (by omega)⟩
    rintro k ⟨L,E,D,degree,free⟩
    have bound:=degree (N.index 0)
    have count:=List.countP_le_length (l:=List.finRange q) (p:=fun j=>@decide _ (D (N.index 0) j))
    simp only [List.length_finRange] at count
    have other:q≠9:=by omega
    simp only [if_neg other]
    omega
  · exact classification N usual

#print axioms three_quarters
#print axioms partial_bound
#print axioms full_obstruction
#print axioms upper
#print axioms classification
#print axioms all_nonfields
end Ramsey552.UniversalRingBound

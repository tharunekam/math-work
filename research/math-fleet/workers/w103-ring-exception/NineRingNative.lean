import NineOrder
import FullTableExceptNine
import BoundaryRingExact

/-! The full-ring degree bound at every order and its exact exception in
the concrete ring ZMod 3 × ZMod 3. -/
namespace Ramsey552.NineRingNative
open BoundaryRingExact

/-- For all other cardinalities the half-order upper bound applies to
every finite nonfield, including all rings of order sixteen. -/
theorem upper {R : Type u} [CommRing R] [Fintype R] [Nontrivial R] (nf : ¬IsField R)
    (except : Fintype.card R≠9) {k : Nat} (realized : Feasible R k) : k≤Fintype.card R/2+1 := by
  obtain ⟨L,E,D,degree,free⟩:=realized
  letI := D
  obtain ⟨a,nz,nu⟩:=RingColors.nonunit_of_not_isField nf
  obtain ⟨r,s,A,B,size,hr,hs,collision⟩:=RingSharp.factor_colors a nz nu
  have difference (x y u v : R) (h:(y-x)*(v-u)=0) : y*u-x*u=y*v-x*v := by
    apply sub_eq_zero.mp
    calc
      (y*u-x*u)-(y*v-x*v) = -((y-x)*(v-u)) := by ring
      _ = 0 := by rw [h,neg_zero]
  by_contra! bad
  have density : Fintype.card R+2<2*k := by omega
  obtain ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩:=FullTableExceptNine.witness
    size hr hs except density (0:R) (·+·) (·-·) zero_add sub_add_cancel (fun i j=>L i*L j) E
    (fun i=>A (L i)) (fun i=>B (L i))
    (fun i j u v hA hB=>difference _ _ _ _ (collision (L i) (L j) (L u) (L v) hA hB))
    (fun i j u v hB hA=>difference _ _ _ _ (by rw [mul_comm];exact collision (L u) (L v) (L i) (L j) hA hB)) degree
  exact zw (free x y z w xy xz yz xw yw)

/-- In a nonfield of order nine, seven class neighbors force a repeated
pair by the square-root bound. -/
theorem upper_nine {R : Type u} [CommRing R] [Fintype R] [Nontrivial R] (nf : ¬IsField R)
    (size : Fintype.card R=9) {k : Nat} (realized : Feasible R k) : k≤6 := by
  obtain ⟨L,E,D,degree,free⟩:=realized
  letI := D
  by_contra! bad
  have root : (Fintype.card R).sqrt=3 := by rw [size];decide
  obtain ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩:=RingSharp.nonfield nf (by omega) (by omega) L E degree
  exact zw (free x y z w xy xz yz xw yw)

abbrev R9 := ZMod 3 × ZMod 3

private theorem order : Fintype.card R9=9 := by decide

private def label (i : Fin (Fintype.card R9)) : R9 :=
  let j:=Fin.cast order i
  (NineOrder.digit j.val 3,NineOrder.digit j.val 1)

private theorem label_inj : Function.Injective label := by
  intro i j e
  have h1:=congrArg (fun t : R9=>(show Fin 3 from t.1).val) e
  have h2:=congrArg (fun t : R9=>(show Fin 3 from t.2).val) e
  have hi:=i.isLt;have hj:=j.isLt
  rw [order] at hi hj
  change i.val/3%3=j.val/3%3 at h1
  change i.val/1%3=j.val/1%3 at h2
  apply Fin.ext
  omega

private def edge (i j : Fin (Fintype.card R9)) : Prop := NineClassGraph.Edge (label i) (label j)
private instance : DecidableRel edge := fun i j=>inferInstanceAs
  (Decidable (NineClassGraph.color (label i)≠NineClassGraph.color (label j)))

private theorem six : ∀ i,6≤(List.finRange (Fintype.card R9)).countP (fun j=>decide (edge i j)) := by decide

private theorem ternary : ∀ a b x : Fin 3,
    (show ZMod 3 from NineRingLift.ternary.next a b x)=(show ZMod 3 from a)*(show ZMod 3 from b)-(show ZMod 3 from x) := by decide

private def move (x : DenseTable.Vertex (Fintype.card R9) R9) : NineRingLift.Vertex := (label x.1,x.2)

private theorem move_inj : Function.Injective move := fun _ _ h=>
  Prod.ext (label_inj (congrArg Prod.fst h)) (congrArg Prod.snd h)

private theorem matching {x y : DenseTable.Vertex (Fintype.card R9) R9}
    (h : DenseTable.Adj (·+·) (fun i j=>label i*label j) edge x y) : NineRingLift.Adj (move x) (move y) := by
  refine ⟨h.1,Prod.ext ?_ ?_⟩
  · have eq:=congrArg Prod.fst h.2
    change x.2.1+y.2.1=(label x.1).1*(label y.1).1 at eq
    change (show ZMod 3 from NineRingLift.ternary.next (label x.1).1 (label y.1).1 x.2.1)=y.2.1
    rw [ternary,←eq];abel
  · have eq:=congrArg Prod.snd h.2
    change x.2.2+y.2.2=(label x.1).2*(label y.1).2 at eq
    change (show ZMod 3 from NineRingLift.ternary.next (label x.1).2 (label y.1).2 x.2.2)=y.2.2
    rw [ternary,←eq];abel

/-- The ideal-color obstruction's exceptional order is sharp in the native
product ring. The explicit lift has six class neighbors and 81 vertices. -/
theorem maximum_nine : Feasible R9 6 ∧ ∀ k,Feasible R9 k→k≤6 := by
  constructor
  · refine ⟨label,edge,inferInstance,six,?_⟩
    intro x y z w xy xz yz xw yw
    apply move_inj
    exact NineRingLift.common_unique (fun h=>xy (move_inj h)) (matching xz) (matching yz) (matching xw) (matching yw)
  · intro k hk
    apply upper_nine (R:=R9) _ order hk
    intro field
    have nz:((0,1):R9)≠0 := by decide
    obtain ⟨b,h⟩:=field.mul_inv_cancel nz
    have bad:=congrArg Prod.fst h
    change (0:ZMod 3)*b.1=1 at bad
    simpa only [zero_mul,zero_ne_one] using bad

#print axioms upper
#print axioms upper_nine
#print axioms maximum_nine
end Ramsey552.NineRingNative

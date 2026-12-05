import PrimeKernel
import ColorCluster
import EdgeGrid
import FiberDistance

/-! Count prescribed matching edges individually, allowing partial corruption
inside every cell. The graph may contain arbitrary further vertices or edges. -/
namespace Ramsey552.DisruptedEdges
open Lean.Grind PrincipalColors FiniteGroupImages GroupScalar AffineTranslation

abbrev Slot (t q:Nat):=Fin t×Fin q

def slots (t q:Nat):List (Slot t q):=EdgeGrid.cells (List.finRange t) (List.finRange q)

def left {A:Type} [IntModule A] (N:Numbering A q) (T:Fin t→Fin t→A) (i:Fin t) (z:Slot t q):A:=
  T i z.1-N.value z.2

def right {A:Type} (N:Numbering A q) (z:Slot t q):DenseTable.Vertex t A:=(z.1,N.value z.2)

noncomputable def present {A:Type} [IntModule A] (N:Numbering A q) (T:Fin t→Fin t→A)
    (G:Fin n→Fin n→Prop) (f:DenseTable.Vertex t A→Fin n) (i:Fin t) (z:Slot t q):Bool :=
  @decide (G (f (i,left N T i z)) (f (right N z))) (Classical.propDecidable _)

noncomputable def lost {A:Type} [IntModule A] (N:Numbering A q) (T:Fin t→Fin t→A)
    (G:Fin n→Fin n→Prop) (f:DenseTable.Vertex t A→Fin n) (E:Fin t→Fin t→Prop) [DecidableRel E] (i:Fin t):Nat:=
  (slots t q).countP (fun z=>decide (E i z.1) && !(present N T G f i z))

theorem occupied_bound {q t d p v g n:Nat} {A:Type} [IntModule A] (N:Numbering A q)
    (hp:Prime p) (hv:Prime v) (ne:p≠v) (pd:p∣q) (vd:v∣q) (many:q/v*(g-1)<t)
    (rows:Fin t→Morphism A) (L r s:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E]
    (G:Fin n→Fin n→Prop) (f:DenseTable.Vertex t A→Fin n)
    (sym:Std.Symm G) (irr:Std.Irrefl G) (free:¬LiteralFour.HasFour G) (inj:∀ x y,f x=f y→x=y)
    (deg:∀i,d≤(slots t q).countP (fun z=>decide (E i z.1) &&
      present N (translate (fun i j=>(rows i).fn (L j)) r s) G f i z)):
    g*d≤t*q+g*g*(q*(q/p)):=by
  let T:=translate (fun i j=>(rows i).fn (L j)) r s
  let active (i:Fin t) (z:Slot t q):=decide (E i z.1) && present N T G f i z
  obtain ⟨x,period⟩:=PrimeTorsion.cauchy N hp pd
  have stays (i:Fin t):mulNat p ((rows i).fn x)=0:=by rw [←HalfHom.respects,period.2.1,(rows i).zero]
  obtain ⟨a,code,cap,same⟩:=PrimeKernel.colors N hp hv ne vd (fun i=>(rows i).fn x) stays
  have vp:=hv.1
  have pp:=hp.1
  have cap':a≤q/v:=(Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
  have more:=Nat.mul_le_mul_right (g-1) cap'
  obtain ⟨c,ys,yd,len,tag⟩:=ColorCluster.find code (by omega : a*(g-1)<t)
  have edge {i:Fin t} {z:Slot t q} (act:active i z=true):G (f (i,left N T i z)) (f (right N z)):=by
    have keep:present N T G f i z=true:=(Bool.and_eq_true_iff.mp act).2
    exact @_root_.of_decide_eq_true _ (Classical.propDecidable _) keep
  have pair (i:Fin t) (hi:i∈ys) (j:Fin t) (hj:j∈ys) (ij:i≠j):
      (slots t q).countP (fun z=>active i z && active j z)≤q*(q/p):=by
    let D:=HalfHom.difference (rows j) (rows i)
    have kill:D.fn x=0:=by
      change (rows j).fn x-(rows i).fn x=0
      rw [same i j ((tag _ hi).trans (tag _ hj).symm)];grind
    obtain ⟨b,col,bound,matchcol⟩:=PrimeImage.colors N D period kill
    let ls:=(slots t q).filter (fun z=>active i z && active j z)
    let index (z:Slot t q):Fin q×Fin b:=(N.index (left N T i z),col (L z.1))
    have ind {z w:Slot t q} (hz:z∈ls) (hw:w∈ls) (eq:index z=index w):z=w:=by
      have first:=congrArg Prod.fst eq
      change N.index (left N T i z)=N.index (left N T i w) at first
      have lx:= (N.right _).symm.trans ((congrArg N.value first).trans (N.right _))
      have color:=congrArg Prod.snd eq
      have diff:=matchcol (L z.1) (L w.1) color
      change (rows j).fn (L z.1)-(rows i).fn (L z.1)=(rows j).fn (L w.1)-(rows i).fn (L w.1) at diff
      have ly:left N T j z=left N T j w:=by dsimp [left,T,translate] at lx ⊢;grind
      have ez:=Bool.and_eq_true_iff.mp (List.mem_filter.mp hz).2
      have ew:=Bool.and_eq_true_iff.mp (List.mem_filter.mp hw).2
      have leftne:f (i,left N T i z)≠f (j,left N T j z):=fun bad=>ij (congrArg Prod.fst (inj _ _ bad))
      have xw:=edge ew.1
      have yw:=edge ew.2
      rw [←lx] at xw
      rw [←ly] at yw
      have unique:=LiteralFour.unique_of_no_four sym irr free leftne (edge ez.1) (edge ez.2) xw yw
      have projected:=inj _ _ unique
      have fst:=congrArg Prod.fst projected
      have snd:=congrArg Prod.snd projected
      exact Prod.ext fst ((N.left _).symm.trans ((congrArg N.index snd).trans (N.left _)))
    have nd:ls.Nodup:=(EdgeGrid.distinct (List.nodup_finRange t) (List.nodup_finRange q)).filter _
    have mapnd:(ls.map index).Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (fun hz hw no eq=>no (ind hz hw eq)))
    have size:=mapnd.length_le_of_subset (l₂:=EdgeGrid.cells (List.finRange q) (List.finRange b)) (fun {_} _=>
      EdgeGrid.membership.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩)
    simp only [List.length_map,EdgeGrid.size,List.length_finRange] at size
    have bound':b≤q/p:=(Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
    rw [List.countP_eq_length_filter]
    exact Nat.le_trans size (Nat.mul_le_mul_left q bound')
  have total:=FamilyUnion.degree_bound ys (slots t q) active d (q*(q/p)) yd (fun i _=>deg i) pair
  simpa only [len,slots,EdgeGrid.size,List.length_finRange] using total

#print axioms occupied_bound
end Ramsey552.DisruptedEdges

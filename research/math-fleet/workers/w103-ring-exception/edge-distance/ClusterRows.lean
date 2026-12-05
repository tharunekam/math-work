import PrimeKernel
import HomRows
import ColorCluster

/-! A group of congruent row maps has small pairwise overlap if the lift is C4-free. -/
namespace Ramsey552.ClusterRows
open Lean.Grind PrincipalColors FiniteGroupImages GroupScalar AffineTranslation

theorem degree_bound {q t d p v g:Nat} {A:Type u} [IntModule A] (N:Numbering A q)
    (hp:Prime p) (hv:Prime v) (different:p≠v) (pd:p∣q) (vd:v∣q)
    (many:q/v*(g-1)<t) (rows:Fin t→Morphism A) (L:Fin t→A) (r s:Fin t→A)
    (E:Fin t→Fin t→Prop) [DecidableRel E]
    (degree:∀i,d≤(List.finRange t).countP (fun j=>decide (E i j)))
    (free:¬Witness (translate (fun i j=>(rows i).fn (L j)) r s) E):
    g*d≤t+g*g*(q/p):=by
  let T (i j:Fin t):=(rows i).fn (L j)
  have no:¬Witness T E:=fun w=>free (preserve T E r s w)
  obtain ⟨x,period⟩:=PrimeTorsion.cauchy N hp pd
  have stays (i:Fin t):mulNat p ((rows i).fn x)=0:=by
    rw [←HalfHom.respects,period.2.1,(rows i).zero]
  obtain ⟨a,code,cap,same⟩:=PrimeKernel.colors N hp hv different vd (fun i=>(rows i).fn x) stays
  have vp:=hv.1
  have pp:=hp.1
  have size:a≤q/v:=(Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
  have more:=Nat.mul_le_mul_right (g-1) size
  obtain ⟨c,ys,nd,length,tag⟩:=ColorCluster.find code (by omega : a*(g-1)<t)
  let P (i j:Fin t):=decide (E i j)
  have pair (i:Fin t) (hi:i∈ys) (j:Fin t) (hj:j∈ys) (ne:i≠j):
      (List.finRange t).countP (fun u=>P i u && P j u)≤q/p:=by
    let D:=HalfHom.difference (rows j) (rows i)
    have kill:D.fn x=0:=by
      change (rows j).fn x-(rows i).fn x=0
      rw [same i j ((tag _ hi).trans (tag _ hj).symm)];grind
    obtain ⟨b,col,bound,matchcol⟩:=PrimeImage.colors N D period kill
    let ls:=(List.finRange t).filter (fun u=>P i u && P j u)
    have rowmem {u:Fin t} (mem:u∈ls):E i u ∧ E j u:=by simpa [ls,P] using mem
    let index (u:Fin t):=col (L u)
    have lnd:ls.Nodup:=(List.nodup_finRange _).filter _
    have inj {u w:Fin t} (hu:u∈ls) (hw:w∈ls) (uw:u≠w) (e:index u=index w):False:=by
      have eu:=rowmem hu
      have ew:=rowmem hw
      exact no (DenseTable.lift (0:A) (·+·) (·-·) (fun _=>by grind) (fun _ _=>by grind)
        T E ne uw eu.1 eu.2 ew.1 ew.2 (matchcol (L u) (L w) e))
    have unique:(ls.map index).Nodup:=List.pairwise_map.mpr (lnd.imp_of_mem (fun hu hw ne e=>inj hu hw ne e))
    have length:=unique.length_le_of_subset (l₂:=List.finRange b) (fun {_} _=>List.mem_finRange _)
    simp only [List.length_map,List.length_finRange] at length
    have cap':b≤q/p:=(Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
    rw [List.countP_eq_length_filter]
    exact Nat.le_trans length cap'
  have result:=FamilyUnion.degree_bound ys (List.finRange t) P d (q/p) nd (fun i _=>degree i) pair
  simpa only [length,List.length_finRange] using result

#print axioms degree_bound
end Ramsey552.ClusterRows

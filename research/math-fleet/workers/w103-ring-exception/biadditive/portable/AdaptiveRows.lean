import DenseTable

/-! A row pair may choose its own coloring of the columns. -/
namespace Ramsey552.AdaptiveRows

private theorem collision (xs:List (Fin t)) (f:Fin t→Fin r) (nd:xs.Nodup) (long:r<xs.length):
    ∃ x∈xs,∃ y∈xs,x≠y ∧ f x=f y := by
  apply Classical.byContradiction
  intro none
  have distinct:(xs.map f).Nodup:=List.pairwise_map.mpr (nd.imp_of_mem (fun hx hy ne eq=>none ⟨_,hx,_,hy,ne,eq⟩))
  have bound:=distinct.length_le_of_subset (l₂:=List.finRange r) (fun {_} _=>List.mem_finRange _)
  simp only [List.length_map,List.length_finRange] at bound
  omega

private theorem overlap (xs:List (Fin t)) (P Q:Fin t→Bool):
    xs.countP P+xs.countP Q≤xs.length+(xs.filter (fun x=>P x && Q x)).length := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>cases hp:P x <;> cases hq:Q x <;> simp [hp,hq] at * <;> omega

theorem witness {C:Type v} (z:C) (add sub:C→C→C) (left:∀ x,add z x=x) (restore:∀ x y,add (sub x y) y=x)
    (table:Fin t→Fin t→C) (E:Fin t→Fin t→Prop) [DecidableRel E] (row:Fin t→Fin r) (few:r<t)
    (choose:∀ i j,i≠j→row i=row j→∃(s:Nat)(col:Fin t→Fin s),t+s<2*k ∧
      ∀ u v,col u=col v→sub (table j u) (table i u)=sub (table j v) (table i v))
    (degree:∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) :
    ∃ x y z w:DenseTable.Vertex t C,x≠y ∧ z≠w ∧ DenseTable.Adj add table E x z ∧
      DenseTable.Adj add table E y z ∧ DenseTable.Adj add table E x w ∧ DenseTable.Adj add table E y w := by
  let ls:=List.finRange t
  obtain ⟨i,_,j,_,ij,eq⟩:=collision ls row (List.nodup_finRange _) (by simpa [ls] using few)
  obtain ⟨s,col,dense,rect⟩:=choose i j ij eq
  let P (v:Fin t):=decide (E i v)
  let Q (v:Fin t):=decide (E j v)
  let common:=ls.filter (fun v=>P v && Q v)
  have count:=overlap ls P Q
  have a:k≤ls.countP P:=degree i
  have b:k≤ls.countP Q:=degree j
  have length:ls.length=t:=by simp [ls]
  have long:s<common.length:=by dsimp only [common];omega
  obtain ⟨u,hu,v,hv,uv,cols⟩:=collision common col ((List.nodup_finRange t).filter _) long
  have eu:E i u ∧ E j u:=by simpa [common,List.mem_filter,P,Q,ls] using hu
  have ev:E i v ∧ E j v:=by simpa [common,List.mem_filter,P,Q,ls] using hv
  exact DenseTable.lift z add sub left restore table E ij uv eu.1 eu.2 ev.1 ev.2 (rect u v cols)

#print axioms witness
end Ramsey552.AdaptiveRows

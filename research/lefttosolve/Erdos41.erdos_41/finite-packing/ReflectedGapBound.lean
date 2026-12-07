module
prelude
public import SharpGapBound

@[expose] public section
namespace Erdos41.ReflectedGapBound
open PositiveGapWord IntegerHistogram

private theorem one {α : Type} (xs : List α) :
    total (fun _ => (1:Int)) xs=(xs.length:Int) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Int.add_comm]

/-- The reflected full positive gap cloud captures at most two labels per source site. -/
theorem bound {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    (rows : List Edge) (sites : List Nat) (nd : rows.Nodup) (s : Int)
    (inside : ∀e∈rows,e.1∈sites ∧ e.2∈sites)
    (source : ∀e∈rows,P e.1 ∧ P e.2 ∧ e.2<e.1)
    (target : ∀e∈rows,Occurs P (s-((e.1:Int)-e.2))) : rows.length≤2*sites.length := by
  classical
  let U (e : Edge) := if h : e∈rows then (target e h).choose else 0
  let V (e : Edge) := if h : e∈rows then (target e h).choose_spec.choose else 0
  have data (e : Edge) (he : e∈rows) :
      P (U e) ∧ P (V e) ∧ V e<U e ∧ (U e:Int)-V e=s-((e.1:Int)-e.2) := by
    simpa only [U,V,dif_pos he] using (target e he).choose_spec.choose_spec
  by_cases old : ∃i j : Nat,P i ∧ P j ∧ s=(j:Int)-i
  · obtain ⟨i,j,hi,hj,eq⟩ := old
    have sub : rows⊆sites.map (fun x => (j,x))++sites.map (fun x => (x,i)) := by
      intro e he
      obtain ⟨a,b,lt⟩ := source e he
      obtain ⟨u,v,uv,value⟩ := data e he
      have h := PositiveGapGeometry.schur_chain hP b a v u hi hj lt uv (by omega) (by omega)
      rcases h with h|h
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨e.1,(inside e he).1,Prod.ext rfl (by omega)⟩)
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨e.2,(inside e he).2,Prod.ext (by omega) rfl⟩)
    have len := nd.length_le_of_subset sub
    simp only [List.length_append,List.length_map] at len
    omega
  · have cap (x : Nat) : (rows.filter fun e => decide (e.1=x)).length≤2 := by
      apply PrimitiveQuadFibres.degree P hP rows nd Prod.fst U Prod.snd V s _ _ _ x
      · intro r hr q hq ar _ cr _
        exact Prod.ext ar cr
      · intro e he
        obtain ⟨a,b,_⟩ := source e he
        obtain ⟨u,v,uv,value⟩ := data e he
        refine ⟨u,b,v,?_,by omega⟩
        intro same
        exact old ⟨V e,e.1,v,a,by omega⟩
      · intro e he
        have := (data e he).2.2.2
        omega
    have h := PrimitiveQuarticMass.marginal rows sites Prod.fst (fun _ => 1) (by intro x; decide)
      (fun e he => (inside e he).1) (fun x _ => cap x)
    rw [one,one] at h
    omega

end Erdos41.ReflectedGapBound
#print axioms Erdos41.ReflectedGapBound.bound

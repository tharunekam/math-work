module
prelude
public import TranslatedGapStars
public import TwoStarBudget
public import PrimitiveQuadFibres
public import Init.Classical

@[expose] public section
namespace Erdos41.SharpGapBound
open PositiveGapWord TranslatedGapStars

private theorem clean_path {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    (rows : List Edge) (u v : Edge → Nat) (s : Int) (nz : s≠0)
    (valid : ∀e∈rows,P e.1 ∧ P e.2 ∧ P (u e) ∧ P (v e) ∧ e.2<e.1 ∧ v e<u e)
    (gap : ∀e∈rows,(e.1:Int)-e.2+s=(u e:Int)-v e) : ¬HasPath rows := by
  rintro ⟨a,b,c,d,ab,ac,db,bc,ad⟩
  obtain ⟨ha,hb,hu₁,hv₁,ba,lt₁⟩ := valid _ ab
  obtain ⟨_,hc,hu₂,hv₂,ca,lt₂⟩ := valid _ ac
  obtain ⟨hd,_,hu₃,hv₃,bd,lt₃⟩ := valid _ db
  have e₁ := gap _ ab
  have e₂ := gap _ ac
  have e₃ := gap _ db
  simp only at e₁ e₂ e₃
  have f := PositiveGapFingerprint.unique hP ha hb hc hd hu₁ hv₁ hu₂ hv₂ hu₃ hv₃
    ba ca bd bc (Ne.symm ad) lt₁ lt₂ lt₃ (by omega) (by omega)
  exact nz (by omega)

private theorem native_budget {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    (rows : List Edge) (sites : List Nat) (nd : rows.Nodup) (u v : Edge → Nat)
    {i j : Nat} (hi : P i) (hj : P j) (ij : i≠j)
    (inside : ∀e∈rows,e.1∈sites ∧ e.2∈sites)
    (valid : ∀e∈rows,P e.1 ∧ P e.2 ∧ P (u e) ∧ P (v e) ∧ e.2<e.1 ∧ v e<u e)
    (gap : ∀e∈rows,(e.1:Int)-e.2+((j:Int)-i)=(u e:Int)-v e) :
    rows.length≤sites.length := by
  let key (e : Edge) := if e.1=i then e.2 else e.1
  have which (e : Edge) (he : e∈rows) :
      (e.1=i ∧ key e=e.2 ∧ e.2<i ∧ e.2<j) ∨
      (e.2=j ∧ key e=e.1 ∧ i<e.1 ∧ j<e.1) := by
    obtain ⟨a,b,c,d,ab,cd⟩ := valid e he
    rcases native hP a b c d hi hj ij ab cd (gap e he) with r|r
    · exact Or.inl ⟨r.1,by simp [key,r.1],r.2.2.2⟩
    · have di : e.1≠i := by omega
      exact Or.inr ⟨r.1,by simp [key,di],r.2.2.2⟩
  have inj (e f : Edge) (he : e∈rows) (hf : f∈rows) (same : key e=key f) : e=f := by
    rcases which e he with l|l <;> rcases which f hf with r|r <;> apply Prod.ext <;> omega
  have d : (rows.map key).Nodup :=
    List.pairwise_map.mpr (nd.imp_of_mem (fun he hf no eq => no (inj _ _ he hf eq)))
  have sub : rows.map key⊆sites := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    rcases which e he with h|h
    · rw [h.2.1]; exact (inside e he).2
    · rw [h.2.1]; exact (inside e he).1
  simpa only [List.length_map] using d.length_le_of_subset sub

/-- Three times the number of positive source gaps surviving any particular nonzero
translation into the entire B3 gap set is at most four times the source size. -/
theorem bound {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    (rows : List Edge) (sites : List Nat) (nd : rows.Nodup) (s : Int) (nz : s≠0)
    (inside : ∀e∈rows,e.1∈sites ∧ e.2∈sites)
    (source : ∀e∈rows,P e.1 ∧ P e.2 ∧ e.2<e.1)
    (target : ∀e∈rows,Occurs P ((e.1:Int)-e.2+s)) :
    3*rows.length≤4*sites.length := by
  classical
  let U (e : Edge) := if h : e∈rows then (target e h).choose else 0
  let V (e : Edge) := if h : e∈rows then (target e h).choose_spec.choose else 0
  have data (e : Edge) (he : e∈rows) :
      P (U e) ∧ P (V e) ∧ V e<U e ∧ (U e:Int)-V e=(e.1:Int)-e.2+s := by
    simpa only [U,V,dif_pos he] using (target e he).choose_spec.choose_spec
  have valid (e : Edge) (he : e∈rows) :
      P e.1 ∧ P e.2 ∧ P (U e) ∧ P (V e) ∧ e.2<e.1 ∧ V e<U e :=
    ⟨(source e he).1,(source e he).2.1,(data e he).1,(data e he).2.1,
      (source e he).2.2,(data e he).2.2.1⟩
  have gap (e : Edge) (he : e∈rows) := (data e he).2.2.2.symm
  by_cases old : ∃i j : Nat,P i ∧ P j ∧ s=(j:Int)-i
  · obtain ⟨i,j,hi,hj,eq⟩ := old
    have b := native_budget hP rows sites nd U V hi hj (by omega) inside valid (by
      intro e he; simpa only [←eq] using gap e he)
    omega
  apply TwoStarBudget.bound rows sites nd inside
  · intro x _
    apply PrimitiveQuadFibres.degree P hP rows nd Prod.fst V Prod.snd U (-s) _ _ _ x
    · intro r hr q hq ar _ cr _
      exact Prod.ext ar cr
    · intro e he
      obtain ⟨a,b,c,d,ab,cd⟩ := valid e he
      refine ⟨d,b,c,?_,by omega⟩
      intro same
      exact old ⟨e.1,U e,a,c,by have := gap e he; omega⟩
    · intro e he
      have := gap e he
      omega
  · intro x _
    apply PrimitiveQuadFibres.degree P hP rows nd Prod.snd U Prod.fst V s _ _ _ x
    · intro r hr q hq ar _ cr _
      exact Prod.ext cr ar
    · intro e he
      obtain ⟨a,b,c,d,ab,cd⟩ := valid e he
      refine ⟨c,a,d,?_,by omega⟩
      intro same
      exact old ⟨V e,e.2,d,b,by have := gap e he; omega⟩
    · intro e he
      have := gap e he
      omega
  · exact clean_path hP rows U V s nz valid gap

end Erdos41.SharpGapBound
#print axioms Erdos41.SharpGapBound.bound

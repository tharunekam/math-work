module
prelude
public import CrossingLocalBudget

@[expose] public section
namespace Erdos41.CrossingSharedValues
open CrossingBoxes CrossingHorizon CrossingWindow CrossingLocalBudget CubicWindowPacking

/-- A rank-separated catalog spends a common signed-value interval. The
caller may establish the value window by an arbitrary local estimate. -/
theorem capacity (P : Nat → Prop) (valid : ListTripleBridge.Unique P) (f : Nat → Nat)
    (inc : Increasing f) (L X W : Nat) (m r : Nat → Nat)
    (const : ∀j,j<L → m j*m j*r j=X) (sep : ∀i j,i<j → j<L → 2*m i≤m j)
    (good : ∀j,j<L → ∀t,t∈box (m j) (r j) →
      (record f (m j) t).valid P ∧ -(W:Int)≤(record f (m j) t).signedValue ∧
        (record f (m j) t).signedValue≤(W:Int)) : L*X≤2*W+1 := by
  let row := fun z : Ticket => record f (m z.1) z.2
  let rows := (catalog L m r).map row
  have distinct : rows.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (distinct_catalog L m r)
    intro z w hz hw ne eq
    exact ne (identity_of_rows inc sep hz hw eq)
  have fits (v : Row) (hv : v∈rows) : v.valid P ∧ -(W:Int)≤v.signedValue ∧ v.signedValue≤(W:Int) := by
    obtain ⟨⟨j,t⟩,hz,rfl⟩ := List.mem_map.mp hv
    obtain ⟨jL,ht⟩ := mem_family.mp hz
    exact good j (List.mem_range.mp jL) t ht
  have bound := shared_capacity P valid rows W distinct
    (fun v hv => (fits v hv).1) (fun v hv => (fits v hv).2)
  simpa only [rows,List.length_map,length_catalog L X m r const] using bound

/-- Rank and value bounds on a first pair-sum crossing without a gap
hypothesis. Consecutive crossing intervals are open on their lower side. -/
theorem frame {f : Nat → Nat} {m a b : Nat} (inc : Increasing f) (_mp : 0<m) (am : a<m) (bm : b<m)
    (horizon : 2*f (3*m)≤f (6*m)) :
    let i := m+a
    let j := 2*m+b
    let S := f i+f j
    let c := crossing f S
    i<j ∧ j<c ∧ c≤6*m ∧ f (c-1)<S ∧ S≤f c := by
  let i := m+a
  let j := 2*m+b
  let S := f i+f j
  let c := crossing f S
  change i<j ∧ j<c ∧ c≤6*m ∧ f (c-1)<S ∧ S≤f c
  have low : 0<i := by dsimp [i]; omega
  have pos : 0<f i := Nat.lt_of_le_of_lt (Nat.zero_le _) (inc 0 i low)
  have one := mono inc (i:=i) (j:=3*m) (by dsimp [i]; omega)
  have two := mono inc (i:=j) (j:=3*m) (by dsimp [j]; omega)
  have lim : S≤f (6*m) := by dsimp only [S]; omega
  have reached := crossing_spec (f:=f) (t:=S) ⟨_,lim⟩
  have hit : S≤f c := reached.1
  have cap : c≤6*m := reached.2 _ lim
  have after : j<c := by
    by_cases bad : c≤j
    · have v := mono inc bad
      dsimp only [S] at hit
      omega
    · omega
  have prev : f (c-1)<S := by
    by_cases bad : S≤f (c-1)
    · have v : c≤c-1 := reached.2 _ bad; omega
    · omega
  exact ⟨by dsimp [i,j]; omega,after,cap,prev,hit⟩

end Erdos41.CrossingSharedValues
#print axioms Erdos41.CrossingSharedValues.capacity
#print axioms Erdos41.CrossingSharedValues.frame

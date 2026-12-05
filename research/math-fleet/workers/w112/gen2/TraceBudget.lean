import OMAReductions.R_mo_364725_R2

/-! Equality in the exterior pattern count on a physical coface with three
marked facets. The label set is arbitrary, so only the physical incidence
translation depends on the registered mesh. -/
namespace W112.TraceBudget
open OMA.R_mo_364725_R2
variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

def unlike (W : Finset ι) (F : ι → Finset α) (P : Finset (Finset ι)) :
    Finset (Finset ι) :=
  P.filter (fun s => ∃ v∈W,∃ w∈W,F v≠F w ∧ s={v,w})

private theorem includes {W : Finset ι} {F : ι → Finset α} {P : Finset (Finset ι)}
    (pairs : ∀ v∈W,∀ w∈W,F v≠F w → {v,w}∈P)
    (v : ι) (hv : v∈W) (w : ι) (hw : w∈W) (diff : F v≠F w) :
    {v,w}∈unlike W F P := Finset.mem_filter.mpr ⟨pairs v hv w hw diff,v,hv,w,hw,diff,rfl⟩

omit [DecidableEq ι] [DecidableEq α] in
private theorem sum_min (W : Finset ι) (F : ι→Finset α) (k : ℕ)
    (bounds : ∀ v∈W,k≤(F v).card) : k*W.card≤ ∑ v∈W,(F v).card := by
  simpa [Nat.nsmul_eq_mul,Nat.mul_comm] using Finset.sum_le_sum bounds

omit [DecidableEq ι] [DecidableEq α] in
/-- A constant exterior label at the three-density boundary has exactly
three traces. No two-exterior pair remains and no eligible internal trace
can occur in that label. -/
theorem constant_case {W : Finset ι} {F : ι → Finset α} {P : Finset (Finset ι)}
    {Q : Finset α} {a : ι} (ha : a∈W) (same : ∀ v∈W,F v=F a)
    (minTwo : ∀ v∈W,2≤(F v).card)
    (small : ∀ v∈W,(F v).card=2 → F v⊆Q)
    (notAll : ∀ t∈Q,¬∀ v∈W,t∈F v)
    (cap : (∑ v∈W,(F v).card)+P.card ≤ 3*W.card) :
    (F a).card=3 ∧ P=∅ ∧ Disjoint (F a) Q := by
  classical
  have dis : Disjoint (F a) Q := Finset.disjoint_left.mpr (by
    intro x hx xq
    exact notAll x xq (fun v hv => same v hv ▸ hx))
  have low := minTwo a ha
  have ne : (F a).card≠2 := by
    intro two
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(F a).card by omega)
    exact Finset.disjoint_left.mp dis hx (small a ha two hx)
  have exactSum : (∑ v∈W,(F v).card)=W.card*(F a).card := by
    calc
      _ = ∑ _v∈W,(F a).card := Finset.sum_congr rfl (fun v hv => congrArg Finset.card (same v hv))
      _ = _ := by simp
  have pos := Finset.card_pos.mpr (show W.Nonempty from ⟨a,ha⟩)
  have upper : (F a).card≤3 := by
    by_contra! large
    have expensive := Nat.mul_le_mul_left W.card (show 4 ≤ (F a).card by omega)
    rw [exactSum] at cap
    omega
  have size : (F a).card=3 := by omega
  rw [exactSum,size] at cap
  exact ⟨size,Finset.card_eq_zero.mp (by omega),dis⟩

/-- Equality with a nonconstant label of size at least three leaves exactly
one such exterior vertex, exactly two label types and one unlike pair per
other exterior vertex. The exceptional label avoids both common traces. -/
theorem mixed_large {W : Finset ι} {F : ι → Finset α} {P : Finset (Finset ι)}
    {Q : Finset α} {a b : ι} (ha : a∈W) (hb : b∈W) (diff : F a≠F b)
    (big : 2<(F a).card) (minTwo : ∀ v∈W,2≤(F v).card)
    (small : ∀ v∈W,(F v).card=2 → F v⊆Q)
    (notAll : ∀ t∈Q,¬∀ v∈W,t∈F v)
    (pairs : ∀ v∈W,∀ w∈W,F v≠F w → {v,w}∈P)
    (cap : (∑ v∈W,(F v).card)+P.card ≤ 3*W.card) :
    (F a).card=3 ∧ (F b).card=2 ∧ (∀v∈W,v≠a → F v=F b) ∧
      Disjoint (F a) (F b) ∧ P=unlike W F P ∧ P.card=W.card-1 := by
  classical
  let U := unlike W F P
  have sub : U⊆P := Finset.filter_subset _ _
  obtain ⟨base,third⟩ := label_pairs F U (includes pairs) ha hb diff
  have sizeRel := Finset.card_le_card sub
  have eraseA := Finset.sum_erase_add W (fun v => (F v).card) ha
  have rest := sum_min (W.erase a) F 2 (fun v hv => minTwo v (Finset.mem_of_mem_erase hv))
  rw [Finset.card_erase_of_mem ha] at rest
  have positive := Finset.card_pos.mpr (show W.Nonempty from ⟨a,ha⟩)
  have da : (F a).card=3 := by omega
  have costP : P.card=W.card-1 := by omega
  have allSmall (v : ι) (hv : v∈W) (va : v≠a) : (F v).card=2 := by
    have hve := Finset.mem_erase.mpr ⟨va,hv⟩
    have second := Finset.sum_erase_add (W.erase a) (fun x => (F x).card) hve
    have lower := sum_min ((W.erase a).erase v) F 2 (fun x hx =>
      minTwo x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
    rw [Finset.card_erase_of_mem hve,Finset.card_erase_of_mem ha] at lower
    have mind := minTwo v hv
    omega
  have ba : b≠a := fun eq => diff (eq ▸ rfl)
  have labels (v : ι) (hv : v∈W) (va : v≠a) : F v=F b := by
    by_contra ne
    have na : F v≠F a := fun eq => by
      have d := allSmall v hv va
      rw [eq,da] at d
      omega
    have too := third ⟨v,hv,na,ne⟩
    omega
  have db := allSmall b hb ba
  have dis : Disjoint (F a) (F b) := Finset.disjoint_left.mpr (by
    intro x xa xb
    apply notAll x (small b hb db xb)
    intro v hv
    by_cases va : v=a
    · simpa [va] using xa
    · rw [labels v hv va]
      exact xb)
  exact ⟨da,db,labels,dis,(Finset.eq_of_subset_of_card_le sub (by omega)).symm,costP⟩


/-- When all varying labels have two traces, the no-star condition forces a
third label. The exterior-pair tally is exhausted by the unlike pairs. -/
theorem small_case {W : Finset ι} {F : ι → Finset α} {P : Finset (Finset ι)}
    {Q : Finset α} {a b : ι} (ha : a∈W) (hb : b∈W) (diff : F a≠F b)
    (allTwo : ∀ v∈W,(F v).card=2) (inQ : ∀ v∈W,F v⊆Q) (three : Q.card≤3)
    (notAll : ∀ t∈Q,¬∀ v∈W,t∈F v) (pairs : ∀ v∈W,∀ w∈W,F v≠F w → {v,w}∈P)
    (cap : (∑ v∈W,(F v).card)+P.card ≤ 3*W.card) :
    P=unlike W F P ∧ P.card=W.card := by
  classical
  let U := unlike W F P
  have sub : U⊆P := Finset.filter_subset _ _
  have rel := Finset.card_le_card sub
  have same := Finset.card_union_add_card_inter (F a) (F b)
  have unionCount := (Finset.card_le_card (Finset.union_subset (inQ a ha) (inQ b hb))).trans three
  rw [allTwo a ha,allTwo b hb] at same
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(F a ∩ F b).card by omega)
  obtain ⟨xa,xb⟩ := Finset.mem_inter.mp hx
  have none := notAll x (inQ a ha xa)
  push Not at none
  obtain ⟨c,hc,xc⟩ := none
  have third := (label_pairs F U (includes pairs) ha hb diff).2
    ⟨c,hc,fun eq => xc (eq ▸ xa),fun eq => xc (eq ▸ xb)⟩
  have total := sum_min W F 2 (fun v hv => (allTwo v hv).ge)
  exact ⟨(Finset.eq_of_subset_of_card_le sub (by omega)).symm,by omega⟩

end W112.TraceBudget

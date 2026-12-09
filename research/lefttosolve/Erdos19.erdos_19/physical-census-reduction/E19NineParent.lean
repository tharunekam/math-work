import E19DisjointTriples
import E19PhysicalCensus

namespace E19NineParent
open E19Certificate E19MappedFamily E19AutomaticExtension E19LayerWitness E19CensusInduction
open scoped BigOperators

private theorem counts {rows : List Nat} (nd : rows.Nodup)
    (bd : ∀ m∈rows, m<2^12) :
    (decoded rows).card=rows.length ∧
      (∑ A∈decoded rows,A.card.choose 2-1)=loss rows := by
  induction rows with
  | nil => simp [decoded,loss]
  | cons m rows ih =>
    have n := List.nodup_cons.mp nd
    have bm := bd m List.mem_cons_self
    have tail (x : Nat) (hx : x∈rows) := bd x (List.mem_cons_of_mem _ hx)
    have old := ih n.2 tail
    have absent : decode m∉decoded rows := by
      intro mem
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      exact n.1 ((E19PhysicalCensus.decode_injective_bounded (tail x hx) bm eq) ▸ hx)
    have ins : decoded (m::rows)=insert (decode m) (decoded rows) := by simp [decoded]
    rw [ins,Finset.card_insert_of_notMem absent,Finset.sum_insert absent,old.1,old.2]
    constructor
    · rfl
    · change (decode m).card.choose 2-1+loss rows=
        (points m).length*((points m).length-1)/2-1+loss rows
      rw [E19PhysicalCensus.points_card bm,Nat.choose_two_right]

private theorem decoded_mem {rows : List Nat} {m : Nat} (h : m∈rows) :
    decode m∈decoded rows := List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,h,rfl⟩)

private theorem large {rows : List Nat} (geo : E19CensusOrder.Geometry rows) :
    ∀ A∈decoded rows, 3≤A.card := by
  intro A ha
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  rw [←E19PhysicalCensus.points_card (geo.bounded m hm)]
  exact (geo.size m hm).1

private theorem pairwise {rows : List Nat} (geo : E19CensusOrder.Geometry rows) :
    ∀ A∈decoded rows, ∀ B∈decoded rows, A≠B → (A∩B).card≤1 := by
  intro A ha B hb ne
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have a:=Finset.mem_inter.mp hx
  have b:=Finset.mem_inter.mp hy
  exact Fin.ext (geo.linear m hm n hn (fun h => ne (congrArg decode h)) x.val y.val
    (Finset.mem_filter.mp a.1).2 (Finset.mem_filter.mp b.1).2
    (Finset.mem_filter.mp a.2).2 (Finset.mem_filter.mp b.2).2)

private theorem decoded_apart {m n : Nat} (bm : m<2^12)
    (dis : Disjoint (decode m) (decode n)) : m &&& n=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hm : m.testBit i=true
  · have low : i<12 := List.mem_range.mp (List.mem_filter.mp ((point_spec bm).mpr hm)).1
    let x : Point := ⟨i,by omega⟩
    have a : x∈decode m := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
    have no : n.testBit i≠true := fun hn => Finset.disjoint_left.mp dis a
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    cases hn : n.testBit i <;> simp_all [Nat.testBit_and]
  · cases e : m.testBit i <;> simp_all [Nat.testBit_and]

/-- Any legal geometry of ranks nine through eleven contains two disjoint
cardinality-three masks, in the original site coordinates. -/
theorem disjoint_masks {rows : List Nat} (geo : E19CensusOrder.Geometry rows) (nine : 9≤rows.length) :
    ∃ m∈rows, ∃ n∈rows, E19CensusOrder.card m=3 ∧ E19CensusOrder.card n=3 ∧ m≠n ∧ m &&& n=0 := by
  classical
  let S:=Finset.univ.erase (12 : Point)
  have sites : S.card≤12 := by decide
  have inside (A : Block) (ha : A∈decoded rows) : A⊆S := by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro same
    subst x
    have bad : m.testBit 12=true := (Finset.mem_filter.mp hx).2
    rw [Nat.testBit_lt_two_pow (geo.bounded m hm)] at bad
    contradiction
  have data:=counts geo.distinct geo.bounded
  obtain ⟨A,ha,B,hb,sa,sb,ne,dis⟩ := E19DisjointTriples.disjoint_within_budget sites inside
    (large geo) (pairwise geo) (data.2.trans_le geo.budget) (by omega : 9≤(decoded rows).card)
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  exact ⟨m,hm,n,hn,(E19PhysicalCensus.points_card (geo.bounded m hm)).trans sa,
    (E19PhysicalCensus.points_card (geo.bounded n hn)).trans sb,
    fun eq => ne (congrArg decode eq),decoded_apart (geo.bounded m hm) dis⟩

private theorem constant_sorted {rows : List Nat} (all : ∀ m∈rows, E19CensusOrder.card m=3) :
    rows.Pairwise (fun m n => E19CensusOrder.card n≤E19CensusOrder.card m) := by
  induction rows with
  | nil => exact .nil
  | cons m rows ih =>
    apply List.pairwise_cons.mpr
    exact ⟨fun n hn => by rw [all m List.mem_cons_self,all n (List.mem_cons_of_mem _ hn)],
      ih (fun n hn => all n (List.mem_cons_of_mem _ hn))⟩

private theorem legal_tail {m : Nat} {rows : List Nat} (h : Legal (m::rows)) : Legal rows := by
  cases h <;> assumption

/-- A ten- or eleven-line instance is a legal continuation of a nine-line
instance by one block or by two disjoint blocks. The original labels, complete
legality, and missing-site/five-color continuation hypotheses are preserved. -/
theorem decompose {rows : List Nat} (geo : E19CensusOrder.Geometry rows)
    (rank : rows.length=10 ∨ rows.length=11) :
    ∃ future old : List Nat, rows.Perm (future++old) ∧ old.length=9 ∧ Legal old ∧
      Legal (future++old) ∧ (future++old).Nodup ∧
      (∀ m∈future, ∀ n∈future, m≠n → m &&& n=0) := by
  classical
  rcases rank with ten|eleven
  · obtain ⟨ordered,p,leg⟩ := E19CensusOrder.arrange geo
    cases ordered with
    | nil => have size:=p.length_eq; simp at size; omega
    | cons m old =>
      have size:=p.length_eq
      refine ⟨[m],old,p,?_,legal_tail leg,leg,p.nodup geo.distinct,?_⟩
      · simp only [List.length_cons] at size;omega
      · intro a ha b hb ne
        simp only [List.mem_singleton] at ha hb
        exact False.elim (ne (ha.trans hb.symm))
  · have data:=counts geo.distinct geo.bounded
    have allBlock:=E19DisjointTriples.all_triples_of_eleven (large geo) (data.2.trans_le geo.budget)
      (data.1.trans eleven)
    have all (m : Nat) (hm : m∈rows) : E19CensusOrder.card m=3 :=
      (E19PhysicalCensus.points_card (geo.bounded m hm)).trans (allBlock _ (decoded_mem hm))
    obtain ⟨m,hm,n,hn,_,_,ne,apart⟩ := disjoint_masks geo (by omega)
    let mid:=rows.erase m
    let old:=mid.erase n
    have hn' : n∈mid := (List.mem_erase_of_ne ne.symm).mpr hn
    have p : rows.Perm (m::n::old) :=
      (List.perm_cons_erase hm).trans ((List.perm_cons_erase hn').cons m)
    have leg : Legal (m::n::old) := E19CensusOrder.ordered_legal (geo.perm p)
      (constant_sorted (fun j hj => all j (p.mem_iff.mpr hj)))
    have size:=p.length_eq
    refine ⟨[m,n],old,p,?_,legal_tail (legal_tail leg),leg,p.nodup geo.distinct,?_⟩
    · simp only [List.length_cons] at size;omega
    · intro a ha b hb diff
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact False.elim (diff rfl)
      · exact apart
      · simpa only [Nat.and_comm] using apart
      · exact False.elim (diff rfl)

end E19NineParent
#print axioms E19NineParent.disjoint_masks
#print axioms E19NineParent.decompose

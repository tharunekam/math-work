import E19ArbitraryHole
import E19ExactPaletteTable

namespace E19PartialChild
open E19Certificate E19MappedFamily E19PhysicalCensus E19ArbitraryHole E19MaskKey
open E19AutomaticExtension E19LayerWitness
open scoped BigOperators

theorem decoded_card (rows : List Nat) (nd : rows.Nodup) (bounded : ∀ m ∈ rows, m < 2^12) :
    (decoded rows).card = rows.length := by
  induction rows with
  | nil => simp [decoded]
  | cons m old ih =>
    have n := List.nodup_cons.mp nd
    have left := bounded m (List.mem_cons_self ..)
    have right (q : Nat) (hq : q ∈ old) := bounded q (List.mem_cons_of_mem _ hq)
    have absent : decode m ∉ decoded old := by
      intro h
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact n.1 ((decode_injective_bounded (right q hq) left eq) ▸ hq)
    have split : decoded (m :: old) = insert (decode m) (decoded old) := by simp [decoded]
    rw [split,Finset.card_insert_of_notMem absent,ih n.2 right,List.length_cons]

theorem geometry_of_budget (L : Family) (hole : ∀ a ∈ large L, (12 : Point) ∉ a)
    (upper : ∀ a ∈ large L, a.card ≤ 5)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (paid : (∑ a ∈ large L, E19PairBudget.cost a) ≤ 23) :
    ∃ rows, large L = decoded rows ∧ rows.length = (large L).card ∧ E19CensusOrder.Geometry rows := by
  obtain ⟨rows,rep,nd,bd,spent⟩ := present (large L) hole
  have member (m) (hm : m ∈ rows) : decode m ∈ large L := rep ▸ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩))
  refine ⟨rows,rep.symm,?_,?_⟩
  · rw [← rep,decoded_card rows nd bd]
  refine ⟨nd,bd,?_,?_,?_⟩
  · intro m hm
    have low : 3 ≤ (decode m).card := (Finset.mem_filter.mp (member m hm)).2
    have high := upper _ (member m hm)
    change 3 ≤ (points m).length ∧ (points m).length < 6
    rw [points_card (bd m hm)]
    omega
  · intro m hm n hn diff x y mx my nx ny
    have physical : decode m ≠ decode n := fun e => diff (decode_injective_bounded (bd m hm) (bd n hn) e)
    have cap := linear _ (Finset.mem_filter.mp (member m hm)).1 _
      (Finset.mem_filter.mp (member n hn)).1 physical
    have low {i : Nat} (h : m.testBit i = true) : i < 12 :=
      List.mem_range.mp (List.mem_filter.mp ((point_spec (bd m hm)).mpr h)).1
    let vx : Point := ⟨x,by have h := low mx; omega⟩
    let vy : Point := ⟨y,by have h := low my; omega⟩
    have both (v : Point) (mh : m.testBit v.val = true) (nh : n.testBit v.val = true) :
        v ∈ decode m ∩ decode n := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,mh⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nh⟩⟩
    exact congrArg Fin.val (Finset.card_le_one.mp cap vx (both vx mx nx) vy (both vy my ny))
  · rw [spent]
    exact paid

def RankComplete (k : Nat) : Prop := ∀ rows, E19CensusOrder.Geometry rows →
  rows.length = k → ∃ model code, E19Unordered.Equivalent 12 rows model ∧ E19Packed.good 12 (model,code) = true

theorem solve_partial {k : Nat} (done : RankComplete k) (L : Family) (S : Finset Point)
    (minimum : ∀ A ∈ L, 2 ≤ A.card)
    (linear : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) (upper : ∀ A ∈ L, A.card ≤ 5)
    (size : S.card ≤ 12) (inside : ∀ A ∈ large L, A ⊆ S)
    (paid : (∑ A ∈ large L, (A.card.choose 2 - 1)) ≤ 23) (rank : (large L).card = k) : Proper 12 L := by
  classical
  have fewer : S.card < (Finset.univ : Finset Point).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨hole,_,missing⟩ := Finset.exists_mem_notMem_of_card_lt_card fewer
  let e : Point ≃ Point := Equiv.swap hole 12
  have sends : e hole = (12 : Point) := Equiv.swap_apply_left _ _
  have clear (b : Block) (hb : b ∈ large (relabel e L)) : (12 : Point) ∉ b := by
    rw [large_relabel] at hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    intro h
    obtain ⟨v,hv,v12⟩ := Finset.mem_map.mp h
    have eq : v = hole := e.injective (v12.trans sends.symm)
    exact missing (eq ▸ inside a ha hv)
  have upper' (b : Block) (hb : b ∈ large (relabel e L)) : b.card ≤ 5 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hb).1
    simpa using upper a ha
  have min' (b : Block) (hb : b ∈ relabel e L) : 2 ≤ b.card := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    simpa using minimum a ha
  have lin' (a : Block) (ha : a ∈ relabel e L) (b : Block) (hb : b ∈ relabel e L)
      (ne : a ≠ b) : (a ∩ b).card ≤ 1 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    change (x.map e.toEmbedding ∩ y.map e.toEmbedding).card ≤ 1
    rw [← Finset.map_inter,Finset.card_map]
    exact linear x hx y hy (fun eq => ne (congrArg e.finsetCongr eq))
  have paid' : (∑ A ∈ large (relabel e L), E19PairBudget.cost A) ≤ 23 := by
    rw [large_relabel]
    simpa [relabel,E19PairBudget.cost] using paid
  have rank' : (large (relabel e L)).card = k := by
    rw [large_relabel]
    simpa [relabel] using rank
  obtain ⟨rows,rep,count,geo⟩ := geometry_of_budget (relabel e L) clear upper' lin' paid'
  obtain ⟨model,code,equiv,checked⟩ := done rows geo (count.trans rank')
  obtain ⟨f,_,form⟩ := transport equiv
  apply pull_coloring e
  exact E19ExactPaletteTable.color_of_packed (by decide) (model,code) checked f.toEmbedding
    (by rw [rep]; exact form) min' lin'

end E19PartialChild
#print axioms E19PartialChild.decoded_card
#print axioms E19PartialChild.geometry_of_budget
#print axioms E19PartialChild.solve_partial

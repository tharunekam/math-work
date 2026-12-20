import E19PhysicalPalette
import E19CensusOrder
import E19PairBudget

namespace E19PhysicalCensus
open E19Certificate E19MappedFamily E19MaskKey E19AutomaticExtension E19LayerWitness
open scoped BigOperators

/-- The first twelve incidence bits of a physical block in the chart with hole 12. -/
def encode (a : Block) : Nat :=
  key 0 (List.ofFn fun i : Fin 12 => if i.castSucc ∈ a then 1 else 0)

theorem encode_bound (a : Block) : encode a < 2^12 := by
  simpa [encode] using E19Transpose.key_bound 0
    (List.ofFn fun i : Fin 12 => if i.castSucc ∈ a then 1 else 0)

theorem read_bit (a : Block) (i : Fin 12) :
    (encode a).testBit i.val = decide (i.castSucc ∈ a) := by
  let ds := List.ofFn fun j : Fin 12 => if j.castSucc ∈ a then (1 : Nat) else 0
  have hi : i.val < ds.length := by simp [ds, i.isLt]
  change (key 0 ds).testBit i.val = _
  rw [bit_key]
  simp only [entry,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
  simp only [ds,List.getElem_ofFn]
  change (if (⟨i.val,i.isLt⟩ : Fin 12).castSucc ∈ a then (1 : Nat) else 0).testBit 0 =
    decide (i.castSucc ∈ a)
  by_cases h : i.castSucc ∈ a <;> simp [h] <;> decide

theorem decode_encode (a : Block) (hole : (12 : Point) ∉ a) : decode (encode a) = a := by
  ext v
  simp only [decode,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases low : v.val < 12
  · let i : Fin 12 := ⟨v.val,low⟩
    have same : i.castSucc = v := Fin.ext rfl
    have val := read_bit a i
    change (encode a).testBit v.val = decide (i.castSucc ∈ a) at val
    rw [val,same,decide_eq_true_eq]
  · have same : v = (12 : Point) := by
      apply Fin.ext
      have bound := v.isLt
      change v.val = 12
      omega
    subst v
    have bit : (encode a).testBit 12 = false := Nat.testBit_lt_two_pow (encode_bound a)
    change (encode a).testBit 12 = true ↔ (12 : Point) ∈ a
    simp [bit,hole]

private theorem decoded_member {m : Nat} {rows : List Nat} (h : m ∈ rows) :
    decode m ∈ decoded rows := List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,h,rfl⟩)

theorem points_card {m : Nat} (bound : m < 2^12) : (points m).length = (decode m).card := by
  classical
  have same : (decode m).image Fin.val = (points m).toFinset := by
    ext n
    constructor
    · intro hn
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
      exact List.mem_toFinset.mpr ((point_spec bound).mpr (Finset.mem_filter.mp hv).2)
    · intro hn
      have member := List.mem_toFinset.mp hn
      have low : n < 12 := List.mem_range.mp (List.mem_filter.mp member).1
      let v : Point := ⟨n,by omega⟩
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(point_spec bound).mp member⟩,rfl⟩
  have count := congrArg Finset.card same
  have nd : (points m).Nodup := List.nodup_range.sublist List.filter_sublist
  rw [Finset.card_image_of_injective _ Fin.val_injective,List.toFinset_card_of_nodup nd] at count
  exact count.symm

theorem decode_injective_bounded {m n : Nat} (bm : m < 2^12) (bn : n < 2^12)
    (same : decode m = decode n) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases low : x < 12
  · let v : Point := ⟨x,by omega⟩
    have h : v ∈ decode m ↔ v ∈ decode n := by rw [same]
    apply Bool.eq_iff_iff.mpr
    simpa only [decode,Finset.mem_filter,Finset.mem_univ,true_and,v] using h
  · have high := Nat.le_of_not_gt low
    have bd : 2^12 ≤ 2^x := Nat.pow_le_pow_right Nat.zero_lt_two high
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bm bd)).trans
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bn bd)).symm

/-- Finset induction produces a duplicate-free list of masks and preserves the
sum of pair losses exactly, independently of the order of construction. -/
theorem present (S : Family) (hole : ∀ a ∈ S, (12 : Point) ∉ a) :
    ∃ rows, decoded rows = S ∧ rows.Nodup ∧ (∀ m ∈ rows, m < 2^12) ∧
      loss rows = ∑ a ∈ S, E19PairBudget.cost a := by
  classical
  revert hole
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨[],by simp [decoded],by simp,by simp,by simp [loss]⟩
  | @insert a S fresh ih =>
    intro hole
    have clear : (12 : Point) ∉ a := hole a (Finset.mem_insert_self _ _)
    obtain ⟨rows,rep,nd,bounded,spent⟩ := ih
      (fun b hb => hole b (Finset.mem_insert_of_mem hb))
    let m := encode a
    have bitBound : m < 2^12 := encode_bound a
    have row : decode m = a := decode_encode a clear
    have absent : m ∉ rows := by
      intro hm
      have mem := decoded_member hm
      rw [rep,row] at mem
      exact fresh mem
    refine ⟨m::rows,?_,List.nodup_cons.mpr ⟨absent,nd⟩,?_,?_⟩
    · calc
        decoded (m::rows) = insert (decode m) (decoded rows) := by simp [decoded]
        _ = insert a S := by rw [row,rep]
    · intro x hx
      rcases List.mem_cons.mp hx with eq | old
      · rw [eq]; exact bitBound
      · exact bounded _ old
    · rw [Finset.sum_insert fresh]
      change (points m).length * ((points m).length - 1) / 2 - 1 + loss rows =
        E19PairBudget.cost a + _
      rw [points_card bitBound,row,spent,E19PairBudget.cost,Nat.choose_two_right]

/-- The physical incidence and counting hypotheses imply all fields of the
unordered census geometry. -/
theorem geometry (L : Family) (hole : ∀ a ∈ large L, (12 : Point) ∉ a)
    (upper : ∀ a ∈ large L, a.card ≤ 5)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (many : 55 ≤ L.card) :
    ∃ rows, large L = decoded rows ∧ E19CensusOrder.Geometry rows := by
  obtain ⟨rows,rep,nd,bd,spent⟩ := present (large L) hole
  have member (m) (hm : m ∈ rows) : decode m ∈ large L := rep ▸ decoded_member hm
  refine ⟨rows,rep.symm,nd,bd,?_,?_,?_⟩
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
    exact E19PairBudget.budget_23 L minimum linear pairs many

/-- In the fixed-hole chart only the finite geometric coverage and finite
palette coverage remain; the input contains no numerical encoding hypotheses. -/
theorem color_of_classified_geometry (L : Family) (hole : ∀ a ∈ large L, (12 : Point) ∉ a)
    (upper : ∀ a ∈ large L, a.card ≤ 5) (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (many : 55 ≤ L.card) (support : ((large L).biUnion id).card = 12)
    (critical : ¬ ∃ c : (large L) → Fin 5, ∀ A B : (large L), A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B)
    (classify : ∀ rows, E19CensusOrder.Geometry rows → E19PaletteTransport.Classified rows) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨rows,rep,geo⟩ := geometry L hole upper minimum linear pairs many
  exact E19PhysicalPalette.color_critical_of_classified rep geo.bounded support critical
    minimum linear (classify rows geo)

theorem color_from_census (L : Family) (hole : ∀ a ∈ large L, (12 : Point) ∉ a)
    (upper : ∀ a ∈ large L, a.card ≤ 5) (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (many : 55 ≤ L.card) (support : ((large L).biUnion id).card = 12)
    (critical : ¬ ∃ c : (large L) → Fin 5, ∀ A B : (large L), A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B)
    (catalog : Nat → List (List Nat))
    (geometries : ∀ rows, E19CensusOrder.Geometry rows →
      ∃ model ∈ catalog rows.length, E19Unordered.Equivalent 12 rows model)
    (palettes : ∀ k ≤ 11, E19PaletteJoin.CoveredList (catalog k)) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨rows,rep,geo⟩ := geometry L hole upper minimum linear pairs many
  obtain ⟨ordered,p,legal⟩ := E19CensusOrder.arrange geo
  have short : rows.length ≤ 11 := by
    rw [p.length_eq]
    exact E19CensusBound.length_le_eleven legal
  exact E19PhysicalPalette.color_critical_from_catalog rep geo.bounded support critical minimum linear
    (palettes rows.length short) (geometries rows geo)

end E19PhysicalCensus
#print axioms E19PhysicalCensus.encode_bound
#print axioms E19PhysicalCensus.read_bit
#print axioms E19PhysicalCensus.decode_encode
#print axioms E19PhysicalCensus.points_card
#print axioms E19PhysicalCensus.decode_injective_bounded
#print axioms E19PhysicalCensus.present
#print axioms E19PhysicalCensus.geometry
#print axioms E19PhysicalCensus.color_from_census
#print axioms E19PhysicalCensus.color_of_classified_geometry

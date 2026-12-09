import SixSupport12Model
import E19ColorTransport
import E19PairBudget
import E19SmallCore

/-! A direct coloring of the six-line support-twelve case. The carrier has
thirteen points. Each block, including every residual double, receives one
of twelve colors. -/
namespace E19Twelve
open E19Certificate
open scoped BigOperators

private def table : List (Nat × Fin 12) := [(31,0), (66,8), (68,5), (72,2), (80,11), (130,4), (132,7), (136,5), (144,9), (225,1), (257,6), (260,1), (264,3), (272,4), (290,2), (320,9), (384,10), (513,8), (514,10), (520,9), (528,6), (548,3), (576,7), (640,2), (768,0), (1025,3), (1026,9), (1028,2), (1040,10), (1064,4), (1088,6), (1152,8), (1280,7), (1536,5), (2049,2), (2050,11), (2052,4), (2056,7), (2096,5), (2112,3), (2176,6), (2304,8), (2560,1), (3072,0), (4097,11), (4098,7), (4100,6), (4104,8), (4112,2), (4128,0), (4160,10), (4224,3), (4352,5), (4608,4), (5120,1), (6144,9)]

private def entry : Fin 56 → Nat × Fin 12 := fun i => table[i.val]'(by simpa [table] using i.isLt)
private def canonSix : Family := Finset.univ.image fun r : Fin 6 => decode (standardPencilMask r)
private def tableRows : Finset (Nat × Fin 12) := Finset.univ.image entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem big_indices : ∀ r : Fin 6, ∃ i : Fin 56,
    (entry i).1 = standardPencilMask r := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem double_indices : ∀ i j : Point, i < j →
    (∀ r : Fin 6, ¬ ({i,j} : Block) ⊆ decode (standardPencilMask r)) →
    ∃ k : Fin 56, decode (entry k).1 = ({i,j} : Block) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem safe_indices : ∀ i j : Fin 56, (entry i).2 = (entry j).2 →
    (entry i).1 ≠ (entry j).1 → Disjoint (decode (entry i).1) (decode (entry j).1) := by decide +kernel

private theorem table_covers : ∀ b ∈ completion canonSix, ∃ t ∈ tableRows, decode t.1 = b := by
  apply cover_completion
  · intro b hb
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨i,hi⟩ := big_indices r
    exact ⟨entry i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩, congrArg decode hi⟩
  · intro i j ij free
    obtain ⟨k,hk⟩ := double_indices i j ij (fun r =>
      free _ (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩))
    exact ⟨entry k,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,hk⟩

private theorem table_proper : ∀ t ∈ tableRows, ∀ u ∈ tableRows, t.2 = u.2 → t.1 ≠ u.1 →
    Disjoint (decode t.1) (decode u.1) := by
  intro t ht u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
  exact safe_indices i j

/-- Color every block of any finite linear space of the indicated shape. -/
theorem six_twelve_colors (L : Family)
    (minimum : ∀ b ∈ L, 2 ≤ b.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (six : (large L).card = 6)
    (clique : ∀ a ∈ large L, ∀ b ∈ large L, a ≠ b → (a ∩ b).Nonempty)
    (sizes : ∀ a ∈ large L, 3 ≤ a.card ∧ a.card ≤ 5)
    (support : ((large L).biUnion id).card = 12)
    (incidence : (∑ b ∈ large L, b.card) ≤ 21) :
    ∃ color : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → color A ≠ color B := by
  classical
  have lin : ∀ a ∈ large L, ∀ b ∈ large L, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => linear a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  obtain ⟨row,e,hrows,layout⟩ := six_to_masks (large L) six lin clique sizes support incidence
  have roweq (r : Fin 6) : (row r).map e.symm.toEmbedding = decode (standardPencilMask r) := by
    ext u
    have left : u ∈ (row r).map e.symm.toEmbedding ↔ e u ∈ row r := by
      constructor
      · intro m
        obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp m
        change e.symm a = u at eq
        simpa only [← eq,Equiv.apply_symm_apply] using ha
      · intro m
        exact Finset.mem_map.mpr ⟨e u,m,e.symm_apply_apply u⟩
    rw [left]
    change e u ∈ row r ↔ u ∈ Finset.univ.filter _
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq] using
      (show decide (e u ∈ row r) = true ↔ (standardPencilMask r).testBit u.val = true by rw [layout])
  apply color_of_table e.symm.toEmbedding (S := canonSix) _ minimum linear tableRows table_covers table_proper
  rw [hrows]
  ext a
  constructor
  · intro ha
    obtain ⟨b,inRows,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp inRows
    exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,(roweq r).symm⟩
  · intro ha
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨row r,Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩,roweq r⟩

/-- The six-large-block case of the registered twelve-support target, with its
original obstruction to a five-coloring on the large blocks. -/
theorem registered_six_twelve (L : Family)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Point, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (blocks : 55 ≤ L.card) (maxsize : ∀ b ∈ L, b.card ≤ 5)
    (six : (large L).card = 6) (support : ((large L).biUnion id).card = 12)
    (hard : ¬ ∃ c : large L → Fin 5, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨T,sub,count,clique⟩ := E19SmallCore.six_meeting_blocks (large L) (Or.inl six) hard
  have same := Finset.eq_of_subset_of_card_le sub (le_of_eq (six.trans count.symm))
  subst T
  have sizes (a) (ha : a ∈ large L) : 3 ≤ a.card ∧ a.card ≤ 5 :=
    ⟨(Finset.mem_filter.mp ha).2,maxsize a (Finset.mem_filter.mp ha).1⟩
  have budget := E19PairBudget.budget_23 L minimum linear cover blocks
  exact six_twelve_colors L minimum linear six clique sizes support
    (E19PairBudget.six_size_sum (large L) sizes six budget)

#print axioms six_twelve_colors
#print axioms registered_six_twelve
end E19Twelve

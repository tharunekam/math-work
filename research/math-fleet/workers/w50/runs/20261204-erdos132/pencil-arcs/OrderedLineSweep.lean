import FiniteSweepBudget

namespace Erdos132.OrderedLineSweep
open Finset
open scoped Classical

def present {m : ℕ} (b : Fin m→ℝ) (i : ℕ) (j : Fin m) : Prop :=
  if j.val<i then 0<b j else b j<0

/-- Sort the events by crossing slope, breaking ties arbitrarily. The
weights b are nonzero. A separated point with a strict crossing is
entirely before or after the pivot regardless of tie handling. -/
theorem sorted_bound {m k : ℕ} (a b : Fin m→ℝ) (order : Monotone a)
    (nz : ∀j,b j≠0) (Y : Finset (Fin m))
    (start : ((univ : Finset (Fin m)).filter (fun j=>b j<0)).card≤k)
    (marked : ∀i∈Y,∃w : ℝ, m-k≤
      ((univ : Finset (Fin m)).filter (fun j=>0<w*((a j-a i)*b j))).card) :
    Y.card≤2*k := by
  classical
  let row (i : ℕ) := (univ : Finset (Fin m)).filter (present b i)
  let count (i : ℕ) := (row i).card
  let E := Y.image Fin.val
  have valid : E⊆range m := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr j.isLt
  have init : count 0≤k := by simpa [count,row,present] using start
  have last : m-k≤count m := by
    have comp : row m=univ\((univ : Finset (Fin m)).filter (fun j=>b j<0)) := by
      ext j
      have sign : 0<b j ↔ ¬b j<0 := ⟨fun hp=>not_lt_of_ge hp.le,fun hn=>lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (nz j))⟩
      simp [row,present,j.isLt,sign]
    have cap := start
    change m-k≤(row m).card
    rw [comp,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have inc (i : ℕ) (hi : i<m) : count (i+1)≤count i+1 := by
    have sub : row (i+1)⊆insert (⟨i,hi⟩ : Fin m) (row i) := by
      intro j hj
      by_cases eq : j.val=i
      · exact mem_insert.mpr (Or.inl (Fin.ext eq))
      · have iff : j.val<i+1 ↔ j.val<i := by omega
        apply mem_insert_of_mem
        simpa only [row,mem_filter,present,iff] using hj
    exact (card_le_card sub).trans (card_insert_le _ _)
  have fringe (i : ℕ) (hi : i∈E) :
      count (i+1)≤k ∨ m-k≤count i ∨ count (i+1)≤count i := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨w,large⟩ := marked y hy
    let G := (univ : Finset (Fin m)).filter (fun j=>0<w*((a j-a y)*b j))
    have relation (j : Fin m) (gj : j∈G) :
        (present b y.val j ↔ w<0) ∧ (present b (y.val+1) j ↔ w<0) := by
      have h := (mem_filter.mp gj).2
      have ne : j≠y := by intro e; simp [e] at h
      rcases lt_or_gt_of_ne ne with lt|gt
      · have le := order (le_of_lt lt)
        have before : j.val<y.val := lt
        have after : j.val<y.val+1 := by omega
        have sign : 0<b j ↔ w<0 := by
          rcases lt_trichotomy (b j) 0 with neg|z|pos
          · have s := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le) (le_of_lt neg)
            constructor
            · exact fun p=>(neg.not_gt p).elim
            · exact fun p=>(not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg p.le s) h).elim
          · exact False.elim (nz j z)
          · have s := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) pos.le
            refine ⟨fun _=>?_,fun _=>pos⟩
            by_contra! nope
            exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos nope s)) h
        simpa only [present,if_pos before,if_pos after] using And.intro sign sign
      · have le := order (le_of_lt gt)
        have before : ¬j.val<y.val := by exact not_lt_of_ge (le_of_lt gt)
        have after : ¬j.val<y.val+1 := by change y.val<j.val at gt; omega
        have sign : b j<0 ↔ w<0 := by
          rcases lt_trichotomy (b j) 0 with neg|z|pos
          · have s := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le) neg.le
            refine ⟨fun _=>?_,fun _=>neg⟩
            by_contra! nope
            exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos nope s)) h
          · exact False.elim (nz j z)
          · have s := mul_nonneg (sub_nonneg.mpr le) pos.le
            constructor
            · exact fun p=>(pos.not_gt p).elim
            · exact fun p=>(not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg p.le s) h).elim
        simpa only [present,if_neg before,if_neg after] using And.intro sign sign
    by_cases direction : w<0
    · right; left
      have sub : G⊆row y.val := fun j hj=>mem_filter.mpr ⟨mem_univ _,(relation j hj).1.mpr direction⟩
      exact large.trans (card_le_card sub)
    · left
      have sub : row (y.val+1)⊆univ\G := by
        intro j hj
        exact mem_sdiff.mpr ⟨mem_univ _,fun inG=>direction ((relation j inG).2.mp (mem_filter.mp hj).2)⟩
      have cap := card_le_card sub
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at cap
      change m-k≤G.card at large
      change (row (y.val+1)).card≤k
      omega
  have res := Erdos132.FiniteSweepBudget.extreme_steps m k count E valid init last inc fringe
  simpa only [E,card_image_of_injective _ Fin.val_injective] using res

end Erdos132.OrderedLineSweep
#print axioms Erdos132.OrderedLineSweep.sorted_bound

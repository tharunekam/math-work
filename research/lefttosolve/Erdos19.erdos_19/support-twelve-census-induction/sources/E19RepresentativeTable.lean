import E19GeometricExtension
import Init.Data.List.Find

namespace E19RepresentativeTable
open E19MaskKey E19Select E19GeometricExtension

/-- Choose the first point with the requested nonempty incidence pattern.
The point immediately beyond the old support represents an empty pattern. -/
def site (rows : List Nat) (width k : Nat) : Nat :=
  if k = 0 then width else
    ((List.range width).find? (fun x => key x rows == k)).getD width

def owners (rows : List Nat) (width : Nat) : List Nat :=
  (List.range width).filter fun x => decide (key x rows ≠ 0 ∧ x = site rows width (key x rows))

def table (rows : List Nat) (width : Nat) : List Site :=
  (owners rows width).map fun x => (key x rows, x)

theorem nonempty (rows : List Nat) (x : Nat) :
    key x rows ≠ 0 ↔ ∃ i, old rows i x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro absent
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [bit_key]
    simp only [Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr (fun hi => absent ⟨i,hi⟩)
  · rintro ⟨i,hi⟩ h
    have bit : (key x rows).testBit i = true := (bit_key rows i x).trans hi
    simp [h] at bit

private theorem outside (rows : List Nat) (width x : Nat)
    (bounded : ∀ m ∈ rows, m < 2^width) (high : width ≤ x) : key x rows = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bit_key]
  cases eq : rows[i]? with
  | none => simp [entry,eq]
  | some m =>
    have small := Nat.lt_of_lt_of_le (bounded m (List.mem_of_getElem? eq))
      (Nat.pow_le_pow_right Nat.zero_lt_two high)
    simp [entry,eq,Nat.testBit_lt_two_pow small]

private theorem found (rows : List Nat) (width x : Nat) (bounded : ∀ m ∈ rows, m < 2^width)
    (nz : key x rows ≠ 0) :
    ∃ y, y < width ∧ key y rows = key x rows ∧ site rows width (key x rows) = y := by
  have low : x < width := Nat.lt_of_not_ge (fun high => nz (outside rows width x bounded high))
  cases result : (List.range width).find? (fun y => key y rows == key x rows) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp result x (List.mem_range.mpr low)) (by simp))
  | some y =>
    exact ⟨y,List.mem_range.mp (List.mem_of_find?_eq_some result),
      beq_iff_eq.mp (List.find?_some (p := fun z => key z rows == key x rows) result),by simp [site,nz,result]⟩

theorem site_key (rows : List Nat) (width : Nat) (bounded : ∀ m ∈ rows, m < 2^width)
    (x : Nat) : key (site rows width (key x rows)) rows = key x rows := by
  by_cases hz : key x rows = 0
  · simpa [site,hz] using outside rows width width bounded (Nat.le_refl _)
  · obtain ⟨y,_,hy,eq⟩ := found rows width x bounded hz
    exact (congrArg (fun t => key t rows) eq).trans hy

theorem listed (rows : List Nat) (width : Nat) (bounded : ∀ m ∈ rows, m < 2^width)
    (x : Nat) (used : ∃ i, old rows i x) :
    (key x rows,site rows width (key x rows)) ∈ table rows width := by
  have nz := (nonempty rows x).mpr used
  obtain ⟨y,low,hy,eq⟩ := found rows width x bounded nz
  apply List.mem_map.mpr
  refine ⟨y,List.mem_filter.mpr ⟨List.mem_range.mpr low,?_⟩,?_⟩
  · exact decide_eq_true ⟨fun z => nz (hy.symm.trans z),by rw [hy,eq]⟩
  · simp [hy,eq]

theorem table_entry (rows : List Nat) (width : Nat) (a : Site) (h : a ∈ table rows width) :
    a.1 = key a.2 rows ∧ a.2 = site rows width a.1 ∧ ∃ i, a.1.testBit i = true := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have cond := of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨i,hi⟩ := (nonempty rows x).mp cond.1
  exact ⟨rfl,cond.2,i,(bit_key rows i x).trans hi⟩

theorem separate (rows : List Nat) (width : Nat) :
    (table rows width).Pairwise (fun a b => a.1 ≠ b.1) := by
  apply List.pairwise_map.mpr
  have nd : (owners rows width).Nodup := List.nodup_range.sublist List.filter_sublist
  apply nd.imp_of_mem
  intro x y hx hy distinct same
  have hx' := (of_decide_eq_true (List.mem_filter.mp hx).2).2
  have hy' := (of_decide_eq_true (List.mem_filter.mp hy).2).2
  exact distinct (hx'.trans ((congrArg (site rows width) same).trans hy'.symm))

end E19RepresentativeTable
#print axioms E19RepresentativeTable.site_key
#print axioms E19RepresentativeTable.listed
#print axioms E19RepresentativeTable.table_entry
#print axioms E19RepresentativeTable.separate

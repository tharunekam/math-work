import E19MaskKey
import Init.Data.List.Sort.Lemmas

namespace E19Transpose
open E19MaskKey

def transpose (height : Nat) (columns : List Nat) : List Nat :=
  (List.range height).map fun row => key row columns

theorem key_bound (bit : Nat) (xs : List Nat) : key bit xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [key]
  | cons x xs ih =>
    simp only [key,List.length_cons,Nat.pow_succ]
    cases x.testBit bit <;> simp <;> omega

private theorem roundtrip (cols : List Nat) (h v : Nat) (hv : v < cols.length)
    (bounded : ∀ c ∈ cols, c < 2 ^ h) : key v (transpose h cols) = cols[v] := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bit_key]
  by_cases hi : i < h
  · have hrow : i < (transpose h cols).length := by simpa [transpose] using hi
    rw [entry,List.getElem?_eq_getElem hrow]
    simp only [Option.map_some,Option.getD_some,transpose,List.getElem_map,List.getElem_range,bit_key]
    simp [entry,List.getElem?_eq_getElem hv]
  · have none : (transpose h cols)[i]? = none :=
      List.getElem?_eq_none (by simpa [transpose] using Nat.le_of_not_gt hi)
    have lt : cols[v] < 2 ^ i := Nat.lt_of_lt_of_le (bounded _ (List.getElem_mem hv))
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt hi))
    simp [entry,none,Nat.testBit_lt_two_pow lt]

private theorem covered (xs : List Nat) (w : Nat) (small : ∀ m ∈ xs, m < 2 ^ w)
    (i v : Nat) (h : entry xs i v = true) : v ∈ List.range w := by
  apply List.mem_range.mpr
  apply Nat.lt_of_not_ge
  intro hi
  cases eq : xs[i]? with
  | none => simp [entry,eq] at h
  | some m =>
    have lt := Nat.lt_of_lt_of_le (small m (List.mem_of_getElem? eq))
      (Nat.pow_le_pow_right Nat.zero_lt_two hi)
    simp [entry,eq,Nat.testBit_lt_two_pow lt] at h

/-- The census sorts the packed incidence columns after ordering the lines.
Reading them back as row masks gives an isomorphic family for every ordering
of the columns. Unoccupied positions outside the working width stay fixed. -/
theorem reconstruct (ms : List Nat) (w : Nat) (small : ∀ m ∈ ms, m < 2 ^ w)
    (columns : List Nat) (order : ((List.range w).map (fun v => key v ms)).Perm columns) :
    ∃ f g : Nat → Nat, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      (∀ i x, entry ms i x = true ↔ entry (transpose ms.length columns) i (f x) = true) ∧
      (∀ x, w ≤ x → f x = x) := by
  have len : columns.length = w := by simpa using order.length_eq.symm
  have bound (c) (hc : c ∈ columns) : c < 2 ^ ms.length := by
    obtain ⟨v,_,eq⟩ := List.mem_map.mp (order.mem_iff.mpr hc)
    exact eq ▸ key_bound v ms
  have rep : (List.range w).map (fun v => key v (transpose ms.length columns)) = columns := by
    apply List.ext_getElem
    · simp [len]
    · intro i hi hj
      simpa using roundtrip columns ms.length i hj bound
  have rowBound (m) (hm : m ∈ transpose ms.length columns) : m < 2 ^ w := by
    obtain ⟨i,_,eq⟩ := List.mem_map.mp hm
    simpa [←eq,←len] using key_bound i columns
  obtain ⟨f,g,gf,fg,inc,fix⟩ := equal_key_multiset ms (transpose ms.length columns)
    (List.range w) (List.range w) List.nodup_range List.nodup_range
    (covered ms w small) (covered _ w rowBound) (by rw [rep]; exact order)
  exact ⟨f,g,gf,fg,inc,fun x hx => fix x (by simpa using hx) (by simpa using hx)⟩

end E19Transpose
#print axioms E19Transpose.key_bound
#print axioms E19Transpose.reconstruct

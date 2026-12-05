import W69Compact

/-! # Certifying a bounded Sidon prefix by sorting its positive differences -/

namespace W69Witness

private def gap (p : ℕ × ℕ) : ℕ := p.2 - p.1

private def increasingFrom (prev : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: xs => decide (prev < gap x) && increasingFrom (gap x) xs

private theorem above {xs : List (ℕ × ℕ)} {prev : ℕ}
    (h : increasingFrom prev xs = true) {p : ℕ × ℕ} (hp : p ∈ xs) :
    prev < gap p := by
  induction xs generalizing prev with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [increasingFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hp with rfl | htail
    · exact h.1
    · exact h.1.trans (ih h.2 htail)

private theorem unique {xs : List (ℕ × ℕ)} {prev : ℕ}
    (h : increasingFrom prev xs = true) {u v : ℕ × ℕ} (hu : u ∈ xs) (hv : v ∈ xs)
    (he : gap u = gap v) : u = v := by
  induction xs generalizing prev with
  | nil => simp at hu
  | cons x xs ih =>
    simp only [increasingFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · rcases List.mem_cons.mp hv with rfl | hv
      · rfl
      · exact ((above h.2 hv).ne he).elim
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact ((above h.2 hu).ne he.symm).elim
      · exact ih h.2 hu hv

private def sortedPairs (marks : List ℕ) : List (ℕ × ℕ) :=
  (marks.flatMap fun a =>
    ((marks.filter (fun b => decide (a < b))).map fun b => (a, b))).mergeSort
      (fun p q => decide (gap p ≤ gap q))

private theorem mem_sorted {marks : List ℕ} {a b : ℕ}
    (ha : a ∈ marks) (hb : b ∈ marks) (hab : a < b) : (a, b) ∈ sortedPairs marks := by
  apply List.mem_mergeSort.mpr
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, List.mem_map.mpr ⟨b, ?_, rfl⟩⟩
  simp [hb, hab]

/-- Enumerate the positive gaps, sort them, and compare only neighbors. -/
def checkGaps (marks : List ℕ) : Bool := increasingFrom 0 (sortedPairs marks)

/-- Passing the gap test implies the exact four-point Sidon conclusion. -/
theorem sidon_of_checkGaps (marks : List ℕ) (h : checkGaps marks = true) :
    IsSidon {n : ℕ | n ∈ marks} := by
  intro x hx y hy s hs t ht hsum
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · have hts : t < s := by omega
    have ge : gap (x, y) = gap (t, s) := by dsimp [gap]; omega
    have e := unique h (mem_sorted hx hy hxy) (mem_sorted ht hs hts) ge
    exact Or.inr ⟨congrArg Prod.fst e, (congrArg Prod.snd e).symm⟩
  · exact Or.inl ⟨hxy, by omega⟩
  · have hst : s < t := by omega
    have ge : gap (y, x) = gap (s, t) := by dsimp [gap]; omega
    have e := unique h (mem_sorted hy hx hyx) (mem_sorted hs ht hst) ge
    exact Or.inr ⟨congrArg Prod.snd e, (congrArg Prod.fst e).symm⟩

/-- Convert a successful finite computation to the compactness theorem's predicate. -/
theorem prefix_of_checkGaps (r c : ℕ → ℕ) (H : ℕ)
    (p : Fin (r H + 1) → Fin (c H + 1))
    (inc : ∀ i j, i < j → (p i).val < (p j).val)
    (caps : ∀ (k : Fin (H + 1)) i, i.val = r k.val → (p i).val ≤ c k.val)
    (checked : checkGaps (List.ofFn fun i => (p i).val) = true) :
    W69Compact.Prefix r c H := by
  refine ⟨p, inc, ?_, caps⟩
  intro i j s t hsum
  have mem (z) : (p z).val ∈ List.ofFn (fun i => (p i).val) :=
    List.mem_ofFn.mpr ⟨z, rfl⟩
  exact sidon_of_checkGaps _ checked _ (mem i) _ (mem j) _ (mem s) _ (mem t) hsum

end W69Witness

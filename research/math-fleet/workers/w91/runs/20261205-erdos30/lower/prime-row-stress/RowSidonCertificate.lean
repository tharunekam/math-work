import SortedSidonCertificate
import Mathlib.Tactic

/-! Trusted word-parallel checks for Sidon rulers and their translated sublists. -/

namespace W91.RowSidonCertificate

/-- Each shift builds the entire row of sums with the newly inserted mark. -/
def rows (marks sums : ℕ) : List ℕ → Bool
  | [] => true
  | a :: rest =>
    let marks' := marks ||| (1 <<< a)
    let row := marks' <<< a
    decide (sums &&& row = 0) && rows marks' (sums ||| row) rest

private theorem aux (xs : List ℕ) :
    ∀ (marks sums : ℕ) (A : Set ℕ),
      (∀ u ∈ A, marks.testBit u = true) →
      (∀ u ∈ A, ∀ v ∈ A, sums.testBit (u+v) = true) →
      IsSidon A → rows marks sums xs = true → IsSidon (A ∪ (xs.toFinset : Set ℕ)) := by
  induction xs with
  | nil =>
    intro marks sums A hm hs hA hcheck
    simpa using hA
  | cons a xs ih =>
    intro marks sums A hm hs hA hcheck
    let marks' := marks ||| (1 <<< a)
    let row := marks' <<< a
    let A' : Set ℕ := A ∪ {a}
    change (decide (sums &&& row = 0) && rows marks' (sums ||| row) xs) = true at hcheck
    obtain ⟨hzero', htail⟩ := Bool.and_eq_true_iff.mp hcheck
    have hzero : sums &&& row = 0 := of_decide_eq_true hzero'
    have newMarks (u : ℕ) (hu : u ∈ A') : marks'.testBit u = true := by
      rcases hu with hu | hu
      · simp [marks', hm u hu]
      · have e : u = a := hu
        subst u
        simp [marks', Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    have rowBit (u : ℕ) (hu : u ∈ A') : row.testBit (a+u) = true := by
      have hle : a+u ≥ a := by omega
      have hsub : a+u-a = u := by omega
      simp only [row, Nat.testBit_shiftLeft, hle, decide_true, Bool.true_and, hsub]
      exact newMarks u hu
    have apart (u : ℕ) (hu : u ∈ A') (v : ℕ) (hv : v ∈ A) (w : ℕ) (hw : w ∈ A) :
        a+u ≠ v+w := by
      intro he
      have h1 := rowBit u hu
      rw [he] at h1
      have h2 := congrArg (fun bits : ℕ => bits.testBit (v+w)) hzero
      simp [Nat.testBit_and, hs v hv w hw, h1] at h2
    have hnew : IsSidon A' := by
      apply (Set.IsSidon.insert hA).2
      right
      intro v hv w hw
      exact ⟨apart a (Or.inr rfl) v hv w hw, fun u hu => apart v (Or.inl hv) w hw u hu⟩
    have newSums (u : ℕ) (hu : u ∈ A') (v : ℕ) (hv : v ∈ A') :
        (sums ||| row).testBit (u+v) = true := by
      rw [Nat.testBit_or]
      rcases hu with hu | hu
      · rcases hv with hv | hv
        · simp [hs u hu v hv]
        · have e : v = a := hv
          subst v
          rw [Nat.add_comm u a, rowBit u (Or.inl hu), Bool.or_true]
      · have e : u = a := hu
        subst u
        rw [rowBit v hv, Bool.or_true]
    have h := ih marks' (sums ||| row) A' newMarks newSums hnew htail
    simpa only [A', Set.union_assoc, Set.singleton_union, List.toFinset_cons, Finset.coe_insert] using h

theorem sidon_of_rows {xs : List ℕ} (h : rows 0 0 xs = true) : IsSidon (xs.toFinset : Set ℕ) := by
  have h0 : IsSidon (∅ : Set ℕ) := by simp [IsSidon]
  simpa using aux xs 0 0 ∅ (by simp) (by simp) h0 h

/-- Translation preserves every ordered sum comparison and hence Sidonicity. -/
theorem sidon_of_translated_sublist {ys xs : List ℕ} (offset : ℕ)
    (h : IsSidon (ys.toFinset : Set ℕ))
    (hsub : (xs.map (· + offset)).Sublist ys) : IsSidon (xs.toFinset : Set ℕ) := by
  rw [Set.isSidon_iff_le] at h ⊢
  have mem (u : ℕ) (hu : u ∈ (xs.toFinset : Set ℕ)) : u+offset ∈ (ys.toFinset : Set ℕ) := by
    apply List.mem_toFinset.mpr
    apply hsub.subset
    exact List.mem_map.mpr ⟨u, List.mem_toFinset.mp hu, rfl⟩
  intro a ha b hb c hc d hd hl hr he
  obtain ⟨hac,hbd⟩ := h _ (mem _ ha) _ (mem _ hb) _ (mem _ hc) _ (mem _ hd)
    (by omega) (by omega) (by omega)
  exact ⟨Nat.add_right_cancel hac, Nat.add_right_cancel hbd⟩

theorem interval_of_sidon (xs : List ℕ) (N : ℕ) (hn : xs.Nodup)
    (hb : xs.all (fun a => decide (1 ≤ a ∧ a ≤ N)) = true)
    (hs : IsSidon (xs.toFinset : Set ℕ)) :
    xs.length ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard := by
  have sub : xs.toFinset ⊆ Finset.Icc 1 N := by
    intro a ha
    apply Finset.mem_Icc.mpr
    exact of_decide_eq_true ((List.all_eq_true.mp hb) a (by simpa using ha))
  rw [← List.toFinset_card_of_nodup hn]
  unfold Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, hs⟩)

end W91.RowSidonCertificate

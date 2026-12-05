import CyclicWindowLower

/-! Window averaging with two endpoint strips.  For a cyclic Sidon set, each
pair of offsets across the strips is occupied in at most one translate. -/

open scoped BigOperators

namespace W38.SingerWindows

/-- Trim either endpoint strip of a translated interval of length L+r.
Both remaining windows have length L, and the total overlap cost is at most r². -/
theorem cyclic_window_strip_lower {G : Type*} [AddCommGroup G] [Fintype G]
    [IsAddCyclic G] (S : Finset G) (hs : IsSidon (S : Set G))
    (L r : ℕ) (hr : r ≤ L) (hM : L + r ≤ Nat.card G) :
    S.card * (L + r) ≤
      Nat.card G * Finset.maxSidonSubsetCard (Finset.Icc 1 L) + r * r := by
  classical
  let v := Nat.card G
  have hpos : 0 < v := Nat.card_pos
  let : NeZero v := ⟨hpos.ne'⟩
  let e : ZMod v ≃+ G := zmodAddCyclicAddEquiv (G := G) inferInstance
  let V : ℕ → G := fun i => e (i : ZMod v)
  let x : G → ℕ → ℕ := fun t i => if t + V i ∈ S then 1 else 0
  let C : G → ℕ → ℕ := fun t l => ∑ i ∈ Finset.range l, x t i
  let H := Finset.maxSidonSubsetCard (Finset.Icc 1 L)

  have htranslate (t : G) : IsSidon {z : ZMod v | t + e z ∈ S} := by
    intro a ha c hc b hb d hd h
    have he : (t + e a) + (t + e b) = (t + e c) + (t + e d) := by
      calc
        _ = (t + t) + e (a + b) := by rw [map_add]; ac_rfl
        _ = (t + t) + e (c + d) := by rw [h]
        _ = _ := by rw [map_add]; ac_rfl
    rcases hs _ ha _ hc _ hb _ hd he with hp | hp
    · exact Or.inl ⟨e.injective (add_left_cancel hp.1), e.injective (add_left_cancel hp.2)⟩
    · exact Or.inr ⟨e.injective (add_left_cancel hp.1), e.injective (add_left_cancel hp.2)⟩

  have hwindow (t : G) : C t L ≤ H := by
    let A := (Finset.range L).filter (fun i => t + V i ∈ S)
    let B := A.image Nat.succ
    have hA : IsSidon (A : Set ℕ) := by
      apply Set.IsSidon.subset (W38.SingerBoundary.closed_period_isSidon (htranslate t))
      intro i hi
      obtain ⟨hir, hiS⟩ := Finset.mem_filter.mp (show i ∈ A from hi)
      have hiL := Finset.mem_range.mp hir
      refine ⟨?_, hiS⟩
      dsimp only [v]
      omega
    have hB : IsSidon (B : Set ℕ) := by
      intro a ha c hc b hb d hd h
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
      rcases hA a' ha' c' hc' b' hb' d' hd' (by omega) with hp | hp <;> omega
    have hsub : B ⊆ Finset.Icc 1 L := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have hjL := Finset.mem_range.mp (Finset.mem_filter.mp (show j ∈ A from hj)).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc
      C t L = A.card := (Finset.card_filter (fun i => t + V i ∈ S) (Finset.range L)).symm
      _ = B.card := (Finset.card_image_of_injective A Nat.succ_injective).symm
      _ ≤ H := by
        unfold H Finset.maxSidonSubsetCard
        exact Finset.le_sup (f := Finset.card)
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hB⟩)

  have hshift (t : G) (s i : ℕ) : x (t + V s) i = x t (s + i) := by
    have hadd : V (s + i) = V s + V i := by simp only [V, Nat.cast_add, map_add]
    simp only [x, hadd, add_assoc]
  have hsplit (t : G) (a b : ℕ) : C t (a + b) = C t a + C (t + V a) b := by
    dsimp only [C]
    rw [Finset.sum_range_add]
    simp_rw [hshift]

  have hcolumn (i : ℕ) : (∑ t : G, x t i) = S.card := by
    let B := S.image (fun s => s - V i)
    have hmem (t : G) : t ∈ B ↔ t + V i ∈ S := by
      constructor
      · intro ht
        obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp ht
        simpa using hs'
      · intro ht
        exact Finset.mem_image.mpr ⟨t + V i, ht, by simp⟩
    calc
      _ = ∑ t : G, if t ∈ B then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t ∈ B
        · simp only [x, if_pos ht, if_pos ((hmem t).mp ht)]
        · simp only [x, if_neg ht, if_neg (mt (hmem t).mpr ht)]
      _ = B.card :=
        (Finset.card_eq_sum_ite (s := B) (t := Finset.univ) (Finset.subset_univ _)).symm
      _ = S.card := by
        apply Finset.card_image_of_injective S
        intro a b h
        have heq : a - V i = b - V i := h
        simpa only [sub_add_cancel] using congrArg (fun z : G => z + V i) heq
  have htotal (l : ℕ) : (∑ t : G, C t l) = S.card * l := by
    dsimp only [C]
    rw [Finset.sum_comm]
    simp_rw [hcolumn]
    simp [Nat.mul_comm]

  have hpair (i j : ℕ) (hi : i < r) (hj : j < r) :
      (∑ t : G, x t i * x t (L + j)) ≤ 1 := by
    have hi' : i < v := by dsimp only [v]; omega
    have hj' : L + j < v := by dsimp only [v]; omega
    have hsep : V i ≠ V (L + j) := by
      intro he
      have he' : (i : ZMod v) = ((L + j : ℕ) : ZMod v) := e.injective he
      have hm := (ZMod.natCast_eq_natCast_iff' i (L + j) v).mp he'
      rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hm
      omega
    let B := Finset.univ.filter (fun t : G => t + V i ∈ S ∧ t + V (L + j) ∈ S)
    calc
      _ = ∑ t : G, if t + V i ∈ S ∧ t + V (L + j) ∈ S then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases h₁ : t + V i ∈ S <;> by_cases h₂ : t + V (L + j) ∈ S <;>
          simp [x, h₁, h₂]
      _ = B.card := (Finset.card_filter _ Finset.univ).symm
      _ ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro t ht u hu
        obtain ⟨hti, htj⟩ := (Finset.mem_filter.mp (show t ∈ B from ht)).2
        obtain ⟨hui, huj⟩ := (Finset.mem_filter.mp (show u ∈ B from hu)).2
        have he : (t + V i) + (u + V (L + j)) = (u + V i) + (t + V (L + j)) := by
          ac_rfl
        rcases hs _ hti _ hui _ huj _ htj he with hp | hp
        · exact add_right_cancel hp.1
        · exact (hsep (add_left_cancel hp.1)).elim

  have hproduct (t : G) : C t r * C (t + V L) r =
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, x t i * x t (L + j) := by
    dsimp only [C]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    simp_rw [hshift]
  have hcross : (∑ t : G, C t r * C (t + V L) r) ≤ r * r := by
    calc
      _ = ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, ∑ t : G, x t i * x t (L + j) := by
        simp_rw [hproduct]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ ≤ ∑ _i ∈ Finset.range r, ∑ _j ∈ Finset.range r, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact hpair i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      _ = r * r := by simp

  have htrim (t : G) : C t (L + r) ≤ H + C t r * C (t + V L) r := by
    by_cases hz : C t r = 0
    · have he := hsplit t r L
      rw [Nat.add_comm r L, hz, Nat.zero_add] at he
      rw [he, hz, Nat.zero_mul, Nat.add_zero]
      exact hwindow _
    · have hp : 1 ≤ C t r := by omega
      have hb : C (t + V L) r ≤ C t r * C (t + V L) r := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (C (t + V L) r) hp
      rw [hsplit t L r]
      exact Nat.add_le_add (hwindow t) hb

  calc
    S.card * (L + r) = ∑ t : G, C t (L + r) := (htotal _).symm
    _ ≤ ∑ t : G, (H + C t r * C (t + V L) r) := Finset.sum_le_sum (fun t _ => htrim t)
    _ = Nat.card G * H + ∑ t : G, C t r * C (t + V L) r := by
      rw [Finset.sum_add_distrib]
      simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.add_le_add_left hcross _

/-- The singleton endpoint strips give a one-collision bound. -/
theorem cyclic_window_surplus {G : Type*} [AddCommGroup G] [Fintype G]
    [IsAddCyclic G] (S : Finset G) (hs : IsSidon (S : Set G))
    (L : ℕ) (hL0 : 0 < L) (hLM : L < Nat.card G) :
    S.card * (L + 1) ≤ Nat.card G * Finset.maxSidonSubsetCard (Finset.Icc 1 L) + 1 := by
  simpa only [Nat.one_mul] using
    cyclic_window_strip_lower S hs L 1 (by omega) (by omega)

end W38.SingerWindows

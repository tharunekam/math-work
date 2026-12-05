import W390Packing

namespace W390Packing

theorem hamming_comm {n : ℕ} (r s : Finset (Fin n)) : hamming r s = hamming s r := by
  have ha : agreements r s = agreements s r := by
    ext x
    simp only [agreements, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_comm
  simp only [hamming, ha]

def Separated {N n t : ℕ} (rows : Fin N → Finset (Fin n)) (d : ℕ)
    (f : Fin t → Fin N) : Prop :=
  ∀ i j, i ≠ j → d ≤ hamming (rows (f i)) (rows (f j))

noncomputable def rowSamples {N n : ℕ} (rows : Fin N → Finset (Fin n)) (d t : ℕ) :
    Finset (Fin t → Fin N) := by
  classical
  exact Finset.univ.filter (Separated rows d)

def uncovered {N n : ℕ} (rows : Fin N → Finset (Fin n)) (d : ℕ) (C : Finset (Fin N)) :
    Finset (Fin N) :=
  Finset.univ.filter (fun a => ∀ b ∈ C, d ≤ hamming (rows a) (rows b))

theorem separated_cons {N n t d : ℕ} (rows : Fin N → Finset (Fin n)) (f : Fin t → Fin N)
    (a : Fin N) (hf : Separated rows d f) (ha : ∀ i, d ≤ hamming (rows a) (rows (f i))) :
    Separated rows d (Fin.cons a f) := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro h
      exact False.elim (h rfl)
    · intro _
      simpa using ha j
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro _
      simpa only [Fin.cons_succ, Fin.cons_zero, hamming_comm (rows (f i)) (rows a)] using ha i
    · intro h
      exact hf i j (fun hij => h (congrArg Fin.succ hij))

/-- At every prefix, all uncovered rows give distinct extensions of that prefix. -/
theorem row_count_succ {N n d t L : ℕ} (rows : Fin N → Finset (Fin n))
    (hun : ∀ C : Finset (Fin N), C.card ≤ t → L ≤ (uncovered rows d C).card) :
    (rowSamples rows d t).card * L ≤ (rowSamples rows d (t + 1)).card := by
  classical
  let G := rowSamples rows d (t + 1)
  let fiber := fun f : Fin t → Fin N => G.filter (fun g => Fin.tail g = f)
  have hnext (f : Fin t → Fin N) (hf : f ∈ rowSamples rows d t) : L ≤ (fiber f).card := by
    let C := Finset.univ.image f
    have hC : C.card ≤ t := by
      simpa only [C, Finset.card_univ, Fintype.card_fin] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin t))) (f := f))
    apply (hun C hC).trans
    apply Finset.card_le_card_of_injOn (s := uncovered rows d C) (t := fiber f)
      (fun a : Fin N => (Fin.cons a f : Fin (t + 1) → Fin N))
    · intro a ha
      have hfar := (Finset.mem_filter.mp ha).2
      have hsep := separated_cons rows f a (Finset.mem_filter.mp hf).2
        (fun i => hfar (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep⟩, by simp⟩
    · intro a _ b _ h
      simpa using congrFun h 0
  have hsum : G.card = ∑ f : Fin t → Fin N, (fiber f).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (t + 1) → Fin N => Fin.tail g)
      (fun _ _ => Finset.mem_univ _)
  calc
    (rowSamples rows d t).card * L = ∑ _f ∈ rowSamples rows d t, L := by simp
    _ ≤ ∑ f ∈ rowSamples rows d t, (fiber f).card := Finset.sum_le_sum hnext
    _ ≤ ∑ f : Fin t → Fin N, (fiber f).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := hsum.symm

/-- If fewer than `m` balls always leave at least `L` choices, at least `L^m`
ordered tuples consist of pairwise separated rows. -/
theorem row_sample_density {N n : ℕ} (rows : Fin N → Finset (Fin n)) (d m L : ℕ)
    (hun : ∀ C : Finset (Fin N), C.card < m → L ≤ (uncovered rows d C).card) :
    L ^ m ≤ (rowSamples rows d m).card := by
  induction m with
  | zero =>
    have h : rowSamples rows d 0 = Finset.univ := by
      ext f
      simp [rowSamples, Separated]
    simp [h]
  | succ m ih =>
    have hprev := ih (fun C hC => hun C (Nat.lt_trans hC (Nat.lt_succ_self m)))
    calc
      L ^ (m + 1) = L ^ m * L := pow_succ _ _
      _ ≤ (rowSamples rows d m).card * L := Nat.mul_le_mul_right _ hprev
      _ ≤ _ := row_count_succ rows (fun C hC => hun C (Nat.lt_succ_of_le hC))

/-- Ordered row/column witnesses. The second component separates the rows chosen
by the first component. -/
noncomputable def witnessPairs {N n : ℕ} (rows : Fin N → Finset (Fin n)) (d m q : ℕ) :
    Finset ((_f : Fin m → Fin N) × (Fin q → Fin n)) :=
  (rowSamples rows d m).sigma (fun f => separatingSamples (fun i => rows (f i)) q)

theorem joint_sample_density {N n : ℕ} (rows : Fin N → Finset (Fin n)) (d m q L K : ℕ)
    (hun : ∀ C : Finset (Fin N), C.card < m → L ≤ (uncovered rows d C).card)
    (hcol : K + m ^ 2 * (n - d) ^ q ≤ n ^ q) :
    L ^ m * K ≤ (witnessPairs rows d m q).card := by
  classical
  calc
    L ^ m * K ≤ (rowSamples rows d m).card * K :=
      Nat.mul_le_mul_right _ (row_sample_density rows d m L hun)
    _ = ∑ _f ∈ rowSamples rows d m, K := by simp
    _ ≤ ∑ f ∈ rowSamples rows d m, (separatingSamples (fun i => rows (f i)) q).card := by
      apply Finset.sum_le_sum
      intro f hf
      have hsep : Separated rows d f := (Finset.mem_filter.mp hf).2
      have hc := column_sample_density (fun i => rows (f i)) q d hsep
      omega
    _ = _ := by simp [witnessPairs]

end W390Packing

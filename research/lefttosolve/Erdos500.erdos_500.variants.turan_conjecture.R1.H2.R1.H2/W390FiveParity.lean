import W390AcceptedRestricted
import W390FaceLaw

/-! Every five-slot triple system has an even four-slot restriction. -/

noncomputable section

namespace W390FiveParity

open W251Sampling W251SlotProducts W251LocalEnergy

/-- Put the omitted vertex last; the first four positions are in increasing order. -/
private def order (j : Fin 5) : Fin 5 → Fin 5 :=
  ![![1, 2, 3, 4, 0], ![0, 2, 3, 4, 1], ![0, 1, 3, 4, 2],
    ![0, 1, 2, 4, 3], ![0, 1, 2, 3, 4]] j

private def backOrder (j : Fin 5) : Fin 5 → Fin 5 :=
  ![![4, 0, 1, 2, 3], ![0, 4, 1, 2, 3], ![0, 1, 4, 2, 3],
    ![0, 1, 2, 4, 3], ![0, 1, 2, 3, 4]] j

private def omission (j : Fin 5) : Equiv.Perm (Fin 5) where
  toFun := order j
  invFun := backOrder j
  left_inv := (by decide : ∀ i k : Fin 5, backOrder i (order i k) = k) j
  right_inv := (by decide : ∀ i k : Fin 5, order i (backOrder i k) = k) j

private def firstFour {V : Type*} (s : Fin 5 → V) (i : Fin 4) : V := s (i.castAdd 1)

private def selected {V : Type*} (s : Fin 5 → V) (j : Fin 5) : Fin 4 → V :=
  firstFour (s ∘ omission j)

/-- Each triple occurs twice among the five quartet sums, so at least one sum is even. -/
private theorem five_sums (a b c d e f g h i j : ℕ) :
    (g + h + i + j) % 2 = 0 ∨ (d + e + f + j) % 2 = 0 ∨
    (b + c + f + i) % 2 = 0 ∨ (a + c + e + h) % 2 = 0 ∨
    (a + b + d + g) % 2 = 0 := by
  omega

private theorem count_four {n : ℕ} (G : Finset (Finset (Fin n))) (t : Fin 4 → Fin n) :
    (W390Clone.pull t G).card = (W390FaceLaw.bit G (t 0) (t 1) (t 2) : ℕ) +
      W390FaceLaw.bit G (t 0) (t 1) (t 3) + W390FaceLaw.bit G (t 0) (t 2) (t 3) +
      W390FaceLaw.bit G (t 1) (t 2) (t 3) := by
  have h : (W390Clone.pull t G).hypergraphInduce Finset.univ = W390Clone.pull t G :=
    Finset.filter_eq_self.mpr (fun _ _ => Finset.subset_univ _)
  simpa only [h] using W390FaceLaw.pull_four_count G t

private theorem an_even {n : ℕ} (G : Finset (Finset (Fin n))) (s : Fin 5 → Fin n) :
    ∃ j : Fin 5, (W390Clone.pull (selected s j) G).card % 2 = 0 := by
  let a (i j k : Fin 5) : ℕ := W390FaceLaw.bit G (s i) (s j) (s k)
  have h := five_sums (a 0 1 2) (a 0 1 3) (a 0 1 4) (a 0 2 3) (a 0 2 4)
    (a 0 3 4) (a 1 2 3) (a 1 2 4) (a 1 3 4) (a 2 3 4)
  rcases h with h | h | h | h | h
  · refine ⟨0, ?_⟩
    rw [count_four]
    exact h
  · refine ⟨1, ?_⟩
    rw [count_four]
    exact h
  · refine ⟨2, ?_⟩
    rw [count_four]
    exact h
  · refine ⟨3, ?_⟩
    rw [count_four]
    exact h
  · refine ⟨4, ?_⟩
    rw [count_four]
    exact h

/-- A chosen deletion from five iid slots has the distribution of four iid draws. -/
private theorem average_selected {n : ℕ} (hn : 0 < n) (w : (Fin 4 → Fin n) → ℝ) (j : Fin 5) :
    extensionAverage 5 n (fun s => w (selected s j)) = extensionAverage 4 n w := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let lifted := fun s : Fin 5 → Fin n => w (firstFour s)
  have happ (x : Fin 4 → Fin n) (y : Fin 1 → Fin n) : firstFour (Fin.append x y) = x := by
    funext i
    fin_cases i <;> rfl
  calc
    _ = extensionAverage 5 n lifted :=
      congrArg (fun z : ℝ => z / (n : ℝ)^5) (W251Symmetry.sum_relabel lifted (omission j))
    _ = extensionAverage 4 n (fun x => extensionAverage 1 n
        (fun y => w (firstFour (Fin.append x y)))) := extensionAverage_append 4 1 n lifted
    _ = _ := by
      apply congrArg (extensionAverage 4 n)
      funext x
      simp_rw [happ]
      rw [extensionAverage_eq_mean, mean_const]

/-- A five-slot parity test, averaged without any assumption of distinct host labels.
Under tetrahedron-freeness, the even count is either zero or two. -/
theorem mean_even {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n))) :
    (1 / 5 : ℝ) ≤ extensionAverage 4 n
      (fun s => if (W390Clone.pull s G).card % 2 = 0 then (1 : ℝ) else 0) := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let w (s : Fin 4 → Fin n) : ℝ := if (W390Clone.pull s G).card % 2 = 0 then 1 else 0
  have point (s : Fin 5 → Fin n) : 1 ≤ ∑ j : Fin 5, w (selected s j) := by
    obtain ⟨j, hj⟩ := an_even G s
    calc
      1 = w (selected s j) := (if_pos hj).symm
      _ ≤ ∑ k : Fin 5, w (selected s k) := by
        apply Finset.single_le_sum (f := fun k => w (selected s k)) _ (Finset.mem_univ j)
        intro k _
        unfold w
        split <;> norm_num
  have hmean : extensionAverage 5 n (fun _ => (1 : ℝ)) ≤
      extensionAverage 5 n (fun s => ∑ j : Fin 5, w (selected s j)) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun s _ => point s)) (by positivity)
  have sum_eq : extensionAverage 5 n (fun s => ∑ j : Fin 5, w (selected s j)) =
      5 * extensionAverage 4 n w := by
    calc
      _ = ∑ j : Fin 5, extensionAverage 5 n (fun s => w (selected s j)) := by
        unfold extensionAverage
        rw [Finset.sum_comm, Finset.sum_div]
      _ = ∑ _j : Fin 5, extensionAverage 4 n w :=
        Finset.sum_congr rfl (fun j _ => average_selected hn w j)
      _ = _ := by simp [nsmul_eq_mul]
  have one : extensionAverage 5 n (fun _ => (1 : ℝ)) = 1 := by
    rw [extensionAverage_eq_mean, mean_const]
  rw [one, sum_eq] at hmean
  change (1 / 5 : ℝ) ≤ extensionAverage 4 n w
  linarith only [hmean]

end W390FiveParity

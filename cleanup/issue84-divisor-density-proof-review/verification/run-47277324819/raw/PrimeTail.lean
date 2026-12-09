import BandRemoval
import PrimeShell

/-! Finite mean estimates for the reciprocals of large prime divisors. -/

namespace A382837Density

open Finset A071324.Density A071324.PrimeShell

noncomputable def weightedMean (F : ℕ → Prop) (f : ℕ → ℝ) (N : ℕ) : ℝ := by
  classical
  exact (∑ n ∈ (Icc 1 N).filter F, f n) / (N : ℝ)

noncomputable def tailWindow (Z T n : ℕ) : ℝ :=
  ∑ p ∈ primesBetween Z T, if p ∣ n then (1 : ℝ) / p else 0

noncomputable def primeTail (Z n : ℕ) : ℝ := tailWindow Z n n

theorem primeTail_nonneg (Z n : ℕ) : 0 ≤ primeTail Z n := by
  unfold primeTail tailWindow
  apply sum_nonneg
  intro p _
  split <;> positivity

theorem weightedMean_add (F : ℕ → Prop) (f g : ℕ → ℝ) (N : ℕ) :
    weightedMean F (fun n => f n + g n) N = weightedMean F f N + weightedMean F g N := by
  classical
  simp only [weightedMean, sum_add_distrib, add_div]

theorem primeTail_eq_window {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) (Z : ℕ) :
    primeTail Z n = tailWindow Z N n := by
  unfold primeTail tailWindow
  apply sum_subset
  · intro p hp
    obtain ⟨hb, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hb).1, (mem_Ioc.mp hb).2.trans hnN⟩, hpr⟩
  · intro p hp hnot
    obtain ⟨hb, hpr⟩ := mem_filter.mp hp
    have hnp : n < p := by
      by_contra! h
      exact hnot (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hb).1, h⟩, hpr⟩)
    rw [if_neg (fun h => (not_le_of_gt hnp) (Nat.le_of_dvd hn h))]

theorem weightedMean_primeTail_eq_window (F : ℕ → Prop) (Z N : ℕ) :
    weightedMean F (primeTail Z) N = weightedMean F (tailWindow Z N) N := by
  classical
  unfold weightedMean
  congr 1
  apply sum_congr rfl
  intro n hn
  obtain ⟨hpos, hN⟩ := mem_Icc.mp (mem_filter.mp hn).1
  exact primeTail_eq_window hpos hN Z

theorem weightedMean_window (F : ℕ → Prop) (Z T N : ℕ) :
    weightedMean F (tailWindow Z T) N =
      ∑ p ∈ primesBetween Z T, ((1 : ℝ) / p) * freq (fun n => F n ∧ p ∣ n) N := by
  classical
  unfold weightedMean tailWindow
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  calc
    _ = (tally (fun n => F n ∧ p ∣ n) N : ℝ) * ((1 : ℝ)/p) / N := by
      apply congrArg (fun k : ℕ => (k : ℝ) * ((1 : ℝ)/p) / N)
      unfold tally
      apply congrArg Finset.card
      ext n
      simp only [mem_filter, and_assoc]
    _ = _ := by unfold freq; ring

theorem tailWindow_split {Z T N : ℕ} (hZT : Z ≤ T) (hTN : T ≤ N) (n : ℕ) :
    tailWindow Z N n = tailWindow Z T n + tailWindow T N n := by
  have he : primesBetween Z N = primesBetween Z T ∪ primesBetween T N := by
    ext p
    simp only [primesBetween, mem_filter, mem_union, mem_Ioc]
    by_cases hp : p ≤ T <;> grind
  have hd : Disjoint (primesBetween Z T) (primesBetween T N) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp h1).1).2) (mem_Ioc.mp (mem_filter.mp h2).1).1
  simp only [tailWindow, he, sum_union hd]

theorem tally_dvd (p N : ℕ) (hp : 0 < p) : tally (fun n => p ∣ n) N = N / p := by
  classical
  have he : (Icc 1 N).filter (fun n => p ∣ n) = (Icc 1 (N/p)).image (p * ·) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hnI, m, rfl⟩ := mem_filter.mp hn
      obtain ⟨hnpos,hN⟩ := mem_Icc.mp hnI
      have hmpos : 0 < m := by
        by_contra! h
        have : m = 0 := by omega
        simp [this] at hnpos
      have hbound : m ≤ N / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hN)
      exact mem_image.mpr ⟨m, mem_Icc.mpr ⟨hmpos,hbound⟩, rfl⟩
    · intro hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
      obtain ⟨hmpos,hmN⟩ := mem_Icc.mp hm
      have hbound : p*m ≤ N := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hmN
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hmpos,hbound⟩, dvd_mul_right p m⟩
  calc
    tally (fun n => p ∣ n) N = ((Icc 1 N).filter (fun n => p ∣ n)).card := by
      unfold tally
      apply congrArg Finset.card
      ext n
      simp only [mem_filter]
    _ = _ := by
      rw [he, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]
      simp [Nat.card_Icc]

theorem freq_dvd_le (p N : ℕ) (hp : 0 < p) (hN : 0 < N) :
    freq (fun n => p ∣ n) N ≤ (1 : ℝ) / p := by
  unfold freq
  rw [tally_dvd p N hp]
  apply (div_le_div_iff₀ (show 0 < (N : ℝ) by exact_mod_cast hN)
    (show 0 < (p : ℝ) by exact_mod_cast hp)).mpr
  rw [one_mul]
  exact_mod_cast Nat.div_mul_le_self N p

private theorem reciprocal_square_step (a : ℕ) (ha : 0 < a) :
    ((1 : ℝ) / (a+1 : ℕ)) * (1 / (a+1 : ℕ)) ≤ 1 / a - 1 / (a+1 : ℕ) := by
  have hr : 0 < (a : ℝ) := by exact_mod_cast ha
  have hs : 0 < ((a+1 : ℕ) : ℝ) := by positivity
  have hle : (1 : ℝ) / (a+1 : ℕ) ≤ 1 / a :=
    one_div_le_one_div_of_le hr (by exact_mod_cast Nat.le_succ a)
  calc
    _ ≤ (1 / (a : ℝ)) * (1 / (a+1 : ℕ)) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = _ := by push_cast; field_simp; ring

private theorem sum_reciprocal_squares_Ioc (Z : ℕ) (hZ : 0 < Z) (k : ℕ) :
    ∑ p ∈ Ioc Z (Z+k), ((1 : ℝ) / p) * (1/p) ≤ 1/(Z : ℝ) - 1/(Z+k : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : Ioc Z (Z+(k+1)) = insert (Z+k+1) (Ioc Z (Z+k)) := by
      ext n
      simp only [mem_Ioc, mem_insert]
      omega
    have hnot : Z+k+1 ∉ Ioc Z (Z+k) := by simp
    rw [he, sum_insert hnot]
    have h := reciprocal_square_step (Z+k) (by omega)
    change _ ≤ 1/(Z : ℝ) - 1/(Z+k+1 : ℕ)
    linarith

theorem prime_reciprocal_squares_le (Z T : ℕ) (hZ : 0 < Z) :
    ∑ p ∈ primesBetween Z T, ((1 : ℝ)/p) * (1/p) ≤ 1/(Z : ℝ) := by
  by_cases hZT : Z ≤ T
  · have h := sum_reciprocal_squares_Ioc Z hZ (T-Z)
    rw [Nat.add_sub_of_le hZT] at h
    calc
      _ ≤ ∑ p ∈ Ioc Z T, ((1 : ℝ)/p) * (1/p) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ ≤ 1/(Z : ℝ) - 1/(T : ℝ) := h
      _ ≤ _ := sub_le_self _ (by positivity)
  · have he : primesBetween Z T = ∅ := by
      ext p
      simp only [primesBetween, mem_filter, mem_Ioc, notMem_empty, iff_false]
      omega
    rw [he, sum_empty]
    positivity

theorem weightedMean_window_le (F : ℕ → Prop) (Z T N : ℕ) (hZ : 0 < Z) (hN : 0 < N) :
    weightedMean F (tailWindow Z T) N ≤ 1/(Z : ℝ) := by
  rw [weightedMean_window]
  apply le_trans _ (prime_reciprocal_squares_le Z T hZ)
  apply sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (freq_mono_positive (fun _ _ h => h.2) N).trans (freq_dvd_le p N (mem_filter.mp hp).2.pos hN)

theorem weightedMean_primeTail_le (F : ℕ → Prop) (Z N : ℕ) (hZ : 0 < Z) (hN : 0 < N) :
    weightedMean F (primeTail Z) N ≤ 1/(Z : ℝ) := by
  rw [weightedMean_primeTail_eq_window]
  exact weightedMean_window_le F Z N N hZ hN

end A382837Density

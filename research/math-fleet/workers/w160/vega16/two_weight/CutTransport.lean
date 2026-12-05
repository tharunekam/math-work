import RobustHalf

/-! Simultaneous stability of both sides of a balanced cut when capacities
change. The loss in their combined ordered energy is at most the total
variation distance between the two normalized capacity vectors. -/
namespace W160CutTransport

open W160RobustHalf

variable {V : Type*} [Fintype V]

private theorem fill_between (lo hi : V → ℝ) (m : ℝ)
    (hle : ∀ x, lo x ≤ hi x) (hl : (∑ x, lo x) ≤ m) (hh : m ≤ ∑ x, hi x) :
    ∃ s : V → ℝ, (∀ x, lo x ≤ s x ∧ s x ≤ hi x) ∧ (∑ x, s x) = m := by
  by_cases heq : (∑ x, lo x) = m
  · exact ⟨lo, fun x => ⟨le_rfl, hle x⟩, heq⟩
  let L := ∑ x, lo x
  let H := ∑ x, hi x
  have hgap : 0 < H - L := by
    change 0 < (∑ x, hi x) - ∑ x, lo x
    exact sub_pos.mpr ((lt_of_le_of_ne hl heq).trans_le hh)
  let k := (m - L)/(H - L)
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hl) hgap.le
  have hk1 : k ≤ 1 := (div_le_one hgap).mpr (by dsimp only [H,L]; linarith)
  refine ⟨fun x => lo x + k*(hi x-lo x), ?_, ?_⟩
  · intro x
    have d := sub_nonneg.mpr (hle x)
    have ub := mul_le_mul_of_nonneg_right hk1 d
    exact ⟨le_add_of_nonneg_right (mul_nonneg hk d), by linarith⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    change L + (m-L)/(H-L)*(H-L) = m
    rw [div_mul_cancel₀ _ hgap.ne']
    ring

private theorem increment_half (R : V → V → Prop) [DecidableRel R]
    (t f s : V → ℝ) (hf : ∀ x, 0 ≤ f x) (hft : ∀ x, f x ≤ t x)
    (hfs : ∀ x, f x ≤ s x) (hs : (∑ x, s x) = 1/2) :
    energy R s ≤ energy R t + (1/2 - ∑ x, f x) - (1/2 - ∑ x, f x)^2 := by
  have ha := energy_increment R hf hfs
  rw [hs] at ha
  have hb := energy_mono R hf hft
  nlinarith

/-- Trim the first reference side, then retain as much of the second as fits. Fill the new first half between its
retained mass and the capacity left by the retained second half. This keeps
all surviving reference mass on its original side. -/
theorem transport (R : V → V → Prop) [DecidableRel R]
    (w u v : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hn : (∑ x, w x) = 1) (hum : (∑ x, u x) = 1/2) (hvm : (∑ x, v x) = 1/2) :
    ∃ s : V → ℝ, (∀ x, 0 ≤ s x ∧ s x ≤ w x) ∧ (∑ x, s x) = 1/2 ∧
      energy R s + energy R (fun x => w x - s x) ≤
        energy R u + energy R v + (1 - ∑ x, min (u x + v x) (w x)) -
          (1 - ∑ x, min (u x + v x) (w x))^2/2 := by
  let l (x : V) := min (u x) (w x)
  let r (x : V) := min (v x) (w x - l x)
  have hl0 (x : V) : 0 ≤ l x := le_min (hu x) (hw x)
  have hr0 (x : V) : 0 ≤ r x := le_min (hv x) (sub_nonneg.mpr (min_le_right _ _))
  have retained (x : V) : l x + r x = min (u x + v x) (w x) := by
    by_cases h : u x ≤ w x
    · by_cases h' : v x ≤ w x - u x
      · have ha : u x + v x ≤ w x := by linarith
        simp [r,l,min_eq_left h,min_eq_left h',min_eq_left ha]
      · have ha : w x ≤ u x + v x := by linarith
        have hv' : w x - u x ≤ v x := le_of_not_ge h'
        simp [r,l,min_eq_left h,min_eq_right hv',min_eq_right ha] <;> ring
    · have h' : w x ≤ u x := le_of_not_ge h
      have ha : w x ≤ u x + v x := by linarith [hv x]
      simp [r,l,min_eq_right h',min_eq_right (hv x),min_eq_right ha]
  have hle (x : V) : l x ≤ w x - r x := by
    have h := (retained x).le.trans (min_le_right _ _)
    linarith
  have hl : (∑ x, l x) ≤ 1/2 :=
    (Finset.sum_le_sum fun x _ => (min_le_left (u x) (w x))).trans hum.le
  have hr : (∑ x, r x) ≤ 1/2 :=
    (Finset.sum_le_sum fun x _ => (min_le_left (v x) (w x-l x))).trans hvm.le
  have hh : (1/2 : ℝ) ≤ ∑ x, (w x - r x) := by
    rw [Finset.sum_sub_distrib,hn]
    linarith
  obtain ⟨s,hs,hm⟩ := fill_between l (fun x => w x-r x) (1/2) hle hl hh
  have hwm : (∑ x, (w x - s x)) = 1/2 := by rw [Finset.sum_sub_distrib,hn,hm]; norm_num
  have hfirst := increment_half R u l s hl0 (fun x => min_le_left _ _) (fun x => (hs x).1) hm
  have hsecond := increment_half R v r (fun x => w x-s x) hr0 (fun x => min_le_left _ _)
    (fun x => by have h := (hs x).2; dsimp only at h; linarith) hwm
  have htotal : (∑ x, l x) + (∑ x, r x) = ∑ x, min (u x+v x) (w x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => retained x)
  refine ⟨s,fun x => ⟨(hl0 x).trans (hs x).1, ((hs x).2).trans (sub_le_self _ (hr0 x))⟩,hm,?_⟩
  rw [← htotal]
  nlinarith [sq_nonneg ((∑ x, l x) - ∑ x, r x)]

end W160CutTransport

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace OblongPacking

open scoped BigOperators

/-- Summing a potential difference over tile intervals can also be done
one level at a time. Every cut carries exactly `r` copies of its difference. -/
theorem strip_cut_telescope {ι : Type*} (K : Finset ι) (lo hi : ι → ℕ) (H r : ℕ)
    (hbounds : ∀ i ∈ K, lo i < hi i ∧ hi i ≤ H)
    (hcut : ∀ t < H, (K.filter fun i => lo i ≤ t ∧ t < hi i).card = r)
    (w : ℕ → ℤ) :
    (∑ i ∈ K, (w (hi i) - w (lo i))) = (r : ℤ) * (w H - w 0) := by
  let d (t : ℕ) := w (t + 1) - w t
  calc
    _ = ∑ i ∈ K, ∑ t ∈ Finset.range H,
          (if lo i ≤ t ∧ t < hi i then d t else 0) := by
      apply Finset.sum_congr rfl
      intro i hiK
      obtain ⟨hlt, hle⟩ := hbounds i hiK
      rw [← Finset.sum_filter (fun t => lo i ≤ t ∧ t < hi i) d]
      have cut_interval : ((Finset.range H).filter fun t => lo i ≤ t ∧ t < hi i) =
          Finset.Ico (lo i) (hi i) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [cut_interval, Finset.sum_Ico_eq_sub d hlt.le]
      dsimp [d]
      rw [Finset.sum_range_sub, Finset.sum_range_sub]
      omega
    _ = ∑ t ∈ Finset.range H, ∑ i ∈ K,
          (if lo i ≤ t ∧ t < hi i then d t else 0) := Finset.sum_comm
    _ = ∑ t ∈ Finset.range H, (r : ℤ) * d t := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.sum_filter (fun i => lo i ≤ t ∧ t < hi i) (fun _ => d t)]
      simp [hcut t (Finset.mem_range.mp ht)]
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub w]

/-- A grading that rises once along every tile immediately counts the tiles. -/
theorem strip_card_of_rank {ι : Type*} (K : Finset ι) (lo hi : ι → ℕ) (H r : ℕ)
    (hbounds : ∀ i ∈ K, lo i < hi i ∧ hi i ≤ H)
    (hcut : ∀ t < H, (K.filter fun i => lo i ≤ t ∧ t < hi i).card = r)
    (rank : ℕ → ℕ) (hzero : rank 0 = 0) (htop : rank H = r)
    (hstep : ∀ i ∈ K, rank (hi i) = rank (lo i) + 1) : K.card = r ^ 2 := by
  have ht := strip_cut_telescope K lo hi H r hbounds hcut (fun v => (rank v : ℤ))
  have unit (i : ι) (hiK : i ∈ K) : (rank (hi i) : ℤ) - rank (lo i) = 1 := by
    rw [hstep i hiK]
    omega
  have h : (K.card : ℤ) = (r : ℤ) ^ 2 := by
    simpa [Finset.sum_congr rfl unit, hzero, htop, pow_two] using ht
  exact_mod_cast h

/-- A bottom-to-top chain joins tiles when the upper level of one equals
the lower level of the next. The last index records its number of tiles. -/
inductive StripPath {ι : Type*} (K : Finset ι) (lo hi : ι → ℕ) : ℕ → ℕ → ℕ → Prop
  | stop (v : ℕ) : StripPath K lo hi v v 0
  | step {i : ι} {v m : ℕ} (hiK : i ∈ K) (tail : StripPath K lo hi (hi i) v m) :
      StripPath K lo hi (lo i) v (m + 1)

namespace StripPath

theorem single {ι : Type*} {K : Finset ι} {lo hi : ι → ℕ} {i : ι} (hiK : i ∈ K) :
    StripPath K lo hi (lo i) (hi i) 1 :=
  .step hiK (.stop _)

theorem append {ι : Type*} {K : Finset ι} {lo hi : ι → ℕ} {a b c m n : ℕ}
    (p : StripPath K lo hi a b m) (q : StripPath K lo hi b c n) :
    StripPath K lo hi a c (m + n) := by
  induction p with
  | stop => simpa using q
  | step hiK _ ih => simpa [Nat.succ_add] using StripPath.step hiK (ih q)

/-- The tiles of a strictly increasing path form a subset of the given tiles.
Their number is its length and their total height is its endpoint difference. -/
theorem support {ι : Type*} {K : Finset ι} {lo hi : ι → ℕ} {a b m : ℕ}
    (p : StripPath K lo hi a b m) (hincr : ∀ i ∈ K, lo i < hi i) :
    ∃ T : Finset ι, T ⊆ K ∧ T.card = m ∧
      (∑ i ∈ T, (hi i - lo i)) = b - a ∧ ∀ i ∈ T, a ≤ lo i := by
  classical
  have levels_le {x y n : ℕ} (q : StripPath K lo hi x y n) : x ≤ y := by
    induction q with
    | stop => exact le_rfl
    | step hiK _ ih => exact (hincr _ hiK).le.trans ih
  induction p with
  | stop v => exact ⟨∅, by simp⟩
  | @step i v n hiK tail ih =>
    obtain ⟨T, hsub, hcard, hsum, hlower⟩ := ih
    have hinc := hincr i hiK
    have hend := levels_le tail
    have fresh : i ∉ T := fun h => (not_le_of_gt hinc) (hlower i h)
    refine ⟨insert i T, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hiK
      · exact hsub hj
    · simp [fresh, hcard]
    · rw [Finset.sum_insert fresh, hsum]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact le_rfl
      · exact hinc.le.trans (hlower j hj)

end StripPath

/-- At an interior level the number of terminating intervals equals the
number beginning there. This is the cut formula for a point indicator. -/
theorem strip_endpoint_balance {ι : Type*} (K : Finset ι) (lo hi : ι → ℕ) (H r : ℕ)
    (hbounds : ∀ i ∈ K, lo i < hi i ∧ hi i ≤ H)
    (hcut : ∀ t < H, (K.filter fun i => lo i ≤ t ∧ t < hi i).card = r)
    (v : ℕ) (hv : 0 < v) (hvH : v < H) :
    (K.filter fun i => hi i = v).card = (K.filter fun i => lo i = v).card := by
  have indicator (f : ι → ℕ) : (∑ i ∈ K, if f i = v then (1 : ℤ) else 0) =
      ((K.filter fun i => f i = v).card : ℤ) := by
    rw [← Finset.sum_filter (fun i => f i = v) (fun _ => (1 : ℤ))]
    simp
  have ht := strip_cut_telescope K lo hi H r hbounds hcut (fun u => if u = v then 1 else 0)
  simp only [Finset.sum_sub_distrib, indicator, if_neg hvH.ne', if_neg hv.ne,
    sub_self, mul_zero] at ht
  omega

private theorem endpoint_exists_iff {ι : Type*} (K : Finset ι) (lo hi : ι → ℕ) (v : ℕ)
    (counts : (K.filter fun i => hi i = v).card = (K.filter fun i => lo i = v).card) :
    (∃ i ∈ K, hi i = v) ↔ (∃ i ∈ K, lo i = v) := by
  have test (f : ι → ℕ) : (∃ i ∈ K, f i = v) ↔ 0 < (K.filter fun i => f i = v).card := by
    simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter]
  rw [test hi, test lo, counts]

/-- Every tile can be reached from the bottom; at an interior lower endpoint
choose a terminating tile and recurse at its strictly smaller lower endpoint. -/
private theorem strip_prefixes {ι : Type*} (K : Finset ι) (lo hi : ι → ℕ) (H : ℕ)
    (hbounds : ∀ i ∈ K, lo i < hi i ∧ hi i ≤ H)
    (balance : ∀ v, 0 < v → v < H → ((∃ i ∈ K, hi i = v) ↔ (∃ i ∈ K, lo i = v))) :
    ∀ v, (∃ i ∈ K, lo i = v) → ∃ m, StripPath K lo hi 0 v m := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    rintro ⟨i, hiK, hlo⟩
    by_cases hz : v = 0
    · rw [hz]
      exact ⟨0, .stop 0⟩
    obtain ⟨hlt, hle⟩ := hbounds i hiK
    obtain ⟨j, hjK, htop⟩ := (balance v (Nat.pos_of_ne_zero hz) (by omega)).2 ⟨i, hiK, hlo⟩
    have smaller : lo j < v := by simpa only [← htop] using (hbounds j hjK).1
    obtain ⟨m, p⟩ := ih (lo j) smaller ⟨j, hjK, rfl⟩
    exact ⟨m + 1, by simpa only [htop] using p.append (StripPath.single hjK)⟩

/-- Dually, a terminating tile can be continued to the top. The remaining
height decreases strictly whenever a successor is chosen. -/
private theorem strip_suffixes {ι : Type*} (K : Finset ι) (lo hi : ι → ℕ) (H : ℕ)
    (hbounds : ∀ i ∈ K, lo i < hi i ∧ hi i ≤ H)
    (balance : ∀ v, 0 < v → v < H → ((∃ i ∈ K, hi i = v) ↔ (∃ i ∈ K, lo i = v))) :
    ∀ v, (∃ i ∈ K, hi i = v) → ∃ m, StripPath K lo hi v H m := by
  suffices aux : ∀ d v, H - v = d → (∃ i ∈ K, hi i = v) → ∃ m, StripPath K lo hi v H m by
    exact fun v hv => aux (H - v) v rfl hv
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rintro v hd ⟨i, hiK, htop⟩
    by_cases hH : v = H
    · rw [hH]
      exact ⟨0, .stop H⟩
    obtain ⟨hlt, hle⟩ := hbounds i hiK
    obtain ⟨j, hjK, hlo⟩ := (balance v (by omega) (by omega)).1 ⟨i, hiK, htop⟩
    obtain ⟨hjl, hjh⟩ := hbounds j hjK
    obtain ⟨m, p⟩ := ih (H - hi j) (by omega) (hi j) rfl ⟨j, hjK, rfl⟩
    exact ⟨m + 1, by simpa only [hlo] using StripPath.step hjK p⟩

/-- If every horizontal cut meets `r` tiles and every bottom-to-top chain
contains `r` tiles, the strip contains exactly `r ^ 2` tiles. Distinct
indices may have the same endpoints. -/
theorem strip_card_of_equal_paths {ι : Type*} (K : Finset ι) (lo hi : ι → ℕ) (H r : ℕ)
    (hbounds : ∀ i ∈ K, lo i < hi i ∧ hi i ≤ H)
    (hcut : ∀ t < H, (K.filter fun i => lo i ≤ t ∧ t < hi i).card = r)
    (hchain : ∀ m, StripPath K lo hi 0 H m → m = r) : K.card = r ^ 2 := by
  classical
  by_cases hz : H = 0
  · subst H
    have hempty : K = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hiK
      obtain ⟨hlt, hle⟩ := hbounds i hiK
      omega
    have hr := hchain 0 (.stop 0)
    simp [hempty, ← hr]
  have balance (v : ℕ) (hv : 0 < v) (hvH : v < H) :
      (∃ i ∈ K, hi i = v) ↔ (∃ i ∈ K, lo i = v) :=
    endpoint_exists_iff K lo hi v (strip_endpoint_balance K lo hi H r hbounds hcut v hv hvH)
  let rank (v : ℕ) : ℕ :=
    if v = H then r else if v = 0 then 0
    else if h : ∃ m, StripPath K lo hi 0 v m then h.choose else 0
  have rank_path (v : ℕ) (reach : ∃ m, StripPath K lo hi 0 v m) :
      StripPath K lo hi 0 v (rank v) := by
    by_cases htop : v = H
    · subst v
      obtain ⟨m, p⟩ := reach
      have hm := hchain m p
      simpa only [rank, if_pos rfl, ← hm] using p
    by_cases hzero : v = 0
    · subst v
      simpa [rank, Ne.symm hz] using (StripPath.stop (K := K) (lo := lo) (hi := hi) 0)
    · simpa [rank, htop, hzero, reach] using reach.choose_spec
  apply strip_card_of_rank K lo hi H r hbounds hcut rank (by simp [rank, Ne.symm hz]) (by simp [rank])
  intro i hiK
  obtain ⟨m, p⟩ := strip_prefixes K lo hi H hbounds balance (lo i) ⟨i, hiK, rfl⟩
  obtain ⟨n, q⟩ := strip_suffixes K lo hi H hbounds balance (hi i) ⟨i, hiK, rfl⟩
  have extend := (rank_path (lo i) ⟨m, p⟩).append (StripPath.single hiK)
  have chosen := rank_path (hi i) ⟨_, extend⟩
  have h₁ := hchain _ (extend.append q)
  have h₂ := hchain _ (chosen.append q)
  exact Nat.add_right_cancel (h₂.trans h₁.symm)

end OblongPacking

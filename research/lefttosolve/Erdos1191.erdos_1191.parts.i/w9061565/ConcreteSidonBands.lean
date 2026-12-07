import ConcreteSidonBlocks
import DifferenceDensityProfile

namespace ConcreteSidonBands

open Finset ConcreteSidonBlocks
open DifferenceDensityBudget (cumulative)
open scoped BigOperators

noncomputable section

/-- Only these marks may serve as endpoints of the counted differences. -/
def band (S : Set ℕ) (lo hi : ℕ) : Set ℕ := S ∩ Set.Ico lo hi

theorem band_prefix (S : Set ℕ) {lo T hi : ℕ} (hlo : lo ≤ T) (hhi : T ≤ hi) :
    prefixCard (band S lo hi) T = prefixCard S T - prefixCard S lo := by
  classical
  have eqs : initialMarks (band S lo hi) T = initialMarks S T \ initialMarks S lo := by
    ext x
    simp only [mem_prefix, mem_sdiff, band, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · rintro ⟨hx, hs, hl, _⟩
      exact ⟨⟨hx,hs⟩,fun hb => (Nat.not_lt_of_ge hl) hb.1⟩
    · rintro ⟨⟨hx,hs⟩,hn⟩
      exact ⟨hx,hs,by by_contra! h; exact hn ⟨h,hs⟩,hx.trans_le hhi⟩
  unfold prefixCard
  rw [eqs, card_sdiff_of_subset]
  intro x hx
  exact mem_prefix.mpr ⟨(mem_prefix.mp hx).1.trans_le hlo,(mem_prefix.mp hx).2⟩

private def indices (s r : ℕ) : Finset ℕ := Ico (4^(s+r)) (4^(s+r+1))
private theorem pow_mono {a b : ℕ} (h : a≤b) : (4:ℕ)^a≤4^b :=
  Nat.pow_le_pow_right (by decide) h

private theorem sum_indices (f : ℕ → ℝ) (s R : ℕ) :
    (∑ r ∈ range (R+1), ∑ i ∈ indices s r, f i) =
      ∑ i ∈ Ico (4^s) (4^(s+R+1)), f i := by
  induction R with
  | zero => simp [indices]
  | succ R ih =>
    rw [sum_range_succ _ (R+1), ih]
    exact sum_Ico_consecutive f (pow_mono (by omega)) (pow_mono (by omega))

private theorem cum_indices (f : ℕ → ℝ) (s R : ℕ) :
    cumulative (fun r => (∑ i ∈ indices s r, f i)/(2:ℝ)^(s+r+1)) R =
      (∑ i ∈ Ico (4^s) (4^(s+R+1)), f i)/(2:ℝ)^(s+R+1) := by
  induction R with
  | zero => simp [cumulative, indices]
  | succ R ih =>
    have hstart : s ≤ s + R + 1 := by omega
    have hend : s + R + 1 ≤ s + (R + 1) + 1 := by omega
    have hc := sum_Ico_consecutive f (pow_mono hstart) (pow_mono hend)
    have hd : (2:ℝ)^(s+(R+1)+1)=(2:ℝ)^(s+R+1)*2 := by
      have he : s + (R + 1) + 1 = (s + R + 1) + 1 := by omega
      rw [he, pow_succ]
    rw [cumulative, ih, ← hc,hd]
    unfold indices
    field_simp
    ring_nf

private theorem three_quarters (f : ℕ → ℝ) (s r : ℕ) :
    4*((∑ i ∈ indices s r, f i)/(2:ℝ)^(s+r+1))^2 ≤
      3*(∑ i ∈ indices s r, (f i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (indices s r) (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  have hn : 4*(indices s r).card=3*(4:ℕ)^(s+r+1) := by
    simp only [indices, Nat.card_Ico, pow_succ]
    omega
  have hc : (4:ℝ)*(indices s r).card=3*(4:ℝ)^(s+r+1) := by exact_mod_cast hn
  have hp : ((2:ℝ)^(s+r+1))^2=(4:ℝ)^(s+r+1) := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [div_pow,hp,← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4*((indices s r).card*(∑ i ∈ indices s r, (f i)^2)) := by linarith
    _ = _ := by rw [← mul_assoc,hc]; ring

/-- The exact finite shell estimate with both endpoints restricted to the band
[W·4^s, W·4^(s+R+1)). There are R+1 consecutive shells. -/
theorem band_budget (S : Set ℕ) (sid : IsSidon S) (W s R : ℕ) (hW : 0<W) :
    let T := band S (W*4^s) (W*4^(s+R+1))
    (∑ r ∈ range (R+1), ((prefixCard T (W*4^(s+r+1)):ℝ)/(2:ℝ)^(s+r+1))^2) ≤
      3*(prefixCard T (W*4^(s+R+1)):ℝ)+6*(diffCard T W:ℝ) := by
  classical
  let T := band S (W*4^s) (W*4^(s+R+1))
  let A := initialMarks T (W*4^(s+R+1))
  let b (i : ℕ) := A.filter (fun x => x/W=i)
  let f (i : ℕ) := ((b i).card:ℝ)
  let w (r : ℕ) := (∑ i ∈ indices s r, f i)/(2:ℝ)^(s+r+1)
  let en (r : ℕ) := ∑ i ∈ indices s r, (f i)^2
  have sidA : IsSidon (A:Set ℕ) := by
    intro a ha b hb u hu v hv he
    exact sid a (mem_prefix.mp ha).2.1 b (mem_prefix.mp hb).2.1
      u (mem_prefix.mp hu).2.1 v (mem_prefix.mp hv).2.1 he
  have counts (r : ℕ) (hr : r ≤ R) :
      (∑ i ∈ Ico (4^s) (4^(s+r+1)), f i) = (prefixCard T (W*4^(s+r+1)):ℝ) := by
    have he : A.filter (fun x => x/W ∈ Ico (4^s) (4^(s+r+1))) = initialMarks T (W*4^(s+r+1)) := by
      ext x
      simp only [A,mem_filter,mem_Ico,mem_prefix]
      have hd : x/W < 4^(s+r+1) ↔ x < W*4^(s+r+1) := by
        rw [Nat.div_lt_iff_lt_mul hW,Nat.mul_comm _ W]
      have hl : 4^s ≤ x/W ↔ W*4^s ≤ x := by
        rw [Nat.le_div_iff_mul_le hW,Nat.mul_comm _ W]
      have hrR : s + r + 1 ≤ s + R + 1 := by omega
      have ht := Nat.mul_le_mul_left W (pow_mono hrR)
      constructor
      · rintro ⟨⟨_,hT⟩,_,hxi⟩
        exact ⟨hd.mp hxi,hT⟩
      · rintro ⟨hx,hT⟩
        exact ⟨⟨hx.trans_le ht,hT⟩,hl.mpr hT.2.1,hd.mpr hx⟩
    have hh := sum_card_fiberwise_eq_card_filter A (Ico (4^s) (4^(s+r+1))) (fun x => x/W)
    rw [he] at hh
    change (∑ i ∈ Ico (4^s) (4^(s+r+1)), ((A.filter (fun x => x/W=i)).card:ℝ)) = _
    exact_mod_cast hh
  have hc (r : ℕ) (hr : r ≤ R) : cumulative w r =
      (prefixCard T (W*4^(s+r+1)):ℝ)/(2:ℝ)^(s+r+1) := by
    exact (cum_indices f s r).trans (by rw [counts r hr])
  have occ := SidonBlockCounting.occupancy_square_sum A (Ico (4^s) (4^(s+R+1))) (diffs T W) b
    sidA (fun i _ => filter_subset _ _)
    (fun i _ j _ a hi hj => (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    (fun i _ a ha b' hb hab => by
      obtain ⟨ha',hqa⟩ := mem_filter.mp ha
      obtain ⟨hb',hqb⟩ := mem_filter.mp hb
      have ea := Nat.mod_add_div a W
      have eb := Nat.mod_add_div b' W
      rw [hqa] at ea
      rw [hqb] at eb
      have hd : b'-a<W := by have hv := Nat.mod_lt b' hW; omega
      have hab' : a + (b' - a) = b' := by omega
      exact mem_diffs.mpr ⟨hd,by omega,a,(mem_prefix.mp ha').2,
        by rw [hab']; exact (mem_prefix.mp hb').2⟩)
  have he : (∑ r ∈ range (R+1), en r) ≤ (A.card:ℝ)+2*(diffCard T W:ℝ) := by
    change (∑ r ∈ range (R+1), ∑ i ∈ indices s r, (f i)^2) ≤ _
    rw [sum_indices]
    change (∑ i ∈ Ico (4^s) (4^(s+R+1)), ((b i).card:ℝ)^2) ≤ (A.card:ℝ)+2*((diffs T W).card:ℝ)
    exact_mod_cast occ
  have hs := sum_le_sum (s := range (R+1)) (f := fun r => 4*(w r)^2)
    (g := fun r => 3*en r) (fun r _ => three_quarters f s r)
  simp only [← mul_sum] at hs
  have hreplace : (∑ r ∈ range (R+1), (cumulative w r)^2) =
      ∑ r ∈ range (R+1), ((prefixCard T (W*4^(s+r+1)):ℝ)/(2:ℝ)^(s+r+1))^2 := by
    apply sum_congr rfl
    intro r hr
    rw [hc r (Nat.le_of_lt_succ (mem_range.mp hr))]
  have henergy := DifferenceDensityProfile.squared_cumulative w R
  rw [hreplace] at henergy
  change (∑ r ∈ range (R+1), ((prefixCard T (W*4^(s+r+1)):ℝ)/(2:ℝ)^(s+r+1))^2) ≤
    3*(A.card:ℝ)+6*(diffCard T W:ℝ)
  linarith [sq_nonneg (cumulative w R)]

end

end ConcreteSidonBands

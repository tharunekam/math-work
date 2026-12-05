import TernarySupport
import Mathlib.Analysis.SpecificLimits.Normed

/-! Count the exceptions for the explicit base-four set on every prefix.
The possible self-sums use only three digits per base-four position. -/

open AdditiveCombinatorics Finset Filter
open scoped Classical Topology

namespace Erdos66Certificates.BaseFour

/-- All length-m base-four words with digits in {0,1,2}, including leading zeros. -/
def words : ℕ → Finset ℕ
  | 0 => {0}
  | m+1 => ((words m).product (range 3)).image fun p => 4*p.1+p.2

theorem explicit_product_card {α β : Type*} (s : Finset α) (t : Finset β) :
    (s.product t).card = s.card * t.card := Finset.card_product s t

theorem words_card (m : ℕ) : (words m).card ≤ 3^m := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    calc
      (words (m+1)).card ≤ ((words m).product (range 3)).card := Finset.card_image_le
      _ = (words m).card * 3 := by rw [explicit_product_card, Finset.card_range]
      _ ≤ 3^(m+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

theorem sum_word (m : ℕ) {a b : ℕ} (ha : Thin a) (hb : Thin b)
    (hs : a+b < 4^m) : a+b ∈ words m := by
  induction m generalizing a b with
  | zero =>
    have h : a+b=0 := by simpa only [pow_zero, Nat.lt_one_iff] using hs
    simp only [h, words, Finset.mem_singleton]
  | succ m ih =>
    obtain ⟨ha',hra⟩ := thin_quarter ha
    obtain ⟨hb',hrb⟩ := thin_quarter hb
    have hs' : a/4+b/4 < 4^m := by rw [pow_succ] at hs; omega
    apply Finset.mem_image.mpr
    refine ⟨(a/4+b/4,a%4+b%4),Finset.mem_product.mpr
      ⟨ih ha' hb' hs', Finset.mem_range.mpr (by omega)⟩, ?_⟩
    change 4*(a/4+b/4)+(a%4+b%4)=a+b
    omega

def exceptionalCover (m : ℕ) : Finset ℕ :=
  words m ∪ (((words m).product ((range m).product (range m))).image
    fun p => 2*p.1+4^p.2.1+4^p.2.2)

theorem cover_card (m : ℕ) :
    (exceptionalCover m).card ≤ 3^m * (1+m*m) := by
  let W := words m
  let I := (range m).product (range m)
  let f := fun p : ℕ × (ℕ × ℕ) => 2*p.1+4^p.2.1+4^p.2.2
  calc
    (exceptionalCover m).card ≤ W.card + ((W.product I).image f).card :=
      Finset.card_union_le _ _
    _ ≤ W.card + (W.product I).card := Nat.add_le_add_left Finset.card_image_le _
    _ = W.card * (1+m*m) := by
      simp only [I, explicit_product_card, Finset.card_range, Nat.mul_add, Nat.mul_one]
    _ ≤ 3^m * (1+m*m) := Nat.mul_le_mul_right _ (words_card m)

private theorem positive_row {A : Set ℕ} {n : ℕ} (h : sumRep A n ≠ 0) :
    ∃ a ∈ A, ∃ b ∈ A, a+b=n := by
  classical
  rw [sumRep_def] at h
  obtain ⟨⟨a,b⟩,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hd,ha,hb⟩ := Finset.mem_filter.mp hp
  exact ⟨a,ha,b,hb,Finset.HasAntidiagonal.mem_antidiagonal.mp hd⟩

/-- The cover includes every self-sum of two shifted words within the window. -/
theorem shifted_sum_in_cover (m a b i j : ℕ) {n : ℕ} (hlt : n < 4^m)
    (ha : Thin a) (hb : Thin b) (he : 2*a+4^i+(2*b+4^j)=n) : n ∈ exceptionalCover m := by
  have ha' : a ≤ 2*a+4^i := (show a ≤ 2*a by omega).trans (Nat.le_add_right _ _)
  have hb' : b ≤ 2*b+4^j := (show b ≤ 2*b by omega).trans (Nat.le_add_right _ _)
  have hsum : a+b < 4^m := (Nat.add_le_add ha' hb').trans_lt (he.trans_lt hlt)
  have hleft : 2*a+4^i ≤ n := (Nat.le_add_right _ _).trans_eq he
  have hright : 2*b+4^j ≤ n := (Nat.le_add_left _ _).trans_eq he
  have small (k : ℕ) (hk : 4^k ≤ n) : k < m := by
    by_contra! hmk
    have := Nat.pow_le_pow_right (by decide : 0 < 4) hmk
    omega
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨(a+b,i,j),Finset.mem_product.mpr ⟨sum_word m ha hb hsum,
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (small i ((Nat.le_add_left _ _).trans hleft)),
      Finset.mem_range.mpr (small j ((Nat.le_add_left _ _).trans hright))⟩⟩, ?_⟩
  change 2*(a+b)+4^i+4^j=n
  omega

private theorem bad_in_cover (n m : ℕ) (hlt : n < 4^m)
    (h : sumRep S n ≠ 2*(Nat.log 4 n+1)) : n ∈ exceptionalCover m := by
  by_cases hz : n=0
  · subst n
    exact Finset.mem_union_left _ (sum_word m Thin.zero Thin.zero hlt)
  by_cases hu : sumRep U n = 0
  · have hv : sumRep (pairSums V shifts) n ≠ 0 :=
      fun hzero => h (exact_off_self (Nat.pos_of_ne_zero hz) hu hzero)
    obtain ⟨x,⟨_,⟨a,ha,rfl⟩,_,⟨i,rfl⟩,hx⟩,y,⟨_,⟨b,hb,rfl⟩,_,⟨j,rfl⟩,hy⟩,hs⟩ :=
      positive_row hv
    change 2*a+4^i=x at hx
    change 2*b+4^j=y at hy
    exact shifted_sum_in_cover m a b i j hlt ha hb (by omega)
  · obtain ⟨a,ha,b,hb,hs⟩ := positive_row hu
    rw [← hs]
    exact Finset.mem_union_left _ (sum_word m ha hb (hs.symm ▸ hlt))

/-- The number of rows below N where the exact logarithmic formula fails. -/
noncomputable def exceptionalCount (N : ℕ) : ℕ :=
  ((range N).filter fun n => sumRep S n ≠ 2*(Nat.log 4 n+1)).card

/-- On the full interval [0,4^m), at most (1+m²)3^m rows are exceptional. -/
theorem exceptional_count_le (m : ℕ) : exceptionalCount (4^m) ≤ 3^m*(1+m*m) := by
  refine (Finset.card_le_card (t := exceptionalCover m) ?_).trans (cover_card m)
  intro n hn
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hn
  exact bad_in_cover n m (Finset.mem_range.mp hi) he

private theorem exceptional_mono : Monotone exceptionalCount := by
  intro M N h
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le h),he⟩

/-- The exceptional rows of the concrete infinite set have natural density zero. -/
theorem exceptional_density_zero :
    Tendsto (fun N : ℕ => (exceptionalCount N : ℝ) / N) atTop (𝓝 0) := by
  have hlog : Tendsto (Nat.log 4) atTop atTop := Filter.tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop (4^k : ℕ)).mono fun _ hn =>
      Nat.le_log_of_pow_le (by decide : 1 < 4) hn
  have hgeom := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (3 : ℝ)/4 < 1)
  have hlim : Tendsto (fun k : ℕ => 15 * ((k : ℝ)^2 * ((3 : ℝ)/4)^k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (15 : ℝ))).mul hgeom
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp (hlim.comp hlog)) ε hε,
    eventually_ge_atTop (4 : ℕ)] with N hεN hN
  let k := Nat.log 4 N
  have hk : (1 : ℝ) ≤ k := by
    exact_mod_cast (Nat.le_log_of_pow_le (by decide : 1 < 4) (by simpa using hN : 4^1 ≤ N))
  have hc := (exceptional_mono (Nat.lt_pow_succ_log_self (by decide : 1 < 4) N).le).trans
    (exceptional_count_le (k+1))
  have hcr : (exceptionalCount N : ℝ) ≤ (3 : ℝ)^(k+1)*(1+((k:ℝ)+1)*((k:ℝ)+1)) := by
    exact_mod_cast hc
  have hp : (4 : ℝ)^k ≤ N := by
    exact_mod_cast (Nat.pow_log_le_self 4 (by omega : N ≠ 0))
  have hpoly : (3:ℝ)*(1+((k:ℝ)+1)*((k:ℝ)+1)) ≤ 15*(k:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ 2*(k:ℝ)+1 by positivity)]
  have hbound : (exceptionalCount N : ℝ) / N ≤ 15*((k:ℝ)^2 * ((3:ℝ)/4)^k) := by
    calc
      _ ≤ ((3:ℝ)^(k+1) * (1+((k:ℝ)+1)*((k:ℝ)+1))) / (4:ℝ)^k :=
        div_le_div₀ (by positivity) hcr (by positivity) hp
      _ = 3*(1+((k:ℝ)+1)*((k:ℝ)+1))*((3:ℝ)/4)^k := by
        rw [div_pow, pow_succ]
        ring
      _ ≤ (15*(k:ℝ)^2)*((3:ℝ)/4)^k := by
        exact mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = _ := by ring
  have hsmall : 15*((k:ℝ)^2 * ((3:ℝ)/4)^k) < ε := by
    apply (le_abs_self _).trans_lt
    simpa only [k, Function.comp_apply, Real.dist_eq, sub_zero] using hεN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hbound.trans_lt hsmall

end Erdos66Certificates.BaseFour

#print axioms Erdos66Certificates.BaseFour.exceptional_count_le

#print axioms Erdos66Certificates.BaseFour.exceptional_density_zero

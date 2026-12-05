import W96PeakHardyWindow
import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R3_H2_R1

/-! # Finite second moment of the actual integer Sidon counting function

The shifted pair bound is the canonical theorem of connoranderson (PR 18715).
The exact discrete Hardy weights allow comparison to the ordinary integral
of the square counting function, retaining integer cell endpoints.
-/

namespace W96PeakWindowEnergy

open Finset W96PeakHardyWindow

def window (S : Finset ℕ) (h t : ℕ) := S.filter (fun a => a ≤ t ∧ t < a+h)
def count (S : Finset ℕ) (x : ℕ) := (S.filter (· ≤ x)).card
def cumulative (S : Finset ℕ) (h K : ℕ) := ∑ t ∈ range K, (window S h t).card

private theorem mass_sum (S : Finset ℕ) (h K : ℕ) :
    cumulative S h K = ∑ a ∈ S, ((range K).filter (fun t => a ≤ t ∧ t<a+h)).card := by
  simp_rw [cumulative,window,card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]

theorem mass_le (S : Finset ℕ) (h K : ℕ) : cumulative S h K ≤ h*S.card := by
  rw [mass_sum]
  calc
    _ ≤ ∑ _a ∈ S, h := by
      apply sum_le_sum
      intro a _
      have incl : ((range K).filter (fun t => a≤t ∧ t<a+h)) ⊆ Ico a (a+h) :=
        fun _ ht => mem_Ico.mpr (mem_filter.mp ht).2
      simpa using card_le_card incl
    _ = _ := by simp [Nat.mul_comm]

theorem prefix_le (S : Finset ℕ) (h x : ℕ) : h*count S x ≤ cumulative S h (x+h) := by
  let T := S.filter (· ≤ x)
  rw [mass_sum]
  calc
    _ = ∑ _a ∈ T, h := by simp [T,count,Nat.mul_comm]
    _ = ∑ a ∈ T, ((range (x+h)).filter (fun t => a ≤ t ∧ t<a+h)).card := by
      apply sum_congr rfl
      intro a ha
      have bound : a≤x := (mem_filter.mp ha).2
      have cell : ((range (x+h)).filter (fun t => a≤t ∧ t<a+h))=Ico a (a+h) := by
        ext t
        simp only [mem_filter,mem_range,mem_Ico]
        omega
      rw [cell]
      simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)

private def shifted (S : Finset ℕ) (h : ℕ) : Set ℕ := (·+h) '' (S:Set ℕ)

private theorem shift_sidon {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (h : ℕ) :
    IsSidon (shifted S h) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ he
  change (a+h)+(c+h)=(b+h)+(d+h) at he
  rcases sid a ha b hb c hc d hd (by omega) with he | he
  · exact Or.inl ⟨congrArg (·+h) he.1,congrArg (·+h) he.2⟩
  · exact Or.inr ⟨congrArg (·+h) he.1,congrArg (·+h) he.2⟩

private theorem shift_card (S : Finset ℕ) (h t : ℕ)
    (dec : DecidablePred (fun z => z ∈ shifted S h)) :
    (@Finset.filter ℕ (fun z => z ∈ shifted S h) dec (Ioc t (t+h))).card =
      (window S h t).card := by
  have eq : @Finset.filter ℕ (fun z => z ∈ shifted S h) dec (Ioc t (t+h)) =
      (window S h t).image (·+h) := by
    ext z
    simp only [mem_filter,mem_Ioc,shifted,Set.mem_image,mem_coe,mem_image,window]
    constructor
    · rintro ⟨⟨lo,hi⟩,a,ha,rfl⟩
      exact ⟨a,⟨ha,by omega,by omega⟩,rfl⟩
    · rintro ⟨a,⟨ha,lo,hi⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,a,ha,rfl⟩
  rw [eq]
  exact card_image_of_injective _ (fun _ _ he => Nat.add_right_cancel he)

private theorem square_choose (n : ℕ) : n^2=n+2*n.choose 2 := by
  cases n with
  | zero => decide
  | succ k =>
    have he := Nat.choose_succ_right_eq (k+1) 1
    simp only [Nat.choose_one_right,Nat.add_one_sub_one] at he
    nlinarith

/-- All window squares have one common triangular difference budget. -/
theorem window_square_sum {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (h K : ℕ) :
    (∑ t ∈ range K, (window S h t).card^2) ≤ h*S.card+2*h.choose 2 := by
  classical
  have pairs := SidonDoubling.sidon_window_reserve (shift_sidon sid h) h 0 (range K) ∅
    (by intros; omega) (by simp)
  simp only [shift_card,sum_empty,Nat.add_zero] at pairs
  calc
    _ = cumulative S h K+2*∑ t ∈ range K, (window S h t).card.choose 2 := by
      simp only [cumulative,square_choose,sum_add_distrib,mul_sum]
    _ ≤ _ := Nat.add_le_add (mass_le S h K) (Nat.mul_le_mul_left 2 pairs)

/-- The exact Hardy estimate for cumulative smoothing of the original
counting function. Its right side depends only on h and the number of marks. -/
theorem smoothed_hardy {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (h K : ℕ) :
    (∑ i ∈ range K, (cumulative S h (i+1):ℝ)^2/(((i:ℝ)+1)*((i:ℝ)+1+1))) ≤
      4*((h*S.card+2*h.choose 2:ℕ):ℝ) := by
  let f (k : ℕ) : ℝ := (window S h (k-1)).card
  let F (k : ℕ) : ℝ := cumulative S h k
  have zero : F 0=0 := by simp [F,cumulative]
  have step (k : ℕ) : F (k+1)=F k+f (k+1) := by
    simp only [F,f,cumulative,sum_range_succ,Nat.cast_add,Nat.add_one_sub_one]
  have hard := discrete_hardy_with_endpoint zero step K
  have last : 0≤4*(F K)^2/(2*(K:ℝ)+1) := by positivity
  have cap : (∑ i ∈ range K, f (i+1)^2)≤((h*S.card+2*h.choose 2:ℕ):ℝ) := by
    dsimp only [f]
    simp only [Nat.add_one_sub_one]
    exact_mod_cast window_square_sum sid h K
  change (∑ i ∈ range K, F (i+1)^2/(((i:ℝ)+1)*((i:ℝ)+1+1)))≤_
  linarith only [hard,cap,last]

/-- The ordinary cutoff counts, with the exact cell weights after a shift of h.
No monotonicity or interpolation hypotheses on auxiliary data are required. -/
theorem shifted_count_moment {S : Finset ℕ} (sid : IsSidon (S:Set ℕ))
    {h : ℕ} (hh : 0<h) (X Y : ℕ) :
    (∑ k ∈ Ico X Y, ((h:ℝ)*(count S k:ℝ))^2 /
      (((k:ℝ)+h)*((k:ℝ)+h+1))) ≤ 4*((h*S.card+2*h.choose 2:ℕ):ℝ) := by
  classical
  let shift (k : ℕ) := k+h-1
  let G (i : ℕ) := (cumulative S h (i+1):ℝ)^2/(((i:ℝ)+1)*((i:ℝ)+1+1))
  have succ (k : ℕ) : shift k + 1 = k+h := by dsimp [shift]; omega
  have incl : (Ico X Y).image shift ⊆ range (Y+h) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have upper := (mem_Ico.mp hk).2
    exact mem_range.mpr (by dsimp [shift]; omega)
  have row (k : ℕ) : ((h:ℝ)*(count S k:ℝ))^2 /
      (((k:ℝ)+h)*((k:ℝ)+h+1)) ≤ G (shift k) := by
    have index : (shift k:ℝ)+1=(k:ℝ)+h := by exact_mod_cast succ k
    have small : (h:ℝ)*(count S k:ℝ)≤(cumulative S h (k+h):ℝ) := by
      exact_mod_cast prefix_le S h k
    dsimp only [G]
    rw [succ k,index]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) small 2
  calc
    _ ≤ ∑ k ∈ Ico X Y, G (shift k) := sum_le_sum (fun k _ => row k)
    _ = ∑ i ∈ (Ico X Y).image shift, G i := by
      rw [sum_image]
      intro a _ b _ he
      dsimp [shift] at he
      omega
    _ ≤ ∑ i ∈ range (Y+h), G i :=
      sum_le_sum_of_subset_of_nonneg incl (by intros; dsimp [G]; positivity)
    _ ≤ _ := smoothed_hardy sid h (Y+h)

private theorem move_denominator {x k h : ℝ} (c : ℝ) (hx : 0<x) (hk : x≤k) (hh : 0<h) :
    (x*h)^2*c^2/(k*(k+1)) ≤ (x+h)^2*((h*c)^2/((k+h)*(k+h+1))) := by
  have kp := lt_of_lt_of_le hx hk
  have gap := mul_nonneg (sub_nonneg.mpr hk) hh.le
  have left : x*(k+h)≤(x+h)*k := by nlinarith only [gap]
  have right : x*(k+h+1)≤(x+h)*(k+1) := by nlinarith only [gap,hh]
  have both := mul_le_mul left right (by positivity) (by positivity)
  have res := mul_le_mul_of_nonneg_left both (sq_nonneg (h*c))
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  convert res using 1 <;> ring

/-- The exact unshifted moment. Dividing both sides by (Xh)^2 gives the
finite smoothing inequality for the actual counting function in [X,Y]. -/
theorem count_moment {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) {h X : ℕ}
    (hh : 0<h) (hx : 0<X) (Y : ℕ) :
    ((X:ℝ)*h)^2 * (∑ k ∈ Ico X Y, (count S k:ℝ)^2/((k:ℝ)*(k+1))) ≤
      4*((X:ℝ)+h)^2*((h*S.card+2*h.choose 2:ℕ):ℝ) := by
  calc
    _ = ∑ k ∈ Ico X Y, ((X:ℝ)*h)^2*(count S k:ℝ)^2/((k:ℝ)*(k+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ ∑ k ∈ Ico X Y, ((X:ℝ)+h)^2*
        (((h:ℝ)*(count S k:ℝ))^2/(((k:ℝ)+h)*((k:ℝ)+h+1))) := by
      apply sum_le_sum
      intro k hk
      have kx := (mem_Ico.mp hk).1
      exact move_denominator _ (by exact_mod_cast hx)
        (by exact_mod_cast kx) (by exact_mod_cast hh)
    _ = ((X:ℝ)+h)^2 * ∑ k ∈ Ico X Y,
        ((h:ℝ)*(count S k:ℝ))^2/(((k:ℝ)+h)*((k:ℝ)+h+1)) := by rw [mul_sum]
    _ ≤ _ := by
      have res := mul_le_mul_of_nonneg_left (shifted_count_moment sid hh X Y)
        (sq_nonneg ((X:ℝ)+h))
      linarith only [res]

end W96PeakWindowEnergy

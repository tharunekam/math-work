import QueueTerminalTranslation

noncomputable section
open scoped BigOperators
namespace WastlundQueueFactorialTranslation
open WastlundQueueBinomialTranslation WastlundQueueTerminalTranslation

theorem reverse_sum {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → M) :
    (∑ j ∈ Finset.range (d+1), f j)=∑ h ∈ Finset.range (d+1), f (d-h) := by
  apply Finset.sum_bij (fun j _ => d-j)
  · intro j hj
    exact Finset.mem_range.mpr (by omega)
  · intro j hj i hi eq
    simp only [Finset.mem_range] at hj hi
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact ⟨d-i,Finset.mem_range.mpr (by omega),by omega⟩
  · intro j hj
    simp only [Finset.mem_range] at hj
    congr 1
    omega

theorem reverse_translation (s : ℂ) (d : ℕ) (f : Seq) :
    tr s d f=∑ h ∈ Finset.range (d+1), (d.choose (d-h):ℂ)*s^h*f (d-h) := by
  rw [explicit,reverse_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have e : d-(d-h)=h := by simp only [Finset.mem_range] at hh; omega
  rw [e]

theorem geometric (η : ℝ) (hη : 0 ≤ η) (hhalf : η ≤ 1/2) (n : ℕ) :
    (∑ h ∈ Finset.range n, η^h) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ',←Finset.mul_sum,pow_zero]
    nlinarith [mul_le_mul_of_nonneg_left ih hη]

theorem term (d h : ℕ) (hle : h ≤ d) (s w : ℂ) (b η : ℝ)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (hs : ‖s‖ ≤ η*b)
    (f : Seq) (hf : ∀ j ≤ d, ‖f j‖ ≤ (j.factorial:ℝ)*b^j)
    (hw : ‖w‖ ≤ (h.factorial:ℝ)) :
    ‖(d.choose (d-h):ℂ)*s^h*(w*f (d-h))‖ ≤ ((d.factorial:ℝ)*b^d)*η^h := by
  have hj : d-h ≤ d := Nat.sub_le _ _
  have eh : d-(d-h)=h := by omega
  have hc := Nat.choose_mul_factorial_mul_factorial hj
  rw [eh] at hc
  have hreal : (d.choose (d-h):ℝ)*((d-h).factorial:ℝ)*(h.factorial:ℝ)=d.factorial := by
    exact_mod_cast hc
  have hp : b^h*b^(d-h)=b^d := by rw [←pow_add]; congr 1; omega
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ ((d.choose (d-h):ℝ)*(η*b)^h)*((h.factorial:ℝ)*((d-h).factorial*b^(d-h))) := by
      gcongr
      exact hf _ hj
    _ = ((d.choose (d-h):ℝ)*((d-h).factorial:ℝ)*(h.factorial:ℝ))*(b^h*b^(d-h))*η^h := by
      rw [mul_pow]; ring
    _ = _ := by rw [hreal,hp]

theorem shifted (d : ℕ) (s : ℂ) (b η : ℝ) (hb : 0 ≤ b)
    (hη : 0 ≤ η) (hhalf : η ≤ 1/2) (hs : ‖s‖ ≤ η*b)
    (f : Seq) (hf : ∀ j ≤ d, ‖f j‖ ≤ (j.factorial:ℝ)*b^j) :
    ‖tr s d f‖ ≤ 2*((d.factorial:ℝ)*b^d) := by
  rw [reverse_translation]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ h ∈ Finset.range (d+1), ((d.factorial:ℝ)*b^d)*η^h := by
      apply Finset.sum_le_sum
      intro h hh
      have hp : (1:ℝ) ≤ (h.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos h
      simpa using term d h (by simpa using Finset.mem_range.mp hh) s 1 b η hb hη hs f hf
        (by simpa using hp)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (geometric η hη hhalf (d+1))
        (show 0 ≤ (d.factorial:ℝ)*b^d by positivity)
      linarith

/-- At displacement h the coefficient remaining after removal of the first
variation is (1-h) times the original binomial coefficient. -/
theorem remainder_eq (d : ℕ) (s : ℂ) (f : Seq) :
    tr s (d+2) f - f (d+2) - ((d:ℂ)+2)*s*tr s (d+1) f =
    ∑ h ∈ Finset.range (d+1), ((d+2).choose ((d+2)-(h+2)):ℂ)*s^(h+2)*
      ((1-((h:ℂ)+2))*f ((d+2)-(h+2))) := by
  let D := d+2
  have hi := index_succ s (d+1) f
  have hl := linear s (1-(D:ℂ)) 1 D f (fun j => (j:ℂ)*f j)
  let g : Seq := fun j => (1-(D:ℂ)+(j:ℂ))*f j
  have he : (fun j => (1-(D:ℂ))*f j+1*((j:ℂ)*f j))=g := by funext j; dsimp [g]; ring
  rw [he] at hl
  have htr : tr s (d+2) f - f (d+2) - ((d:ℂ)+2)*s*tr s (d+1) f = tr s D g-f D := by
    dsimp [D] at hl ⊢
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hi hl
    linear_combination -hl-hi
  rw [htr,reverse_translation]
  have hc (h : ℕ) (hh : h ≤ D) : g (D-h)=(1-(h:ℂ))*f (D-h) := by
    simp only [g,Nat.cast_sub hh]; ring
  dsimp only [D]
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  have h0 := hc 0 (by omega)
  have h1 := hc 1 (by dsimp [D]; omega)
  simp only [Nat.sub_zero,Nat.cast_zero,sub_zero,one_mul] at h0
  simp only [Nat.cast_one,sub_self,zero_mul] at h1
  dsimp only [D] at h0 h1
  simp only [Nat.sub_zero,Nat.choose_self,Nat.cast_one,pow_zero,one_mul,h0,h1,mul_zero,
    add_zero,add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro h hh
  rw [hc (h+2) (by dsimp [D]; simp only [Finset.mem_range] at hh; omega)]
  dsimp only [D]
  push_cast
  ring

theorem remainder (d : ℕ) (s : ℂ) (b η : ℝ) (hb : 0 ≤ b)
    (hη : 0 ≤ η) (hhalf : η ≤ 1/2) (hs : ‖s‖ ≤ η*b)
    (f : Seq) (hf : ∀ j ≤ d+2, ‖f j‖ ≤ (j.factorial:ℝ)*b^j) :
    ‖tr s (d+2) f - f (d+2) - ((d:ℂ)+2)*s*tr s (d+1) f‖ ≤
      2*((d+2).factorial*b^(d+2))*η^2 := by
  rw [remainder_eq]
  refine (norm_sum_le _ _).trans ?_
  have hp (h : ℕ) : ‖1-((h:ℂ)+2)‖ ≤ ((h+2).factorial:ℝ) := by
    have he : (1-((h:ℂ)+2))= -((h+1:ℕ):ℂ) := by push_cast; ring
    rw [he,norm_neg,Complex.norm_natCast]
    exact_mod_cast (show h+1 ≤ (h+2).factorial by
      rw [Nat.factorial_succ]; nlinarith [Nat.factorial_pos (h+1)])
  calc
    _ ≤ ∑ h ∈ Finset.range (d+1), (((d+2).factorial:ℝ)*b^(d+2)*η^2)*η^h := by
      apply Finset.sum_le_sum
      intro h hh
      have e := term (d+2) (h+2) (by simp only [Finset.mem_range] at hh; omega) s
        (1-((h:ℂ)+2)) b η hb hη hs f hf (hp h)
      simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using e
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (geometric η hη hhalf (d+1))
        (show 0 ≤ ((d+2).factorial:ℝ)*b^(d+2)*η^2 by positivity)
      linarith

end WastlundQueueFactorialTranslation

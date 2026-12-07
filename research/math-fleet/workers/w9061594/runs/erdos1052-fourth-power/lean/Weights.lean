import Graham

/-! Sharpened prime-chain weights for the fourth-power case of Erdős 1052.
The underlying rational telescoping and sparse Mersenne tail estimates are
from S. W. Graham's Lemmas 1–2, as formalized by @julianibarz in upstream
PR 176524. The exceptional weights at 5 and 11 use the first eligible prime
successors 19 and 43. -/

namespace E1052Fourth
open Finset
open scoped BigOperators

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

def beta (p : ℕ) : ℚ :=
  if p = 5 then 4/3 else if p = 11 then 8/7 else ((p:ℚ)+1)/((p:ℚ)-1)

private theorem beta_le_B (p : ℕ) : beta p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  by_cases h : p = 5
  · subst p
    norm_num [beta]
  by_cases j : p = 11
  · subst p
    norm_num [beta]
  · simp [beta, h, j]

theorem beta_self {p : ℕ} (hp : p.Prime) (_h2 : p ≠ 2) : 1+1/(p:ℚ) ≤ beta p := by
  by_cases h : p = 5
  · subst p
    norm_num [beta]
  by_cases j : p = 11
  · subst p
    norm_num [beta]
  · simpa [beta,h,j] using one_add_le_B hp.two_le

private theorem beta_nonneg {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 0 ≤ beta p :=
  le_trans (by positivity) (beta_self hp hp2)

theorem beta_step {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : c ∣ p+1) : (1+1/(c:ℚ))*beta p ≤ beta c := by
  have gap := two_mul_le hc hc2 hp hp2 hd
  have h2 : 2 ∣ p+1 := by
    rcases hp.eq_two_or_odd with he | ho
    · exact (hp2 he).elim
    · omega
  have cap := mul_le_mul_of_nonneg_left (beta_le_B p) (by positivity : (0:ℚ) ≤ 1+1/(c:ℚ))
  refine cap.trans ?_
  by_cases h : c = 5
  · subst c
    have hmin : 19 ≤ p := by
      by_contra! hsm
      have he : p = 9 := by omega
      subst p
      norm_num at hp
    have hc := B_anti (a:=19) (by decide) hmin
    norm_num [beta] at hc ⊢
    linarith
  by_cases h' : c = 11
  · subst c
    have hmin : 43 ≤ p := by
      by_contra! hsm
      have he : p = 21 := by omega
      subst p
      norm_num at hp
    have hc := B_anti (a:=43) (by decide) hmin
    norm_num [beta] at hc ⊢
    linarith
  · simpa [beta,h,h'] using B_step hc.two_le gap

private theorem beta_three_except_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h3 : 3 ∣ p+1) (h5 : p ≠ 5) : beta p ≤ 8/7 := by
  by_cases h11 : p = 11
  · subst p
    norm_num [beta]
  have hmin : 15 ≤ p := by
    by_contra! hlt
    interval_cases p <;> norm_num at *
  have hc := B_anti (a:=15) (by decide) hmin
  norm_num at hc
  exact (beta_le_B p).trans hc

theorem three_terminal_product (C : Finset ℕ) (hc : C.card ≤ 2)
    (hpr : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ 3 ∣ p+1) :
    (∏ p ∈ C, beta p) ≤ (4/3:ℚ)*(8/7) := by
  have except (D : Finset ℕ) (hD : D ⊆ C) (h5 : 5 ∉ D) :
      (∏ p ∈ D, beta p) ≤ (8/7:ℚ)^D.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp
      exact beta_nonneg (hpr p (hD hp)).1 (hpr p (hD hp)).2.1
    · intro p hp
      obtain ⟨hprime,h2,hd⟩ := hpr p (hD hp)
      exact beta_three_except_five hprime h2 hd (fun h => h5 (h ▸ hp))
  by_cases h5 : 5 ∈ C
  · have small : (C.erase 5).card ≤ 1 := by rw [Finset.card_erase_of_mem h5]; omega
    have rest := (except (C.erase 5) (Finset.erase_subset _ _) (Finset.notMem_erase _ _)).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 8/7) small)
    rw [← Finset.mul_prod_erase C beta h5]
    norm_num [beta] at rest ⊢
    linarith
  · have both := (except C (by intro _ hx; exact hx) h5).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 8/7) hc)
    exact both.trans (by norm_num)

/-- After allocating 3 and 7 to the fourth-power branch, the only Mersenne
prime below 127 is 31. Exponents of two give geometric spacing above it. -/
theorem mersenne_terminal_product (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 3 ∧ p ≠ 7 ∧ ∃ e : ℕ, p+1 = 2^e) :
    (∏ p ∈ L, beta p) ≤ (32/30:ℚ)*(128/124) := by
  classical
  let B : ℕ → ℚ := fun p => ((p:ℚ)+1)/((p:ℚ)-1)
  have B0 (p : ℕ) (hp : p.Prime) : 0 ≤ B p := by
    have h : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
    exact div_nonneg (by linarith) (by linarith)
  have β0 (p : ℕ) (hp : p.Prime) : 0 ≤ beta p := by
    by_cases h : p = 2
    · subst p
      norm_num [beta]
    · exact beta_nonneg hp h
  refine (Finset.prod_le_prod (fun p hp => β0 p (hL p hp).1)
    (fun p _ => beta_le_B p) : (∏ p ∈ L, beta p) ≤ ∏ p ∈ L, B p).trans ?_
  have small : L.filter (fun p => p < 127) ⊆ ({31} : Finset ℕ) := by
    intro p hp
    obtain ⟨hmem,hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime,h3,h7,e,he⟩ := hL p hmem
    have hc := mersenne_small hprime he (by omega)
    exact Finset.mem_singleton.mpr (by omega)
  have first : (∏ p ∈ L.filter (fun p => p < 127), B p) ≤ 32/30 := calc
    _ ≤ ∏ p ∈ ({31}:Finset ℕ), B p := by
      apply Finset.prod_le_prod_of_subset_of_one_le small
      · intro p hp
        exact B0 p (hL p (Finset.mem_filter.mp hp).1).1
      · intro p hp _
        obtain rfl := Finset.mem_singleton.mp hp
        norm_num [B]
    _ = _ := by norm_num [B]
  let T := L.filter (fun p => ¬ p < 127)
  have low (p : ℕ) (hp : p ∈ T) : 127 ≤ p :=
    Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have gap (p : ℕ) (hp : p ∈ T) (r : ℕ) (hr : r ∈ T) (hpr : p < r) : 2*p+1 ≤ r := by
    obtain ⟨_,_,_,e,he⟩ := hL p (Finset.mem_filter.mp hp).1
    obtain ⟨_,_,_,f,hf⟩ := hL r (Finset.mem_filter.mp hr).1
    have hef : e < f := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show e+1 ≤ f by omega)
    rw [pow_succ] at hpow
    omega
  have rest : (∏ p ∈ T, B p) ≤ 128/124 :=
    (tail_bound T.card T 127 rfl (by decide) low gap).trans (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => p < 127) B]
  exact mul_le_mul first rest
    (Finset.prod_nonneg fun p hp => B0 p (hL p (Finset.mem_filter.mp hp).1).1) (by norm_num)

end E1052Fourth

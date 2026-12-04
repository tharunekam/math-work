import Mathlib

namespace OMA.CoinPeriodProfile489584

/-- The natural part of a nontrivial additive kernel is `pℕ`. -/
theorem least_positive_kernel_period (C : ℕ → Prop) (hzero : C 0)
    (hadd : ∀ a b, C a → C b → C (a+b))
    (hsub : ∀ a b, b ≤ a → C a → C b → C (a-b))
    (hex : ∃ s : ℕ, 0 < s ∧ C s) :
    ∃ p : ℕ, 0 < p ∧ C p ∧ ∀ n, C n ↔ p ∣ n := by
  classical
  let p := Nat.find hex
  have hp : 0 < p ∧ C p := Nat.find_spec hex
  refine ⟨p, hp.1, hp.2, ?_⟩
  have fromKernel (n : ℕ) : C n → p ∣ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hz : n = 0
      · simp [hz]
      · have hpn : p ≤ n := Nat.find_min' hex ⟨by omega, hn⟩
        have hd := ih (n-p) (by omega) (hsub n p hpn hn hp.2)
        have hsum := dvd_add hd (dvd_refl p)
        simpa only [Nat.sub_add_cancel hpn] using hsum
  intro n
  refine ⟨fromKernel n, ?_⟩
  rintro ⟨k, rfl⟩
  induction k with
  | zero => simpa using hzero
  | succ k ih => simpa only [Nat.mul_succ] using hadd (p*k) p ih hp.2

/-- A bounded integer sequence has a largest value still attained arbitrarily
far out. Its values eventually stay below or equal to this height. -/
theorem exists_eventual_height (g : ℕ → ℕ) (K : ℕ) (hK : ∀ n, g n ≤ K) :
    ∃ H : ℕ, (∃ A : ℕ, ∀ n ≥ A, g n ≤ H) ∧ ∀ A : ℕ, ∃ n ≥ A, g n = H := by
  classical
  have hex : ∃ h : ℕ, ∃ A : ℕ, ∀ n ≥ A, g n ≤ h := ⟨K, 0, fun n _ => hK n⟩
  let H := Nat.find hex
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ n ≥ A, g n ≤ H := Nat.find_spec hex
  refine ⟨H, ⟨A, hA⟩, ?_⟩
  intro B
  by_contra! hno
  have hlt : ∀ n ≥ max A B, g n < H := by
    intro n hn
    exact lt_of_le_of_ne (hA n ((le_max_left _ _).trans hn))
      (hno n ((le_max_right _ _).trans hn))
  have hp := hlt (max A B) le_rfl
  have hsm : ∃ a : ℕ, ∀ n ≥ a, g n ≤ H-1 :=
    ⟨max A B, fun n hn => by have := hlt n hn; omega⟩
  have hmin : H ≤ H-1 := Nat.find_min' hex hsm
  omega

/-- Bounded positive backwards steps from every late maximum give bounded
forward distance to a maximum from every late starting point. -/
theorem syndetic_of_descent (g : ℕ → ℕ) (H A B : ℕ)
    (hrec : ∀ a : ℕ, ∃ n ≥ a, g n = H)
    (hdesc : ∀ n ≥ A, g n = H → ∃ b : ℕ, 0 < b ∧ b ≤ B ∧ b ≤ n ∧ g (n-b) = H) :
    ∀ a ≥ A, ∃ j ≤ B, g (a+j) = H := by
  classical
  intro a ha
  let n := Nat.find (hrec a)
  have hn : a ≤ n ∧ g n = H := Nat.find_spec (hrec a)
  have hnear : n ≤ a+B := by
    by_contra! hfar
    obtain ⟨b, hb, hbB, hbn, htop⟩ := hdesc n (ha.trans hn.1) hn.2
    have hmin : n ≤ n-b := Nat.find_min' (hrec a) ⟨by omega, htop⟩
    omega
  refine ⟨n-a, by omega, ?_⟩
  have he : a+(n-a)=n := by omega
  simpa only [he] using hn.2

/-- If a rank rise forces the appended denomination to occur in an optimizer,
more test denominations than the support size give backwards descent. -/
theorem descent_of_omitted_coin (g : ℕ → ℕ) (tags : ℕ → Finset ℕ)
    (steps : Finset ℕ) (K H A B : ℕ) (hcount : K < steps.card)
    (htags : ∀ n, (tags n).card ≤ K)
    (hstep : ∀ s ∈ steps, 0 < s ∧ s ≤ B)
    (hmax : ∀ n ≥ A, g n ≤ H)
    (hforce : ∀ n s, s ∈ steps → s ≤ n → g (n-s) < g n → s ∈ tags n) :
    ∀ n ≥ A+B, g n = H → ∃ b : ℕ, 0 < b ∧ b ≤ B ∧ b ≤ n ∧ g (n-b) = H := by
  intro n hn hg
  have hnot : ¬steps ⊆ tags n := fun ht => by
    have := (Finset.card_le_card ht).trans (htags n)
    omega
  have hex : ∃ b ∈ steps, b ∉ tags n := by
    by_contra! hall
    exact hnot hall
  obtain ⟨b, hb, hmiss⟩ := hex
  obtain ⟨hbpos, hbB⟩ := hstep b hb
  have hbn : b ≤ n := by omega
  have hlower : ¬g (n-b) < g n := fun h => hmiss (hforce n b hb hbn h)
  have hupper := hmax (n-b) (by omega)
  exact ⟨b, hbpos, hbB, hbn, by omega⟩

/-- Infrequent step failures along some arbitrarily long prefixes. -/
def RareFailures (f : ℕ → ℕ) (p : ℕ) : Prop :=
  ∀ B : ℕ, 0 < B → ∃ N : ℕ, 2*B ≤ N ∧
    2*B*((Finset.range N).filter (fun n => f (n+p) ≠ f n)).card < N

/-- Counting unit-sized changes converts small Cesàro sums into sparse failures. -/
theorem rareFailures_of_small_sums (f : ℕ → ℕ) (p : ℕ)
    (hsmall : ∀ B : ℕ, 0 < B → ∃ N : ℕ, 2*B ≤ N ∧
      (2*(B:ℝ))*(∑ n ∈ Finset.range N, |(f (n+p):ℝ)-(f n:ℝ)|) < (N:ℝ)) :
    RareFailures f p := by
  classical
  intro B hB
  obtain ⟨N, hN, hval⟩ := hsmall B hB
  let bad := (Finset.range N).filter (fun n => f (n+p) ≠ f n)
  have hcount : (bad.card:ℝ) ≤ ∑ n ∈ Finset.range N, |(f (n+p):ℝ)-(f n:ℝ)| := by
    calc
      (bad.card:ℝ) = ∑ _n ∈ bad, (1:ℝ) := by simp
      _ ≤ ∑ n ∈ bad, |(f (n+p):ℝ)-(f n:ℝ)| := by
        apply Finset.sum_le_sum
        intro n hn
        have hne : f (n+p) ≠ f n := (Finset.mem_filter.mp hn).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hi : f (n+p)+1 ≤ f n := by omega
          have hr : (f (n+p):ℝ)+1 ≤ (f n:ℝ) := by exact_mod_cast hi
          rw [abs_of_nonpos (by linarith : (f (n+p):ℝ)-(f n:ℝ) ≤ 0)]
          linarith
        · have hi : f n+1 ≤ f (n+p) := by omega
          have hr : (f n:ℝ)+1 ≤ (f (n+p):ℝ) := by exact_mod_cast hi
          rw [abs_of_nonneg (by linarith : 0 ≤ (f (n+p):ℝ)-(f n:ℝ))]
          linarith
      _ ≤ ∑ n ∈ Finset.range N, |(f (n+p):ℝ)-(f n:ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  refine ⟨N, hN, ?_⟩
  have hh := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcount (show (0:ℝ) ≤ 2*B by positivity)) hval
  change 2*B*bad.card < N
  exact_mod_cast hh

private theorem block_lower_bound (P : ℕ → Prop) [DecidablePred P]
    (B N : ℕ) (hhit : ∀ t : ℕ, ∃ j < B, P (t+j)) :
    N / B ≤ ((Finset.range N).filter P).card := by
  classical
  choose pick hpick using hhit
  let F : Fin (N/B) → ↥((Finset.range N).filter P) := fun i =>
    ⟨i.val*B + pick (i.val*B), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have hlt := (hpick (i.val*B)).1
      have hle := Nat.mul_le_mul_right B (show i.val+1 ≤ N/B from i.isLt)
      have hdiv := Nat.div_mul_le_self N B
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega), (hpick _).2⟩⟩
  have hinj : Function.Injective F := by
    intro i j h
    have heq : i.val*B + pick (i.val*B) = j.val*B + pick (j.val*B) := congrArg Subtype.val h
    have hi := (hpick (i.val*B)).1
    have hj := (hpick (j.val*B)).1
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · have hh := Nat.mul_le_mul_right B (show i.val+1 ≤ j.val from hlt)
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega
    · exact he
    · have hh := Nat.mul_le_mul_right B (show j.val+1 ≤ i.val from hgt)
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega
  simpa using Fintype.card_le_of_injective F hinj

theorem long_flat_windows (f : ℕ → ℕ) (p : ℕ) (hrare : RareFailures f p) (B : ℕ) :
    ∃ t : ℕ, ∀ j < B, f (t+j+p) = f (t+j) := by
  classical
  by_cases hb : B = 0
  · exact ⟨0, by simp [hb]⟩
  by_contra! hhit
  obtain ⟨N, hN, hn⟩ := hrare B (by omega)
  have hcount := block_lower_bound (fun n => f (n+p) ≠ f n) B N hhit
  have hmul := Nat.mul_le_mul_right (2*B) hcount
  have hmod := Nat.mod_lt N (by omega : 0 < B)
  have hdiv := Nat.div_add_mod N B
  have hident : (N/B)*(2*B) = 2*(B*(N/B)) := by ring
  have hcomm : ((Finset.range N).filter (fun n => f (n+p) ≠ f n)).card*(2*B) =
      2*B*((Finset.range N).filter (fun n => f (n+p) ≠ f n)).card := Nat.mul_comm _ _
  rw [hident, hcomm] at hmul
  omega

private theorem nearby_multiple (a d : ℕ) (hd : 0 < d) :
    ∃ j : ℕ, a ≤ j*d ∧ j*d ≤ a+d := by
  refine ⟨a/d+1, ?_, ?_⟩ <;>
    have h₁ := Nat.mod_lt a hd <;> have h₂ := Nat.div_add_mod a d <;>
    have h₃ := Nat.div_mul_le_self a d <;>
    rw [Nat.add_mul, Nat.one_mul] <;> rw [Nat.mul_comm d (a/d)] at h₂ <;> omega

/-- On class zero, a very long flat window contradicts a full low arithmetic
progression when the maximum is attained at bounded distance. -/
theorem no_submaximal_progression (f : ℕ → ℕ) (p H A B : ℕ) (hp : 0 < p)
    (hrare : RareFailures f p)
    (htop : ∀ a ≥ A, ∃ j ≤ B, f (p*(a+j)) = H)
    (u d : ℕ) (hd : 0 < d) : ¬∀ j : ℕ, f (p*(u+j*d)) < H := by
  intro hlow
  let L := A+B+u+d+2
  obtain ⟨t, hflat⟩ := long_flat_windows f p hrare ((L+1)*p)
  obtain ⟨b, htb, hbt⟩ := nearby_multiple t p hp
  obtain ⟨v, hvB, hv⟩ := htop (b+A) (by omega)
  obtain ⟨j, hjb, hjb'⟩ := nearby_multiple b d hd
  have hconst (i : ℕ) (hi : i ≤ L) : f (p*(b+i)) = f (p*b) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hbase : t ≤ p*(b+i) := by
        rw [Nat.mul_add, Nat.mul_comm p b]
        omega
      have hmult := Nat.mul_le_mul_right p (show i+1 ≤ L from hi)
      rw [Nat.add_mul, Nat.one_mul] at hmult
      have hwin : p*(b+i)-t < (L+1)*p := by
        rw [Nat.mul_add, Nat.mul_comm p b, Nat.mul_comm p i, Nat.add_mul, Nat.one_mul]
        omega
      have he := hflat (p*(b+i)-t) hwin
      have hloc : t+(p*(b+i)-t)=p*(b+i) := by omega
      rw [hloc] at he
      have hstep : p*(b+(i+1)) = p*(b+i)+p := by ring
      rw [hstep, he]
      exact ih (by omega)
  have h1 := hconst (A+v) (by dsimp [L]; omega)
  have h2 := hconst (u+j*d-b) (by dsimp [L]; omega)
  have he : b+(u+j*d-b)=u+j*d := by omega
  rw [he] at h2
  rw [Nat.add_assoc] at hv
  have hl := hlow j
  omega

end OMA.CoinPeriodProfile489584

#print axioms OMA.CoinPeriodProfile489584.least_positive_kernel_period
#print axioms OMA.CoinPeriodProfile489584.exists_eventual_height
#print axioms OMA.CoinPeriodProfile489584.syndetic_of_descent
#print axioms OMA.CoinPeriodProfile489584.descent_of_omitted_coin
#print axioms OMA.CoinPeriodProfile489584.rareFailures_of_small_sums
#print axioms OMA.CoinPeriodProfile489584.long_flat_windows
#print axioms OMA.CoinPeriodProfile489584.no_submaximal_progression

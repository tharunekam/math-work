import Mathlib

namespace OMA.CoinFiniteKernel489584

/-- The natural-number restriction of a translation-invariant pseudometric. -/
structure AdditiveDistance where
  dist : ℕ → ℕ → ℝ
  nonneg : ∀ x y, 0 ≤ dist x y
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  shift : ∀ x y t, dist (x + t) (y + t) = dist x y

def Supported (S : Set ℕ) (T : Multiset ℕ) : Prop := ∀ a ∈ T, a ∈ S

def Reach (D : AdditiveDistance) (S : Set ℕ) (h n : ℕ) : Prop :=
  ∃ T : Multiset ℕ, Supported S T ∧ T.card ≤ h ∧ D.dist n T.sum = 0

private theorem positive_gap_on_segment (g : ℕ → ℝ) (hn : ∀ n, 0 ≤ g n) (m : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ n ≤ m, g n = 0 ∨ e ≤ g n := by
  induction m with
  | zero =>
    by_cases hz : g 0 = 0
    · refine ⟨1, by norm_num, ?_⟩
      intro n h
      have hzero : n = 0 := by omega
      subst n
      exact Or.inl hz
    · refine ⟨g 0, lt_of_le_of_ne (hn 0) (Ne.symm hz), ?_⟩
      intro n h
      have hzero : n = 0 := by omega
      subst n
      exact Or.inr le_rfl
  | succ m ih =>
    obtain ⟨e, he, hg⟩ := ih
    by_cases hz : g (m+1) = 0
    · refine ⟨e, he, ?_⟩
      intro n hn'
      by_cases h : n = m+1
      · exact Or.inl (by simpa only [h] using hz)
      · exact hg n (by omega)
    · refine ⟨min e (g (m+1)), lt_min he (lt_of_le_of_ne (hn _) (Ne.symm hz)), ?_⟩
      intro n hn'
      by_cases h : n = m+1
      · exact Or.inr (by simpa [h] using min_le_right e (g (m+1)))
      · exact (hg n (by omega)).imp_right (fun h' => (min_le_left _ _).trans h')

private theorem sum_le_card_mul (T : Multiset ℕ) (K : ℕ)
    (hb : ∀ x ∈ T, x ≤ K) : T.sum ≤ T.card * K := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    have ha := hb a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hb x (Multiset.mem_cons.mpr (Or.inr hx)))
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
    omega

/-- A point with no representative of length below `h` is isolated from the
other classes represented by at most `h` summands. -/
theorem isolated_at_rank (D : AdditiveDistance) (S : Set ℕ)
    (htail : ∀ e : ℝ, 0 < e → ∃ K : ℕ, ∀ s ∈ S, K ≤ s → D.dist 0 s < e)
    (x h : ℕ)
    (hno : ∀ T : Multiset ℕ, Supported S T → T.card < h → D.dist x T.sum ≠ 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ T : Multiset ℕ, Supported S T → T.card ≤ h →
      D.dist x T.sum = 0 ∨ e ≤ D.dist x T.sum := by
  induction h with
  | zero =>
    obtain ⟨e, he, hg⟩ := positive_gap_on_segment (D.dist x) (D.nonneg x) 0
    refine ⟨e, he, ?_⟩
    intro T _ hc
    have hT : T = 0 := Multiset.card_eq_zero.mp (by omega)
    subst T
    simpa using hg 0 (by omega)
  | succ h ih =>
    obtain ⟨e, he, hiso⟩ := ih (fun T hT hc => hno T hT (by omega))
    obtain ⟨K, hK⟩ := htail (e/2) (by linarith)
    obtain ⟨b, hb, hbounded⟩ := positive_gap_on_segment (D.dist x) (D.nonneg x) ((h+1)*K)
    refine ⟨min b (e/2), lt_min hb (by linarith), ?_⟩
    intro T hT hc
    by_cases hlarge : ∃ s ∈ T, K ≤ s
    · obtain ⟨s, hs, hKs⟩ := hlarge
      have hsS := hT s hs
      obtain ⟨U, hU⟩ := Multiset.exists_cons_of_mem hs
      subst T
      have hcU : U.card ≤ h := by simpa only [Multiset.card_cons, Nat.succ_le_succ_iff] using hc
      have hsU : Supported S U := fun a ha => hT a (Multiset.mem_cons.mpr (Or.inr ha))
      have hpos := (hiso U hsU hcU).resolve_left (hno U hsU (by omega))
      have hrem : D.dist (s + U.sum) U.sum = D.dist 0 s := by
        calc
          D.dist (s + U.sum) U.sum = D.dist s 0 := by simpa using D.shift s 0 U.sum
          _ = D.dist 0 s := D.symm _ _
      have htri := D.triangle x (s + U.sum) U.sum
      rw [hrem] at htri
      have hsml := hK s hsS hKs
      right
      simp only [Multiset.sum_cons]
      exact (min_le_right _ _).trans (by linarith)
    · have hall : ∀ s ∈ T, s ≤ K := by
        intro s hs
        by_contra! hgt
        exact hlarge ⟨s, hs, by omega⟩
      have ht := (sum_le_card_mul T K hall).trans (Nat.mul_le_mul_right K hc)
      exact (hbounded T.sum ht).imp_right (fun h' => (min_le_left _ _).trans h')

/-- A bounded additive basis modulo a translation-invariant distance whose
denomination distances tend to zero has all large denominations in the kernel. -/
theorem eventually_coins_in_kernel (D : AdditiveDistance) (S : Set ℕ)
    (htail : ∀ e : ℝ, 0 < e → ∃ K : ℕ, ∀ s ∈ S, K ≤ s → D.dist 0 s < e)
    (hcover : ∃ H : ℕ, ∀ n, Reach D S H n) :
    ∃ K : ℕ, ∀ s ∈ S, K ≤ s → D.dist 0 s = 0 := by
  classical
  let L := Nat.find hcover
  have hL : ∀ n, Reach D S L n := Nat.find_spec hcover
  cases hval : L with
  | zero =>
    refine ⟨0, ?_⟩
    intro s _ _
    obtain ⟨T, _, hc, hd⟩ := hL s
    have hT : T = 0 := Multiset.card_eq_zero.mp (by omega)
    subst T
    simpa [D.symm 0 s] using hd
  | succ h =>
    have hnot : ¬ ∀ n, Reach D S h n := by
      intro hsmall
      have hm : L ≤ h := Nat.find_min' hcover hsmall
      omega
    push_neg at hnot
    obtain ⟨x, hx⟩ := hnot
    have hno (T : Multiset ℕ) (hT : Supported S T) (hc : T.card < h+1) :
        D.dist x T.sum ≠ 0 := fun hd => hx ⟨T, hT, by omega, hd⟩
    obtain ⟨e, he, hiso⟩ := isolated_at_rank D S htail x (h+1) hno
    obtain ⟨K, hK⟩ := htail e he
    refine ⟨K, ?_⟩
    intro s hs hKs
    obtain ⟨T, hT, hc, hd⟩ := hL (x+s)
    have hzero : D.dist T.sum (x+s) = 0 := (D.symm _ _).trans hd
    have hdist : D.dist x T.sum = D.dist x (x+s) := by
      have h₁ := D.triangle x (x+s) T.sum
      have h₂ := D.triangle x T.sum (x+s)
      linarith
    have hshift : D.dist x (x+s) = D.dist 0 s := by
      simpa [Nat.add_comm s x] using D.shift 0 s x
    have h := hiso T hT (by omega)
    rw [hdist, hshift] at h
    exact h.resolve_right (not_le.mpr (hK s hs hKs))

end OMA.CoinFiniteKernel489584

#print axioms OMA.CoinFiniteKernel489584.isolated_at_rank
#print axioms OMA.CoinFiniteKernel489584.eventually_coins_in_kernel

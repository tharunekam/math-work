import Mathlib

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.NormCast

namespace OMA.S_mo_489584

/-- `M` is a representation of `n` as a sum of elements of `S`. -/
def IsRep (S : Set ℕ) (n : ℕ) (M : Multiset ℕ) : Prop :=
  (∀ x ∈ M, x ∈ S) ∧ M.sum = n

/-- Every positive integer has an SSR, unique up to permutation. -/
def UniqueSSR (S : Set ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ M : Multiset ℕ, IsRep S n M ∧
    (∀ M' : Multiset ℕ, IsRep S n M' → Multiset.card M ≤ Multiset.card M') ∧
    (∀ M' : Multiset ℕ, IsRep S n M' → Multiset.card M' = Multiset.card M → M' = M)

end OMA.S_mo_489584


/-!
# A maximum principle for unique shortest coin representations

Candidate formalization of the independently reviewed argument in
`coin/theory/STRUCTURAL_BRIDGES.md` and `coin/formal/STRUCTURAL_REVIEW.md`.

This file proves auxiliary statements with their hypotheses explicit. In
particular, the final dissociation theorem ASSUMES unbounded shortest lengths;
deriving that hypothesis in MO 489584 is still missing. No root solution or
checker acceptance is claimed. This candidate must be typechecked when the
shared runtime becomes available.
-/

namespace OMA.CoinMaximum489584

open OMA.S_mo_489584

/-- Integer-valued score, so negative values are not truncated. -/
def score (f : ℕ → ℕ) (L n : ℕ) : ℤ := (L : ℤ) * (f n : ℤ) - (n : ℤ)

theorem score_le_iff (f : ℕ → ℕ) (L u v : ℕ) :
    score f L u ≤ score f L v ↔ L * f u + v ≤ L * f v + u := by
  constructor
  · intro h
    have hc : (L : ℤ) * (f u : ℤ) + (v : ℤ) ≤
        (L : ℤ) * (f v : ℤ) + (u : ℤ) := by
      dsimp [score] at h
      omega
    exact_mod_cast hc
  · intro h
    have hc : (L : ℤ) * (f u : ℤ) + (v : ℤ) ≤
        (L : ℤ) * (f v : ℤ) + (u : ℤ) := by exact_mod_cast h
    dsimp [score]
    omega

/-- An explicit cutoff beyond which the score is negative. -/
theorem score_negative_after_cutoff {f : ℕ → ℕ} {L b : ℕ}
    (hbL : L < b) (hbound : ∀ n : ℕ, f n ≤ n / b + (b - 1))
    {n : ℕ} (hn : b * (L * (b - 1) + 1) ≤ n) : score f L n < 0 := by
  have hb : 0 < b := by omega
  have hq : L * (b - 1) + 1 ≤ n / b := by
    apply (Nat.le_div_iff_mul_le hb).2
    calc
      (L * (b - 1) + 1) * b = b * (L * (b - 1) + 1) := Nat.mul_comm _ _
      _ ≤ n := hn
  have hprod := Nat.mul_le_mul_left L (hbound n)
  have hmore := Nat.mul_le_mul_right (n / b) (show L + 1 ≤ b by omega)
  have hdiv := Nat.div_add_mod n b
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at hprod hmore
  have hstrict : L * f n < n := by omega
  have hcast : (L : ℤ) * (f n : ℤ) < (n : ℤ) := by exact_mod_cast hstrict
  dsimp [score]
  omega

/-- Sublinear comparison with one denomination larger than L is enough for a
global score maximum; the proof searches an explicit finite interval. -/
theorem score_has_maximum_of_bound {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (L b : ℕ) (hbL : L < b) (hbound : ∀ n : ℕ, f n ≤ n / b + (b - 1)) :
    ∃ N : ℕ, ∀ n : ℕ, score f L n ≤ score f L N := by
  classical
  let T := b * (L * (b - 1) + 1)
  have hT : 0 < T := Nat.mul_pos (by omega) (by omega)
  have hnonempty : (Finset.range T).Nonempty := ⟨0, Finset.mem_range.mpr hT⟩
  obtain ⟨N, _hN, hmax⟩ := (Finset.range T).exists_max_image (score f L) hnonempty
  have hzero : 0 ≤ score f L N := by
    have hz := hmax 0 (Finset.mem_range.mpr hT)
    simpa [score, hf0] using hz
  refine ⟨N, ?_⟩
  intro n
  by_cases hn : n < T
  · exact hmax n (Finset.mem_range.mpr hn)
  · have hnegative := score_negative_after_cutoff hbL hbound (show T ≤ n by omega)
    exact hnegative.le.trans hzero

theorem score_has_maximum {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hslow : ∀ L : ℕ, ∃ b : ℕ, L < b ∧ ∀ n : ℕ, f n ≤ n / b + (b - 1))
    (L : ℕ) : ∃ N : ℕ, ∀ n : ℕ, score f L n ≤ score f L N := by
  obtain ⟨b, hbL, hbound⟩ := hslow L
  exact score_has_maximum_of_bound hf0 L b hbL hbound

/-- At a score maximum, a permissible positive backward coin step decreases
the shortest length by exactly one. -/
theorem predecessor_length_at_maximum {f : ℕ → ℕ} {L N s : ℕ}
    (hs : 0 < s) (hsN : s ≤ N)
    (hmax : ∀ n : ℕ, score f L n ≤ score f L N)
    (hstep : f N ≤ f (N - s) + 1) : f (N - s) + 1 = f N := by
  have hm := (score_le_iff f L (N - s) N).mp (hmax (N - s))
  have hlt : f (N - s) < f N := by
    by_contra! hge
    have hmul := Nat.mul_le_mul_left L hge
    omega
  omega

/-- If f is unbounded, score maxima can be placed beyond every prescribed
bound. The chosen positive coefficient is L=u+1. -/
theorem arbitrarily_large_score_maxima {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hslow : ∀ L : ℕ, ∃ b : ℕ, L < b ∧ ∀ n : ℕ, f n ≤ n / b + (b - 1))
    (hunbounded : ∀ K : ℕ, ∃ u : ℕ, K < f u) (A : ℕ) :
    ∃ L N : ℕ, 0 < L ∧ A < N ∧ ∀ n : ℕ, score f L n ≤ score f L N := by
  classical
  obtain ⟨t, _ht, hK⟩ := (Finset.range (A + 1)).exists_max_image f
    ⟨0, by simp⟩
  obtain ⟨u, hu⟩ := hunbounded (f t)
  let L := u + 1
  obtain ⟨N, hN⟩ := score_has_maximum hf0 hslow L
  have hAN : A < N := by
    by_contra! hsmall
    have hNt := hK N (Finset.mem_range.mpr (by omega))
    have hmul := Nat.mul_le_mul_left L (show f N + 1 ≤ f u by omega)
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    have hscore := (score_le_iff f L u N).mp (hN u)
    have hLu : u < L := by dsimp [L]; omega
    omega
  exact ⟨L, N, by dsimp [L]; omega, hAN, hN⟩

/-- A shortest representation, with uniqueness supplied separately. -/
def IsShortest (S : Set ℕ) (n : ℕ) (M : Multiset ℕ) : Prop :=
  IsRep S n M ∧ ∀ T : Multiset ℕ, IsRep S n T → M.card ≤ T.card

theorem shortest_zero_card {S : Set ℕ} {M : Multiset ℕ}
    (h : IsShortest S 0 M) : M.card = 0 := by
  have hempty : IsRep S 0 (0 : Multiset ℕ) := by simp [IsRep]
  have hc := h.2 0 hempty
  simpa using hc

theorem shortest_unique {S : Set ℕ} (hu : UniqueSSR S) {n : ℕ}
    {L R : Multiset ℕ} (hL : IsShortest S n L) (hR : IsShortest S n R) : L = R := by
  by_cases hn : n = 0
  · subst n
    have hLc := shortest_zero_card hL
    have hRc := shortest_zero_card hR
    exact (Multiset.card_eq_zero.mp hLc).trans (Multiset.card_eq_zero.mp hRc).symm
  · obtain ⟨M, hM, hmin, huniq⟩ := hu n (by omega)
    have hLM : L.card = M.card := Nat.le_antisymm (hL.2 M hM) (hmin L hL.1)
    have hRM : R.card = M.card := Nat.le_antisymm (hR.2 M hM) (hmin R hR.1)
    exact (huniq L hL.1 hLM).trans (huniq R hR.1 hRM).symm

theorem shortest_part {S : Set ℕ} {n : ℕ} {U V : Multiset ℕ}
    (h : IsShortest S n (U + V)) : IsShortest S U.sum U := by
  refine ⟨⟨fun x hx => h.1.1 x (Multiset.mem_add.mpr (Or.inl hx)), rfl⟩, ?_⟩
  intro T hT
  have hTV : IsRep S n (T + V) := by
    constructor
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact hT.1 x hx
      · exact h.1.1 x (Multiset.mem_add.mpr (Or.inr hx))
    · calc
        (T + V).sum = U.sum + V.sum := by rw [Multiset.sum_add, hT.2]
        _ = n := by simpa only [Multiset.sum_add] using h.1.2
  have hc := h.2 (T + V) hTV
  simp only [Multiset.card_add] at hc
  omega

theorem shortest_submultiset {S : Set ℕ} {n : ℕ} {R U : Multiset ℕ}
    (hR : IsShortest S n R) (hUR : U ≤ R) : IsShortest S U.sum U := by
  obtain ⟨V, hV⟩ := Multiset.le_iff_exists_add.mp hUR
  rw [hV] at hR
  exact shortest_part hR

/-- Appending a coin to an optimum gives the needed one-step length bound. -/
theorem coins_mem_at_score_maximum {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    {L N : ℕ}
    (hmax : ∀ n : ℕ, score (fun j => (R j).card) L n ≤
      score (fun j => (R j).card) L N) :
    ∀ s ∈ S, s ≤ N → s ∈ R N := by
  intro s hs hsN
  let T := s ::ₘ R (N - s)
  have hT : IsRep S N T := by
    constructor
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact hs
      · exact (hR (N - s)).1.1 a ha
    · dsimp [T]
      rw [Multiset.sum_cons, (hR (N - s)).1.2]
      omega
  have hstep : (R N).card ≤ (R (N - s)).card + 1 := by
    simpa only [T, Multiset.card_cons] using (hR N).2 T hT
  have he := predecessor_length_at_maximum (hpos s hs) hsN hmax hstep
  have hcard : T.card = (R N).card := by simpa only [T, Multiset.card_cons] using he
  have hshortT : IsShortest S N T := by
    refine ⟨hT, ?_⟩
    intro U hU
    rw [hcard]
    exact (hR N).2 U hU
  have hsame := shortest_unique hu hshortT (hR N)
  rw [← hsame]
  exact Multiset.mem_cons_self s _

/-- A coin b and the coin 1 give the comparison bound required by the
arithmetic maximum principle. -/
theorem shortest_length_coin_bound {S : Set ℕ} (h1 : 1 ∈ S)
    {b : ℕ} (hb : b ∈ S) (hbpos : 0 < b)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n)) (n : ℕ) :
    (R n).card ≤ n / b + (b - 1) := by
  let T := Multiset.replicate (n / b) b + Multiset.replicate (n % b) 1
  have hT : IsRep S n T := by
    constructor
    · intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · obtain rfl := Multiset.eq_of_mem_replicate ha
        exact hb
      · obtain rfl := Multiset.eq_of_mem_replicate ha
        exact h1
    · dsimp [T]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul,
        Nat.cast_id, Nat.mul_one]
      simpa only [Nat.mul_comm] using Nat.div_add_mod n b
  have hc := (hR n).2 T hT
  have hm := Nat.mod_lt n hbpos
  simp only [T, Multiset.card_add, Multiset.card_replicate] at hc
  omega

/-- Every finite collection of coins occurs in one shortest representation,
provided shortest lengths are unbounded. -/
theorem common_shortest_of_unbounded_length {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a) (h1 : 1 ∈ S)
    (hSunbounded : ∀ K : ℕ, ∃ b ∈ S, K < b) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (hlength : ∀ K : ℕ, ∃ n : ℕ, K < (R n).card)
    (F : Finset ℕ) (hF : ∀ a ∈ F, a ∈ S) :
    ∃ (N : ℕ) (M : Multiset ℕ), IsShortest S N M ∧ ∀ a ∈ F, a ∈ M := by
  have hf0 : (R 0).card = 0 := shortest_zero_card (hR 0)
  have hslow : ∀ L : ℕ, ∃ b : ℕ, L < b ∧
      ∀ n : ℕ, (R n).card ≤ n / b + (b - 1) := by
    intro L
    obtain ⟨b, hb, hbL⟩ := hSunbounded L
    exact ⟨b, hbL, shortest_length_coin_bound h1 hb (hpos b hb) R hR⟩
  obtain ⟨L, N, _hL, hFN, hmax⟩ := arbitrarily_large_score_maxima hf0 hslow hlength F.val.sum
  refine ⟨N, R N, hR N, ?_⟩
  intro a ha
  apply coins_mem_at_score_maximum hpos hu R hR hmax a (hF a ha)
  have haF : a ∈ F.val := by simpa using ha
  exact (Multiset.le_sum_of_mem haF).trans hFN.le

/-- The unbounded-length structural bridge. This is not the root theorem:
unbounded shortest lengths are an explicit additional hypothesis. -/
theorem distinct_subset_sums_of_unbounded_length {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a) (h1 : 1 ∈ S)
    (hSunbounded : ∀ K : ℕ, ∃ b ∈ S, K < b) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (hlength : ∀ K : ℕ, ∃ n : ℕ, K < (R n).card)
    (A B : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S) (hB : ∀ b ∈ B, b ∈ S)
    (hsum : A.val.sum = B.val.sum) : A = B := by
  have hAB : ∀ a ∈ A ∪ B, a ∈ S := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hA a ha
    · exact hB a ha
  obtain ⟨N, M, hM, hcontains⟩ :=
    common_shortest_of_unbounded_length hpos h1 hSunbounded hu R hR hlength (A ∪ B) hAB
  have hAM : A.val ≤ M := by
    apply (Multiset.le_iff_subset A.nodup).2
    intro a ha
    exact hcontains a (Finset.mem_union_left B (by simpa using ha))
  have hBM : B.val ≤ M := by
    apply (Multiset.le_iff_subset B.nodup).2
    intro b hb
    exact hcontains b (Finset.mem_union_right A (by simpa using hb))
  have hshortA := shortest_submultiset hM hAM
  have hshortB := shortest_submultiset hM hBM
  apply Finset.val_injective
  exact shortest_unique hu (by simpa only [hsum] using hshortA) hshortB

end OMA.CoinMaximum489584

#print axioms OMA.CoinMaximum489584.score_has_maximum
#print axioms OMA.CoinMaximum489584.coins_mem_at_score_maximum
#print axioms OMA.CoinMaximum489584.distinct_subset_sums_of_unbounded_length

/-!
# A quantitative bound from an explicit squarefree shortening

The preceding checked maximum-principle body is preserved verbatim. The new
statements below keep the shortening witness and the bound on the finite
initial interval explicit. Neither statement assumes or proves the missing
gap-versus-length implication in the registered root problem.
-/

namespace OMA.CoinMaximum489584

open OMA.S_mo_489584

/-- If a finite set of coins admits a strictly shorter representation of its
sum, no score maximizer can reach an upper bound for all coins in that set. -/
theorem score_maximum_below_of_shortening {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (T : Finset ℕ) (hT : ∀ a ∈ T, a ∈ S)
    (A : ℕ) (hsmall : ∀ a ∈ T, a ≤ A)
    (U : Multiset ℕ) (hU : IsRep S T.val.sum U) (hshorter : U.card < T.card)
    {L N : ℕ}
    (hmax : ∀ n : ℕ, score (fun j => (R j).card) L n ≤
      score (fun j => (R j).card) L N) : N < A := by
  by_contra! hAN
  have hTR : T.val ≤ R N := by
    apply (Multiset.le_iff_subset T.nodup).2
    intro a ha
    have haT : a ∈ T := by simpa using ha
    exact coins_mem_at_score_maximum hpos hu R hR hmax a (hT a haT)
      ((hsmall a haT).trans hAN)
  have hminimal := shortest_submultiset (hR N) hTR
  have hle := hminimal.2 U hU
  change T.card ≤ U.card at hle
  omega

/-- An explicit squarefree shortening upgrades any bound on shortest lengths
below A to the same bound at every nonnegative total. The set must be unbounded
so that each score function has a maximum. The witness U and the finite-interval
bound remain assumptions; this is an auxiliary implication, not a root solution. -/
theorem global_length_bound_of_shortening {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a) (h1 : 1 ∈ S)
    (hSunbounded : ∀ B : ℕ, ∃ b ∈ S, B < b) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (T : Finset ℕ) (hT : ∀ a ∈ T, a ∈ S)
    (A : ℕ) (hsmall : ∀ a ∈ T, a ≤ A)
    (U : Multiset ℕ) (hU : IsRep S T.val.sum U) (hshorter : U.card < T.card)
    (K : ℕ) (hprefix : ∀ n : ℕ, n < A → (R n).card ≤ K) :
    ∀ n : ℕ, (R n).card ≤ K := by
  have hf0 : (R 0).card = 0 := shortest_zero_card (hR 0)
  have hslow : ∀ L : ℕ, ∃ b : ℕ, L < b ∧
      ∀ n : ℕ, (R n).card ≤ n / b + (b - 1) := by
    intro L
    obtain ⟨b, hb, hbL⟩ := hSunbounded L
    exact ⟨b, hbL, shortest_length_coin_bound h1 hb (hpos b hb) R hR⟩
  intro n
  obtain ⟨N, hmax⟩ := score_has_maximum hf0 hslow (n + 1)
  have hNA := score_maximum_below_of_shortening hpos hu R hR T hT A hsmall
    U hU hshorter hmax
  have hNK := hprefix N hNA
  by_contra! hKn
  have hmul := Nat.mul_le_mul_left (n + 1)
    (show (R N).card + 1 ≤ (R n).card by omega)
  simp only [Nat.mul_add, Nat.mul_one] at hmul
  have hscore := (score_le_iff (fun j => (R j).card) (n + 1) n N).mp (hmax n)
  omega

end OMA.CoinMaximum489584

#print axioms OMA.CoinMaximum489584.score_maximum_below_of_shortening
#print axioms OMA.CoinMaximum489584.global_length_bound_of_shortening


/-!
# A binary prefix and one extra denomination force bounded shortest length

This extension constructs binary representations by induction, then applies the
checked explicit-shortening theorem with threshold A = 2^k. Its final interface
accepts exactly the relevant outputs of R1.least_departure. The proof does not
assume the leastness or k >= 3 properties, since they are not needed here.
No conclusion about bounded denomination gaps or the full root is asserted.
-/

namespace OMA.CoinMaximum489584

open OMA.S_mo_489584

/-- Every n below 2^k has a squarefree representation using at most k powers
of two, all with exponent strictly below k. -/
theorem exists_binary_finset (k n : ℕ) (hn : n < 2 ^ k) :
    ∃ T : Finset ℕ, (∀ a ∈ T, ∃ i < k, a = 2 ^ i) ∧
      T.val.sum = n ∧ T.card ≤ k := by
  classical
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by
      simp only [pow_zero] at hn
      omega
    subst n
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    by_cases hlow : n < 2 ^ k
    · obtain ⟨T, hT, hsum, hcard⟩ := ih n hlow
      refine ⟨T, ?_, hsum, ?_⟩
      · intro a ha
        obtain ⟨i, hi, hai⟩ := hT a ha
        exact ⟨i, by omega, hai⟩
      · omega
    · have hrem : n - 2 ^ k < 2 ^ k := by
        rw [pow_succ] at hn
        omega
      obtain ⟨T, hT, hsum, hcard⟩ := ih (n - 2 ^ k) hrem
      have hnot : 2 ^ k ∉ T := by
        intro hmem
        obtain ⟨i, hi, heq⟩ := hT (2 ^ k) hmem
        have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
        omega
      refine ⟨insert (2 ^ k) T, ?_, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with heq | hmem
        · exact ⟨k, by omega, heq⟩
        · obtain ⟨i, hi, hai⟩ := hT a hmem
          exact ⟨i, by omega, hai⟩
      · rw [Finset.insert_val_of_notMem hnot, Multiset.sum_cons, hsum]
        omega
      · rw [Finset.card_insert_of_notMem hnot]
        omega

/-- The root growth condition already makes S unbounded, once 1 belongs to S.
Only the strict-successor part of that condition is used. -/
theorem coin_set_unbounded_of_successor {S : Set ℕ} (h1 : 1 ∈ S)
    (hg : ∀ a ∈ S, ∃ b ∈ S, a < b) :
    ∀ B : ℕ, ∃ b ∈ S, B < b := by
  intro B
  induction B with
  | zero => exact ⟨1, h1, by decide⟩
  | succ B ih =>
    obtain ⟨b, hb, hBb⟩ := ih
    obtain ⟨c, hc, hbc⟩ := hg b hb
    exact ⟨c, hc, by omega⟩

/-- A full binary prefix through 2^k and any extra coin strictly between 2^k
and 2^(k+1) force all shortest representations to have at most k coins.
Neither leastness of the extra coin nor an unbounded-gap condition is used. -/
theorem global_length_bound_of_binary_extra {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a)
    (hSunbounded : ∀ B : ℕ, ∃ b ∈ S, B < b) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (k C : ℕ) (hC : C ∈ S) (hlo : 2 ^ k < C) (hhi : C < 2 ^ (k + 1))
    (hpows : ∀ i ≤ k, 2 ^ i ∈ S) : ∀ n : ℕ, (R n).card ≤ k := by
  classical
  have h1 : 1 ∈ S := by simpa only [pow_zero] using hpows 0 (Nat.zero_le k)
  have hrem : C - 2 ^ k < 2 ^ k := by
    rw [pow_succ] at hhi
    omega
  obtain ⟨D, hD, hDsum, _hDcard⟩ := exists_binary_finset k (C - 2 ^ k) hrem
  have hnot : 2 ^ k ∉ D := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := hD (2 ^ k) hmem
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
    omega
  have hDpos : 0 < D.card := by
    by_contra! hzero
    have hDempty : D = ∅ := Finset.card_eq_zero.mp (by omega)
    have hremzero : C - 2 ^ k = 0 := by simpa only [hDempty, Finset.empty_val,
      Multiset.sum_zero] using hDsum.symm
    omega
  let T := insert (2 ^ k) D
  have hT : ∀ a ∈ T, a ∈ S := by
    intro a ha
    rcases Finset.mem_insert.mp ha with heq | hmem
    · simpa only [heq] using hpows k (Nat.le_refl k)
    · obtain ⟨i, hi, heq⟩ := hD a hmem
      simpa only [heq] using hpows i (by omega)
  have hsmall : ∀ a ∈ T, a ≤ 2 ^ k := by
    intro a ha
    rcases Finset.mem_insert.mp ha with heq | hmem
    · omega
    · obtain ⟨i, hi, heq⟩ := hD a hmem
      have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
      omega
  have hTsum : T.val.sum = C := by
    dsimp only [T]
    rw [Finset.insert_val_of_notMem hnot, Multiset.sum_cons, hDsum]
    omega
  have hU : IsRep S T.val.sum ({C} : Multiset ℕ) := by
    constructor
    · intro a ha
      have heq : a = C := by simpa only [Multiset.mem_singleton] using ha
      simpa only [heq] using hC
    · simpa only [Multiset.sum_singleton] using hTsum.symm
  have hshorter : ({C} : Multiset ℕ).card < T.card := by
    dsimp only [T]
    rw [Multiset.card_singleton, Finset.card_insert_of_notMem hnot]
    omega
  have hprefix : ∀ n : ℕ, n < 2 ^ k → (R n).card ≤ k := by
    intro n hn
    obtain ⟨E, hE, hEsum, hEcard⟩ := exists_binary_finset k n hn
    have hErep : IsRep S n E.val := by
      refine ⟨?_, hEsum⟩
      intro a ha
      obtain ⟨i, hi, heq⟩ := hE a (by simpa using ha)
      simpa only [heq] using hpows i (by omega)
    exact ((hR n).2 E.val hErep).trans hEcard
  exact global_length_bound_of_shortening hpos h1 hSunbounded hu R hR T hT
    (2 ^ k) hsmall {C} hU hshorter k hprefix

/-- Directly compatible with the root hypotheses and the binary-prefix/extra
coin outputs of R1.least_departure. Additional R1 outputs (k >= 3, leastness,
and the three-summand obstruction) are not required for this consequence. -/
theorem global_length_bound_at_least_departure {S : Set ℕ}
    (hs : ((∀ c ∈ S, 0 < c) ∧
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2 * a) ∧
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a + D < c) ∧ UniqueSSR S))
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (k C : ℕ) (hC : C ∈ S) (hlo : 2 ^ k < C) (hhi : C < 2 ^ (k + 1))
    (hpows : ∀ i ≤ k, 2 ^ i ∈ S) : ∀ n : ℕ, (R n).card ≤ k := by
  have h1 : 1 ∈ S := by simpa only [pow_zero] using hpows 0 (Nat.zero_le k)
  have hSunbounded : ∀ B : ℕ, ∃ b ∈ S, B < b := by
    apply coin_set_unbounded_of_successor h1
    intro a ha
    obtain ⟨b, hb, hab, _hupper⟩ := hs.2.1 a ha
    exact ⟨b, hb, hab⟩
  exact global_length_bound_of_binary_extra hs.1 hSunbounded hs.2.2.2 R hR
    k C hC hlo hhi hpows

end OMA.CoinMaximum489584

#print axioms OMA.CoinMaximum489584.exists_binary_finset
#print axioms OMA.CoinMaximum489584.coin_set_unbounded_of_successor
#print axioms OMA.CoinMaximum489584.global_length_bound_of_binary_extra
#print axioms OMA.CoinMaximum489584.global_length_bound_at_least_departure


/-!
# Conditional classification and an exact bounded-length alternative

The following extension removes any reliance on R1.least_departure. Under
positive coins, the root growth condition, and UniqueSSR, unbounded shortest
lengths imply that the coin set is exactly the powers of two. The unbounded-
length hypothesis is explicit and is not derived from the root's gap condition.
The final dichotomy isolates bounded shortest lengths as the remaining case.
-/

namespace OMA.CoinMaximum489584

open OMA.S_mo_489584

/-- A representation of 1 using positive natural-number coins must use coin 1. -/
theorem one_mem_of_positive_rep {S : Set ℕ} (hpos : ∀ a ∈ S, 0 < a)
    {M : Multiset ℕ} (hM : IsRep S 1 M) : 1 ∈ S := by
  have hne : M ≠ 0 := by
    intro hzero
    have hsum := hM.2
    rw [hzero, Multiset.sum_zero] at hsum
    omega
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have haS := hM.1 a ha
  have hap := hpos a haS
  have hale := Multiset.le_sum_of_mem ha
  have hsum := hM.2
  have heq : a = 1 := by omega
  simpa only [heq] using haS

/-- With the exact root growth condition, unbounded shortest lengths force the
binary coin system. The unbounded-length assumption is not a conclusion from
unbounded denomination gaps; that separate bridge is the unresolved root case. -/
theorem binary_of_unbounded_shortest_lengths {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a)
    (hg : ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2 * a) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n))
    (hlength : ∀ K : ℕ, ∃ n : ℕ, K < (R n).card) :
    S = Set.range (fun k : ℕ => 2 ^ k) := by
  classical
  have h1 : 1 ∈ S := one_mem_of_positive_rep hpos (hR 1).1
  have hSunbounded : ∀ B : ℕ, ∃ b ∈ S, B < b := by
    apply coin_set_unbounded_of_successor h1
    intro a ha
    obtain ⟨b, hb, hab, _hupper⟩ := hg a ha
    exact ⟨b, hb, hab⟩
  have hprefix : ∀ k : ℕ, ∀ i ≤ k, 2 ^ i ∈ S := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have hi0 : i = 0 := by omega
      simpa only [hi0, pow_zero] using h1
    | succ k ih =>
      obtain ⟨b, hb, hlo, hupper⟩ := hg (2 ^ k) (ih k (Nat.le_refl k))
      have hle : b ≤ 2 ^ (k + 1) := by
        simpa only [pow_succ, Nat.mul_comm] using hupper
      have heq : b = 2 ^ (k + 1) := by
        by_contra hne
        have hstrict : b < 2 ^ (k + 1) := by omega
        have hbound := global_length_bound_of_binary_extra hpos hSunbounded hu
          R hR k b hb hlo hstrict ih
        obtain ⟨n, hn⟩ := hlength k
        have hnk := hbound n
        omega
      have hnext : 2 ^ (k + 1) ∈ S := by simpa only [heq] using hb
      intro i hi
      by_cases hprev : i ≤ k
      · exact ih i hprev
      · have hieq : i = k + 1 := by omega
        simpa only [hieq] using hnext
  have hpows : ∀ k : ℕ, 2 ^ k ∈ S := fun k => hprefix k k (Nat.le_refl k)
  apply Set.ext
  intro a
  constructor
  · intro ha
    obtain ⟨T, hT, hTsum, _hTcard⟩ :=
      exists_binary_finset a a (Nat.lt_two_pow_self (n := a))
    have hTS : ∀ t ∈ T, t ∈ S := by
      intro t ht
      obtain ⟨i, _hi, heq⟩ := hT t ht
      simpa only [heq] using hpows i
    have hsingle : ∀ t ∈ ({a} : Finset ℕ), t ∈ S := by
      intro t ht
      have heq : t = a := Finset.mem_singleton.mp ht
      simpa only [heq] using ha
    have hsame : T = ({a} : Finset ℕ) :=
      distinct_subset_sums_of_unbounded_length hpos h1 hSunbounded hu R hR hlength
        T {a} hTS hsingle (by simpa using hTsum)
    have haT : a ∈ T := by rw [hsame]; simp
    obtain ⟨i, _hi, hai⟩ := hT a haT
    exact ⟨i, hai.symm⟩
  · rintro ⟨k, rfl⟩
    exact hpows k

/-- Under positivity, growth, and UniqueSSR, either the system is binary or
all shortest lengths admit one finite global bound. No gap condition has been
used to exclude the latter alternative. -/
theorem binary_or_bounded_shortest_lengths {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a)
    (hg : ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2 * a) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n : ℕ, IsShortest S n (R n)) :
    S = Set.range (fun k : ℕ => 2 ^ k) ∨ ∃ K : ℕ, ∀ n : ℕ, (R n).card ≤ K := by
  classical
  by_cases hbounded : ∃ K : ℕ, ∀ n : ℕ, (R n).card ≤ K
  · exact Or.inr hbounded
  · have hlength : ∀ K : ℕ, ∃ n : ℕ, K < (R n).card := by
      intro K
      by_contra! hK
      exact hbounded ⟨K, hK⟩
    exact Or.inl (binary_of_unbounded_shortest_lengths hpos hg hu R hR hlength)

end OMA.CoinMaximum489584

#print axioms OMA.CoinMaximum489584.one_mem_of_positive_rep
#print axioms OMA.CoinMaximum489584.binary_of_unbounded_shortest_lengths
#print axioms OMA.CoinMaximum489584.binary_or_bounded_shortest_lengths

-- Append after FiniteLaplace.lean and HistogramSuffix.lean.
namespace OMA.CoinAnalytic489584

noncomputable def denomPrefix (D : Set ℕ) (T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (T+1)).filter (· ∈ D)

noncomputable def orderedPrefix (D : Set ℕ) (H T : ℕ) : Finset (Fin H → ℕ) :=
  (Fintype.piFinset (fun _ : Fin H => denomPrefix D T)).filter (fun w => ∑ i, w i ≤ T)

theorem mem_denomPrefix {D : Set ℕ} {T s : ℕ} :
    s ∈ denomPrefix D T ↔ s ∈ D ∧ s ≤ T := by
  classical
  simp [denomPrefix, and_comm]

theorem mem_orderedPrefix {D : Set ℕ} {H T : ℕ} {w : Fin H → ℕ} :
    w ∈ orderedPrefix D H T ↔ (∀ i, w i ∈ D) ∧ ∑ i, w i ≤ T := by
  classical
  constructor
  · intro hw
    obtain ⟨hp, htotal⟩ := Finset.mem_filter.mp hw
    refine ⟨fun i => (mem_denomPrefix.mp (Fintype.mem_piFinset.mp hp i)).1, htotal⟩
  · rintro ⟨hp, ht⟩
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_denomPrefix.mpr ⟨hp i, ?_⟩), ht⟩
    exact le_trans (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) ht

end OMA.CoinAnalytic489584

/- Append after ConditionalClassification and WordSandwichSuffix. -/
namespace OMA.CoinAmountCount489584

open OMA.S_mo_489584 OMA.CoinAnalytic489584

/-- Possible sums of at most q letters from A, including repetition. -/
def shortTotals (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | q+1 => ((insert 0 A) ×ˢ (shortTotals A q)).image (fun z => z.1+z.2)

theorem card_shortTotals (A : Finset ℕ) (q : ℕ) :
    (shortTotals A q).card ≤ (A.card+1)^q := by
  induction q with
  | zero => simp [shortTotals]
  | succ q ih =>
    have hins : (insert 0 A).card ≤ A.card+1 := by
      by_cases hm : 0 ∈ A <;> simp [hm]
    calc
      _ ≤ ((insert 0 A) ×ˢ shortTotals A q).card := Finset.card_image_le
      _ = (insert 0 A).card*(shortTotals A q).card := Finset.card_product _ _
      _ ≤ (A.card+1)*(A.card+1)^q := Nat.mul_le_mul hins ih
      _ = _ := by rw [pow_succ, Nat.mul_comm]

theorem mem_shortTotals (A : Finset ℕ) (M : Multiset ℕ)
    (hm : ∀ s ∈ M, s ∈ A) (q : ℕ) (hq : M.card ≤ q) : M.sum ∈ shortTotals A q := by
  have hzero (k : ℕ) : 0 ∈ shortTotals A k := by
    induction k with
    | zero => simp [shortTotals]
    | succ k ih =>
      exact Finset.mem_image.mpr ⟨(0,0),
        Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, ih⟩, rfl⟩
  induction M using Multiset.induction_on generalizing q with
  | empty => simpa using hzero q
  | cons a U ih =>
    cases q with
    | zero => simp at hq
    | succ q =>
      have ha := hm a (Multiset.mem_cons_self _ _)
      have hu (z : ℕ) (hz : z ∈ U) := hm z (Multiset.mem_cons.mpr (Or.inr hz))
      have hc : U.card ≤ q := by simpa using hq
      exact Finset.mem_image.mpr ⟨(a,U.sum),
        Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem ha, ih hu q hc⟩,
        (Multiset.sum_cons _ _).symm⟩

/-- Original-value alphabet for payments of pn, n≤X. Every exceptional
denomination occurs below A. A divided denomination is bounded by X itself. -/
noncomputable def paymentAlphabet (S : Set ℕ) (p A X : ℕ) : Finset ℕ :=
  Finset.range A ∪ (denomPrefix {s | p*s ∈ S} X).image (p*·)

theorem card_paymentAlphabet (S : Set ℕ) (p A X : ℕ) :
    (paymentAlphabet S p A X).card ≤ A + (denomPrefix {s | p*s ∈ S} X).card := by
  calc
    _ ≤ (Finset.range A).card+((denomPrefix {s | p*s ∈ S} X).image (p*·)).card :=
      Finset.card_union_le _ _
    _ ≤ _ := by simpa using Nat.add_le_add_left
      (Finset.card_image_le (s := denomPrefix {s | p*s ∈ S} X) (f := (p*·))) A

theorem mem_paymentAlphabet {S : Set ℕ} {p A X n : ℕ} (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) (hn : n ≤ X) (M : Multiset ℕ) (hM : IsRep S (p*n) M)
    (s : ℕ) (hs : s ∈ M) : s ∈ paymentAlphabet S p A X := by
  by_cases ha : s < A
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr ha)
  · have hsS := hM.1 s hs
    obtain ⟨z, hz⟩ := hdiv s hsS (by omega)
    have hle : p*z ≤ p*n := by
      rw [← hz, ← hM.2]
      exact Multiset.le_sum_of_mem hs
    have hzX : z ≤ X := (Nat.le_of_mul_le_mul_left hle hp).trans hn
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨z, mem_denomPrefix.mpr ⟨hz ▸ hsS, hzX⟩, hz.symm⟩)

private theorem card_of_scaled_cover (p : ℕ) (hp : 0 < p) (Z T : Finset ℕ)
    (hcover : ∀ n ∈ Z, p*n ∈ T) : Z.card ≤ T.card := by
  have hi : Function.Injective (p*·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he
  calc
    _ = (Z.image (p*·)).card := (Finset.card_image_of_injective _ hi).symm
    _ ≤ _ := Finset.card_le_card (by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      exact hcover n hn)

/-- Cardinality of all low original ranks in the scaled interval. -/
theorem card_low_amounts {S : Set ℕ} (p A X q : ℕ) (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) (R : ℕ → Multiset ℕ)
    (hR : ∀ z, IsRep S z (R z)) :
    ((Finset.range (X+1)).filter (fun n => (R (p*n)).card ≤ q)).card ≤
      (A + (denomPrefix {s | p*s ∈ S} X).card + 1)^q := by
  let W := paymentAlphabet S p A X
  apply le_trans (b := (shortTotals W q).card)
  · apply card_of_scaled_cover p hp
    intro n hn
    obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hn
    have hX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    rw [← (hR (p*n)).2]
    exact mem_shortTotals W (R (p*n)) (mem_paymentAlphabet hp hdiv hX _ (hR _) ) q hc
  · exact (card_shortTotals W q).trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (card_paymentAlphabet S p A X) 1) q)

/-- One exceptional coin costs one slot. Remaining original coins may still
be mixed and may repeat. -/
theorem card_mixed_amounts {S : Set ℕ} (p A X q : ℕ) (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) (R : ℕ → Multiset ℕ)
    (hR : ∀ z, IsRep S z (R z)) :
    ((Finset.range (X+1)).filter (fun n =>
      (R (p*n)).card ≤ q+1 ∧ ∃ s ∈ R (p*n), ¬p ∣ s)).card ≤
      A*(A+(denomPrefix {s | p*s ∈ S} X).card+1)^q := by
  classical
  let W := paymentAlphabet S p A X
  let Z := ((Finset.range A) ×ˢ shortTotals W q).image (fun z => z.1+z.2)
  apply le_trans (b := Z.card)
  · apply card_of_scaled_cover p hp
    intro n hn
    obtain ⟨hx, hc, s, hmem, hbad⟩ := Finset.mem_filter.mp hn
    have hX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hsA : s < A := by
      by_contra! hge
      exact hbad (hdiv s ((hR _).1 s hmem) hge)
    obtain ⟨U, he⟩ := Multiset.exists_cons_of_mem hmem
    have halph := mem_paymentAlphabet hp hdiv hX _ (hR (p*n))
    have hU (v : ℕ) (hv : v ∈ U) : v ∈ W := by
      apply halph v
      rw [he]
      exact Multiset.mem_cons.mpr (Or.inr hv)
    have hcard : U.card ≤ q := by simpa [he] using hc
    have hsum := (hR (p*n)).2
    rw [he, Multiset.sum_cons] at hsum
    exact Finset.mem_image.mpr ⟨(s,U.sum), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hsA, mem_shortTotals W U hU q hcard⟩, hsum⟩
  · calc
      _ ≤ ((Finset.range A) ×ˢ shortTotals W q).card := Finset.card_image_le
      _ = A*(shortTotals W q).card := by simp
      _ ≤ _ := Nat.mul_le_mul_left A ((card_shortTotals W q).trans (Nat.pow_le_pow_left
        (Nat.add_le_add_right (card_paymentAlphabet S p A X) 1) q))

end OMA.CoinAmountCount489584

#print axioms OMA.CoinAmountCount489584.card_shortTotals
#print axioms OMA.CoinAmountCount489584.mem_shortTotals
#print axioms OMA.CoinAmountCount489584.card_low_amounts
#print axioms OMA.CoinAmountCount489584.card_mixed_amounts

/- Append after LowAmountsSuffix. -/
namespace OMA.CoinAmountCount489584

open OMA.S_mo_489584 OMA.CoinAnalytic489584
open scoped Classical

theorem repeated_of_not_nodup (M : Multiset ℕ) (h : ¬M.Nodup) :
    ∃ s U, M = s ::ₘ s ::ₘ U := by
  induction M using Multiset.induction_on with
  | empty => simp at h
  | cons a U ih =>
    by_cases hm : a ∈ U
    · obtain ⟨V, he⟩ := Multiset.exists_cons_of_mem hm
      exact ⟨a,V,congrArg (fun s => a ::ₘ s) he⟩
    · have hbad : ¬U.Nodup := fun hU => h (Multiset.nodup_cons.mpr ⟨hm,hU⟩)
      obtain ⟨s,V,rfl⟩ := ih hbad
      refine ⟨s,a ::ₘ V, ?_⟩
      calc
        _ = s ::ₘ a ::ₘ s ::ₘ V := Multiset.cons_swap _ _ _
        _ = _ := congrArg (fun W => s ::ₘ W) (Multiset.cons_swap _ _ _)

/-- A repeated coin uses two slots but gives only one freely chosen label. -/
theorem card_repeated_amounts {S : Set ℕ} (p A X q : ℕ) (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) (R : ℕ → Multiset ℕ)
    (hR : ∀ z, IsRep S z (R z)) :
    ((Finset.range (X+1)).filter (fun n =>
      (R (p*n)).card ≤ q+2 ∧ ∃ s U, R (p*n) = s ::ₘ s ::ₘ U)).card ≤
      (A+(denomPrefix {s | p*s ∈ S} X).card+1)^(q+1) := by
  classical
  let W := paymentAlphabet S p A X
  let M := A+(denomPrefix {s | p*s ∈ S} X).card+1
  let Z := (W ×ˢ shortTotals W q).image (fun z => z.1+(z.1+z.2))
  apply le_trans (b := Z.card)
  · apply card_of_scaled_cover p hp
    intro n hn
    obtain ⟨hx,hc,s,U,he⟩ := Finset.mem_filter.mp hn
    have hX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have halph := mem_paymentAlphabet hp hdiv hX _ (hR (p*n))
    have hs : s ∈ W := halph s (he ▸ Multiset.mem_cons_self _ _)
    have hU (v : ℕ) (hv : v ∈ U) : v ∈ W := by
      apply halph v
      rw [he]
      exact Multiset.mem_cons.mpr (Or.inr (Multiset.mem_cons.mpr (Or.inr hv)))
    have hcard : U.card ≤ q := by
      rw [he, Multiset.card_cons, Multiset.card_cons] at hc
      omega
    have hsum := (hR (p*n)).2
    rw [he, Multiset.sum_cons, Multiset.sum_cons] at hsum
    exact Finset.mem_image.mpr ⟨(s,U.sum),
      Finset.mem_product.mpr ⟨hs, mem_shortTotals W U hU q hcard⟩, hsum⟩
  · have hWM : W.card+1 ≤ M := Nat.add_le_add_right (card_paymentAlphabet S p A X) 1
    calc
      _ ≤ (W ×ˢ shortTotals W q).card := Finset.card_image_le
      _ = W.card*(shortTotals W q).card := Finset.card_product _ _
      _ ≤ M*M^q := Nat.mul_le_mul (by omega)
        ((card_shortTotals W q).trans (Nat.pow_le_pow_left hWM q))
      _ = _ := by rw [pow_succ, Nat.mul_comm]

end OMA.CoinAmountCount489584

#print axioms OMA.CoinAmountCount489584.repeated_of_not_nodup
#print axioms OMA.CoinAmountCount489584.card_repeated_amounts


namespace OMA.CoinWordCount489584

noncomputable def alphabetWords (A : Finset ℕ) (j : ℕ) : Finset (Fin j → ℕ) :=
  Fintype.piFinset (fun _ : Fin j => A)

noncomputable def failingWords (A : Finset ℕ) (g : ℕ → ℕ) (b j : ℕ) :
    Finset (Fin j → ℕ) :=
  (alphabetWords A j).filter (fun w => g (b+∑ i, w i) < g b+j)

/-- The first position where the optimal rank fails to increase costs at most
L choices. The other coordinates remain arbitrary, including repetitions. -/
theorem card_failingWords (A : Finset ℕ) (g : ℕ → ℕ) (H L : ℕ)
    (hstep : ∀ b, ∀ a ∈ A, g (b+a) ≤ g b+1)
    (hlinks : ∀ b, g b < H → (A.filter (fun a => g (b+a) ≤ g b)).card ≤ L)
    (j b : ℕ) (hheight : g b+j ≤ H) :
    (failingWords A g b j).card ≤ j*L*A.card^(j-1) := by
  classical
  induction j generalizing b with
  | zero => simp [failingWords]
  | succ j ih =>
    let B := A.filter (fun a => g (b+a) ≤ g b)
    let G := A.filter (fun a => g b < g (b+a))
    let F (a : ℕ) := (alphabetWords A j).image (fun v => Fin.cons a v)
    let J (a : ℕ) := (failingWords A g (b+a) j).image (fun v => Fin.cons a v)
    have hB : B.card ≤ L := hlinks b (by omega)
    have hG : G.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hcardW : (alphabetWords A j).card = A.card^j := by
      simp [alphabetWords]
    have hsub : failingWords A g b (j+1) ⊆ B.biUnion F ∪ G.biUnion J := by
      intro w hw
      obtain ⟨hletters, hfail⟩ := Finset.mem_filter.mp hw
      have hmem (i : Fin (j+1)) : w i ∈ A := Fintype.mem_piFinset.mp hletters i
      let v := fun i : Fin j => w i.succ
      have hv : v ∈ alphabetWords A j := Fintype.mem_piFinset.mpr (fun i => hmem i.succ)
      have hcons : Fin.cons (w 0) v = w := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      by_cases hbad : g (b+w 0) ≤ g b
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨w 0, Finset.mem_filter.mpr ⟨hmem 0,hbad⟩,
            Finset.mem_image.mpr ⟨v,hv,hcons⟩⟩)
      · have hgood : g (b+w 0) = g b+1 := by
          have := hstep b (w 0) (hmem 0)
          omega
        have htotal : b+∑ i, w i = (b+w 0)+∑ i, v i := by
          rw [Fin.sum_univ_succ]
          simp only [v, Nat.add_assoc]
        rw [htotal] at hfail
        have hvbad : v ∈ failingWords A g (b+w 0) j :=
          Finset.mem_filter.mpr ⟨hv, by omega⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨w 0, Finset.mem_filter.mpr ⟨hmem 0,by omega⟩,
            Finset.mem_image.mpr ⟨v,hvbad,hcons⟩⟩)
    have hbadCount : (B.biUnion F).card ≤ L*A.card^j :=
      (Finset.card_biUnion_le_card_mul B F _ (fun _ _ =>
        Finset.card_image_le.trans hcardW.le)).trans (Nat.mul_le_mul_right _ hB)
    have hgoodCount : (G.biUnion J).card ≤ A.card*(j*L*A.card^(j-1)) := by
      apply le_trans (Finset.card_biUnion_le_card_mul G J (j*L*A.card^(j-1)) ?_)
        (Nat.mul_le_mul_right _ hG)
      intro a ha
      obtain ⟨hmem, _⟩ := Finset.mem_filter.mp ha
      have hh := hstep b a hmem
      exact Finset.card_image_le.trans (ih (b+a) (by omega))
    calc
      _ ≤ (B.biUnion F ∪ G.biUnion J).card := Finset.card_le_card hsub
      _ ≤ (B.biUnion F).card + (G.biUnion J).card := Finset.card_union_le _ _
      _ ≤ L*A.card^j + A.card*(j*L*A.card^(j-1)) := Nat.add_le_add hbadCount hgoodCount
      _ = _ := by
        cases j with
        | zero => simp
        | succ j => simp only [Nat.succ_sub_one, pow_succ]; ring

theorem card_nonoptimal_words (A : Finset ℕ) (g : ℕ → ℕ) (H L j : ℕ)
    (hz : g 0 = 0) (hj : j ≤ H)
    (hstep : ∀ b, ∀ a ∈ A, g (b+a) ≤ g b+1)
    (hlinks : ∀ b, g b < H → (A.filter (fun a => g (b+a) ≤ g b)).card ≤ L) :
    ((Fintype.piFinset (fun _ : Fin j => A)).filter
      (fun w => g (∑ i, w i) < j)).card ≤ j*L*A.card^(j-1) := by
  simpa only [failingWords, alphabetWords, hz, Nat.zero_add] using
    card_failingWords A g H L hstep hlinks j 0 (by simpa [hz] using hj)

end OMA.CoinWordCount489584

#print axioms OMA.CoinWordCount489584.card_failingWords
#print axioms OMA.CoinWordCount489584.card_nonoptimal_words

/- Append after FirstFailure, ConditionalClassification and WordSandwichSuffix. -/
namespace OMA.CoinWordCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinAnalytic489584

/-- One scaled pure coin can be appended to an original, possibly mixed,
optimal payment of pb. -/
theorem scaled_rank_step {S : Set ℕ} (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (p b a : ℕ) (ha : p*a ∈ S) :
    (R (p*(b+a))).card ≤ (R (p*b)).card+1 := by
  let T := p*a ::ₘ R (p*b)
  have hrep : IsRep S (p*(b+a)) T := by
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases Multiset.mem_cons.mp hs with rfl | hm
      · exact ha
      · exact (hR _).1.1 s hm
    · change (p*a ::ₘ R (p*b)).sum = p*(b+a)
      rw [Multiset.sum_cons, (hR _).1.2, Nat.mul_add, Nat.add_comm]
  simpa only [T, Multiset.card_cons] using (hR _).2 T hrep

/-- The finite link bound bounds nonoptimal H-words in the very same
cumulative count used by the Laplace transform. -/
theorem card_nonoptimal_orderedPrefix {S : Set ℕ} (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (p X H L j : ℕ) (hj : j ≤ H)
    (hlinks : ∀ b, (R (p*b)).card < H →
      ((denomPrefix {s | p*s ∈ S} X).filter (fun a =>
        (R (p*(b+a))).card ≤ (R (p*b)).card)).card ≤ L) :
    ((orderedPrefix {s | p*s ∈ S} j X).filter (fun w =>
      (R (p*∑ i, w i)).card < j)).card ≤
      j*L*(denomPrefix {s | p*s ∈ S} X).card^(j-1) := by
  classical
  let D : Set ℕ := {s | p*s ∈ S}
  let A := denomPrefix D X
  let g := fun b : ℕ => (R (p*b)).card
  have hg : g 0 = 0 := by simpa [g] using shortest_zero_card (hR 0)
  have hstep (b a : ℕ) (ha : a ∈ A) : g (b+a) ≤ g b+1 :=
    scaled_rank_step R hR p b a (mem_denomPrefix.mp ha).1
  apply le_trans (b := ((Fintype.piFinset (fun _ : Fin j => A)).filter
    (fun w => g (∑ i, w i) < j)).card)
  · apply Finset.card_le_card
    intro w hw
    obtain ⟨hordered, hbad⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hordered).1, hbad⟩
  · exact card_nonoptimal_words A g H L j hg hj hstep hlinks

end OMA.CoinWordCount489584

#print axioms OMA.CoinWordCount489584.scaled_rank_step
#print axioms OMA.CoinWordCount489584.card_nonoptimal_orderedPrefix

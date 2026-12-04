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
      · exact Or.inr (by rw [h]; exact min_le_right _ _)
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
    push Not at hnot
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

/- Append after the archived ConditionalClassification, FiniteKernel, and
PeriodProfile sources. This file uses their existing definitions unchanged. -/

namespace OMA.CoinProfileAssembly489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinFiniteKernel489584
open OMA.CoinPeriodProfile489584

private theorem many_positive_steps (P : ℕ → Prop)
    (hinf : ∀ a : ℕ, ∃ s > a, P s) (K : ℕ) :
    ∃ T : Finset ℕ, K ≤ T.card ∧ ∀ s ∈ T, 0 < s ∧ P s := by
  classical
  induction K with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ K ih =>
    obtain ⟨T, hc, hall⟩ := ih
    obtain ⟨s, hs, hP⟩ := hinf (T.sup id)
    have hnot : s ∉ T := by
      intro hm
      have hle : s ≤ T.sup id := Finset.le_sup (f := id) hm
      omega
    refine ⟨insert s T, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot]
      omega
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | hmem
      · exact ⟨by omega, hP⟩
      · exact hall a hmem

private theorem forced_scaled_member {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p n s : ℕ) (hs : s ≤ n) (hcoin : p*s ∈ S)
    (hlt : (R (p*(n-s))).card < (R (p*n)).card) : p*s ∈ R (p*n) := by
  let T := p*s ::ₘ R (p*(n-s))
  have hT : IsRep S (p*n) T := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | hmem
      · exact hcoin
      · exact (hR _).1.1 a hmem
    · change (p*s ::ₘ R (p*(n-s))).sum = p*n
      rw [Multiset.sum_cons, (hR _).1.2, ← Nat.mul_add]
      congr 1
      omega
  have hcard : T.card = (R (p*n)).card := by
    have hmin := (hR (p*n)).2 T hT
    have hc : T.card = (R (p*(n-s))).card+1 := Multiset.card_cons _ _
    omega
  have hshort : IsShortest S (p*n) T :=
    ⟨hT, fun V hV => hcard.trans_le ((hR _).2 V hV)⟩
  have he := shortest_unique hu hshort (hR _)
  rw [← he]
  exact Multiset.mem_cons_self _ _

/-- The period and zero-class profile required by the counting argument,
starting from the actual unique shortest payments and the Cesàro-distance
properties. The tail alphabet need not supply its own unique shortest payments. -/
theorem zero_class_profile {S : Set ℕ} (hu : UniqueSSR S)
    (hinf : ∀ a : ℕ, ∃ s > a, s ∈ S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (K : ℕ) (hK : ∀ n, (R n).card ≤ K)
    (D : AdditiveDistance) (hrefl : ∀ n, D.dist n n = 0)
    (htail : ∀ e : ℝ, 0 < e → ∃ a : ℕ, ∀ s ∈ S, a ≤ s → D.dist 0 s < e)
    (hrare : ∀ p : ℕ, D.dist 0 p = 0 → RareFailures (fun n => (R n).card) p) :
    ∃ p H : ℕ, 0 < p ∧ (∃ a : ℕ, ∀ s ∈ S, a ≤ s → p ∣ s) ∧
      (∃ a : ℕ, ∀ n ≥ a, (R (p*n)).card ≤ H) ∧
      ∀ u d : ℕ, 0 < d → ¬∀ j : ℕ, (R (p*(u+j*d))).card < H := by
  classical
  have hc : ∀ n, Reach D S K n := by
    intro n
    exact ⟨R n, (hR n).1.1, hK n, by rw [(hR n).1.2]; exact hrefl n⟩
  obtain ⟨a, ha⟩ := eventually_coins_in_kernel D S htail ⟨K, hc⟩
  obtain ⟨s₀, hsa, hs₀⟩ := hinf a
  let C : ℕ → Prop := fun n => D.dist 0 n = 0
  have hcadd (x y : ℕ) (hx : C x) (hy : C y) : C (x+y) := by
    have hshift : D.dist x (x+y) = D.dist 0 y := by
      simpa [Nat.add_comm y x] using D.shift 0 y x
    change D.dist 0 x = 0 at hx
    change D.dist 0 y = 0 at hy
    change D.dist 0 (x+y) = 0
    have htri := D.triangle 0 x (x+y)
    linarith [D.nonneg 0 (x+y)]
  have hcsub (x y : ℕ) (hle : y ≤ x) (hx : C x) (hy : C y) : C (x-y) := by
    have hshift := D.shift 0 (x-y) y
    rw [Nat.zero_add, Nat.sub_add_cancel hle] at hshift
    change D.dist 0 x = 0 at hx
    change D.dist 0 y = 0 at hy
    change D.dist 0 (x-y) = 0
    have htri := D.triangle y 0 x
    linarith [D.nonneg 0 (x-y), D.symm y 0]
  obtain ⟨p, hp, hCp, hdiv⟩ := least_positive_kernel_period C (hrefl 0) hcadd hcsub
    ⟨s₀, by omega, ha s₀ hs₀ (by omega)⟩
  have hlarge (s : ℕ) (hs : s ∈ S) (has : a ≤ s) : p ∣ s := (hdiv s).1 (ha s hs has)
  let g := fun n : ℕ => (R (p*n)).card
  obtain ⟨H, ⟨A, hA⟩, hrec⟩ := exists_eventual_height g K (fun n => hK (p*n))
  have hmany (n : ℕ) : ∃ z > n, p*z ∈ S := by
    obtain ⟨s, hbig, hs⟩ := hinf (max a (p*n))
    obtain ⟨z, hz⟩ := hlarge s hs ((le_max_left _ _).trans (Nat.le_of_lt hbig))
    refine ⟨z, ?_, hz ▸ hs⟩
    by_contra! hzn
    have hh := Nat.mul_le_mul_left p hzn
    have hle := le_max_right a (p*n)
    omega
  obtain ⟨steps, hnum, hsteps⟩ := many_positive_steps (fun z => p*z ∈ S) hmany (K+1)
  let B := steps.sup id
  let tags := fun n : ℕ => steps.filter (fun s => p*s ∈ R (p*n))
  have hinj : Function.Injective (fun s : ℕ => p*s) := by
    intro s t heq
    exact Nat.eq_of_mul_eq_mul_left hp heq
  have htags (n : ℕ) : (tags n).card ≤ K := by
    let U := (tags n).image (fun s => p*s)
    have hsupp : U.val ≤ R (p*n) := (Multiset.le_iff_subset U.nodup).2 (by
      intro z hz
      obtain ⟨s, hs, hmul⟩ := Finset.mem_image.mp (show z ∈ U from hz)
      exact hmul ▸ (Finset.mem_filter.mp hs).2)
    have hh : U.card ≤ (R (p*n)).card := Multiset.card_le_card hsupp
    have hsize : U.card = (tags n).card := Finset.card_image_of_injective _ hinj
    exact hsize ▸ hh.trans (hK _)
  have hforce (n s : ℕ) (hs : s ∈ steps) (hle : s ≤ n) (hlt : g (n-s) < g n) : s ∈ tags n :=
    Finset.mem_filter.mpr ⟨hs, forced_scaled_member hu R hR p n s hle (hsteps s hs).2 hlt⟩
  have hpos (s : ℕ) (hs : s ∈ steps) : 0 < s ∧ s ≤ B :=
    ⟨(hsteps s hs).1, Finset.le_sup (f := id) hs⟩
  have hdesc := descent_of_omitted_coin g tags steps K H A B (by omega) htags hpos hA hforce
  have htop := syndetic_of_descent g H (A+B) B hrec hdesc
  refine ⟨p, H, hp, ⟨a, hlarge⟩, ⟨A, hA⟩, ?_⟩
  exact no_submaximal_progression (fun n => (R n).card) p H (A+B) B hp (hrare p hCp) htop

end OMA.CoinProfileAssembly489584

#print axioms OMA.CoinProfileAssembly489584.zero_class_profile

/- Append after ConditionalClassification. These two elementary endpoint
lemmas give the unbounded alphabet and the height H≥2 from the actual source. -/
namespace OMA.CoinProfileEndpoints489584

open OMA.S_mo_489584 OMA.CoinMaximum489584

private theorem sum_cap (T : Multiset ℕ) (a : ℕ) (h : ∀ s ∈ T, s ≤ a) :
    T.sum ≤ T.card*a := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons s U ih =>
    have hs := h s (Multiset.mem_cons_self _ _)
    have hu := ih (fun b hb => h b (Multiset.mem_cons.mpr (Or.inr hb)))
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
    omega

theorem denominations_unbounded_of_bounded_payments {S : Set ℕ}
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (K : ℕ) (hK : ∀ n, (R n).card ≤ K) : ∀ a : ℕ, ∃ s > a, s ∈ S := by
  intro a
  by_contra! hno
  let n := K*a+1
  have hall (s : ℕ) (hs : s ∈ R n) : s ≤ a := by
    by_contra! hgt
    exact (hno s hgt) ((hR n).1.1 s hs)
  have hsum := (sum_cap (R n) a hall).trans (Nat.mul_le_mul_right a (hK n))
  rw [(hR n).1.2] at hsum
  dsimp [n] at hsum
  omega

private theorem low_payment_mem {T : Multiset ℕ} (hpos : 0 < T.sum) (hc : T.card ≤ 1) :
    T.sum ∈ T := by
  induction T using Multiset.induction_on with
  | empty => simp at hpos
  | cons a U ih =>
    have hcard : U.card = 0 := by rw [Multiset.card_cons] at hc; omega
    have hz := Multiset.card_eq_zero.mp hcard
    subst U
    simp

theorem height_at_least_two_of_unbounded_gaps {S : Set ℕ}
    (hgap : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p H A : ℕ) (hp : 0 < p) (hA : ∀ n ≥ A, (R (p*n)).card ≤ H) : 2 ≤ H := by
  by_contra! hsmall
  obtain ⟨a, _, hgap'⟩ := hgap (p*(A+1))
  let n := a/p+A+1
  have hmul : p*n = a/p*p+p*(A+1) := by dsimp [n]; ring
  have hdiv := Nat.div_add_mod a p
  rw [Nat.mul_comm p (a/p)] at hdiv
  have hmod := Nat.mod_lt a hp
  have ha0 := Nat.div_mul_le_self a p
  have hp' : p ≤ p*(A+1) := by
    have hh := Nat.mul_le_mul_left p (show 1 ≤ A+1 by omega)
    simpa using hh
  have hlt : a < p*n := by omega
  have hle : p*n ≤ a+p*(A+1) := by omega
  have hnA : A ≤ n := (Nat.le_add_left A (a/p)).trans (Nat.le_succ _)
  have hcard := hA n hnA
  have hpos : 0 < (R (p*n)).sum := by rw [(hR _).1.2]; omega
  have hmem := low_payment_mem hpos (by omega : (R (p*n)).card ≤ 1)
  have hcoin := (hR (p*n)).1.1 _ hmem
  rw [(hR _).1.2] at hcoin
  exact (Nat.not_lt_of_ge hle) (hgap' _ hcoin hlt)

end OMA.CoinProfileEndpoints489584

#print axioms OMA.CoinProfileEndpoints489584.denominations_unbounded_of_bounded_payments
#print axioms OMA.CoinProfileEndpoints489584.height_at_least_two_of_unbounded_gaps


open Filter Finset
open scoped Topology

namespace OMA.CoinCesaro489584

noncomputable def average (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, a n) / (N : ℝ)

theorem average_nonneg (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    0 ≤ average a N := by
  exact div_nonneg (Finset.sum_nonneg (fun n _ => ha n)) (Nat.cast_nonneg N)

theorem average_le (a : ℕ → ℝ) (h : ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ h) (N : ℕ) : average a N ≤ h := by
  have hh : 0 ≤ h := (ha 0).1.trans (ha 0).2
  by_cases hn : N = 0
  · subst N
    simpa [average] using hh
  · have hp : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    apply (div_le_iff₀ hp).mpr
    calc
      (∑ n ∈ Finset.range N, a n) ≤ ∑ _n ∈ Finset.range N, h :=
        Finset.sum_le_sum (fun n _ => (ha n).2)
      _ = h * (N : ℝ) := by simp [mul_comm]

theorem average_shift_difference_le (a : ℕ → ℝ) (h : ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ h) (N t : ℕ) :
    |average (fun n => a (n+t)) N - average a N| ≤ (t : ℝ) * h / (N : ℝ) := by
  have hleft := Finset.sum_range_add a t N
  have hright := Finset.sum_range_add a N t
  have hleftsum : (∑ n ∈ Finset.range N, a (t+n)) =
      ∑ n ∈ Finset.range N, a (n+t) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Nat.add_comm t n]
  have hrightsum : (∑ n ∈ Finset.range t, a (N+n)) =
      ∑ n ∈ Finset.range t, a (n+N) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Nat.add_comm N n]
  rw [Nat.add_comm t N, hleftsum] at hleft
  rw [hrightsum] at hright
  have hid :
      (∑ n ∈ Finset.range N, a (n+t)) + (∑ n ∈ Finset.range t, a n) =
      (∑ n ∈ Finset.range N, a n) + (∑ n ∈ Finset.range t, a (n+N)) := by
    linarith
  have hzero : 0 ≤ ∑ n ∈ Finset.range t, a n :=
    Finset.sum_nonneg (fun n _ => (ha n).1)
  have hzero' : 0 ≤ ∑ n ∈ Finset.range t, a (n+N) :=
    Finset.sum_nonneg (fun n _ => (ha (n+N)).1)
  have hupper : (∑ n ∈ Finset.range t, a n) ≤ (t : ℝ) * h := by
    calc
      _ ≤ ∑ _n ∈ Finset.range t, h := Finset.sum_le_sum (fun n _ => (ha n).2)
      _ = _ := by simp
  have hupper' : (∑ n ∈ Finset.range t, a (n+N)) ≤ (t : ℝ) * h := by
    calc
      _ ≤ ∑ _n ∈ Finset.range t, h := Finset.sum_le_sum (fun n _ => (ha (n+N)).2)
      _ = _ := by simp
  have hb : |(∑ n ∈ Finset.range N, a (n+t)) -
      (∑ n ∈ Finset.range N, a n)| ≤ (t : ℝ) * h := by
    apply abs_le.mpr
    constructor <;> linarith
  unfold average
  rw [← sub_div, abs_div, show |(N : ℝ)| = (N : ℝ) from
    abs_of_nonneg (Nat.cast_nonneg N)]
  exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg N)

theorem average_shift_difference_tendsto_zero (a : ℕ → ℝ) (h : ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ h) (t : ℕ) :
    Tendsto (fun N => average (fun n => a (n+t)) N - average a N) atTop (𝓝 0) := by
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun N : ℕ => (t : ℝ) * h / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hi :
      Tendsto (fun N : ℕ => ((t : ℝ) * h) * (N : ℝ)⁻¹) atTop (𝓝 (((t : ℝ) * h) * 0)))
  have hz := squeeze_zero
    (fun N => abs_nonneg (average (fun n => a (n+t)) N - average a N))
    (fun N => average_shift_difference_le a h ha N t) hb
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hz)

noncomputable def averagedDistance (f : ℕ → ℝ) (N i j : ℕ) : ℝ :=
  average (fun n => |f (n+i) - f (n+j)|) N

private theorem abs_difference_bounds (f : ℕ → ℝ) (h : ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ h) (i j n : ℕ) :
    0 ≤ |f (n+i) - f (n+j)| ∧ |f (n+i) - f (n+j)| ≤ h := by
  refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
  constructor <;> linarith [(hf (n+i)).1, (hf (n+i)).2, (hf (n+j)).1, (hf (n+j)).2]

theorem averagedDistance_bounds (f : ℕ → ℝ) (h : ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ h) (N i j : ℕ) :
    0 ≤ averagedDistance f N i j ∧ averagedDistance f N i j ≤ h := by
  exact ⟨average_nonneg _ (fun n => (abs_difference_bounds f h hf i j n).1) N,
    average_le _ h (abs_difference_bounds f h hf i j) N⟩

theorem averagedDistance_triangle (f : ℕ → ℝ) (N i j k : ℕ) :
    averagedDistance f N i k ≤ averagedDistance f N i j + averagedDistance f N j k := by
  unfold averagedDistance average
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact Finset.sum_le_sum (fun n _ => abs_sub_le (f (n+i)) (f (n+j)) (f (n+k)))

/-- One diagonal subsequence gives every translated mean distance a limit. -/
theorem exists_distance_limits (f : ℕ → ℝ) (h : ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ h) :
    ∃ (d : (ℕ × ℕ) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i j, Tendsto (fun N => averagedDistance f (φ N) i j) atTop (𝓝 (d (i,j)))) ∧
      (∀ i j, 0 ≤ d (i,j) ∧ d (i,j) ≤ h) := by
  let a (N : ℕ) (ij : ℕ × ℕ) : ℝ := averagedDistance f N ij.1 ij.2
  have hc : IsCompact (Set.Icc (fun _ : ℕ × ℕ => (0 : ℝ)) (fun _ => h)) := isCompact_Icc
  have hm (N : ℕ) : a N ∈ Set.Icc (fun _ : ℕ × ℕ => (0 : ℝ)) (fun _ => h) := by
    constructor
    · intro ij
      exact (averagedDistance_bounds f h hf N ij.1 ij.2).1
    · intro ij
      exact (averagedDistance_bounds f h hf N ij.1 ij.2).2
  obtain ⟨d, hd, φ, hφ, hlim⟩ := hc.tendsto_subseq hm
  refine ⟨d, φ, hφ, ?_, ?_⟩
  · intro i j
    exact ((continuous_apply (i,j)).tendsto d).comp hlim
  · intro i j
    exact ⟨hd.1 (i,j), hd.2 (i,j)⟩

/-- The subsequential distance is reflexive, symmetric, satisfies the triangle
inequality, and is invariant under every simultaneous natural translation. -/
theorem distance_properties_of_limits (f : ℕ → ℝ) (h : ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ h)
    (d : (ℕ × ℕ) → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ i j, Tendsto (fun N => averagedDistance f (φ N) i j) atTop (𝓝 (d (i,j)))) :
    (∀ i, d (i,i) = 0) ∧
    (∀ i j, d (i,j) = d (j,i)) ∧
    (∀ i j k, d (i,k) ≤ d (i,j) + d (j,k)) ∧
    (∀ i j t, d (i+t,j+t) = d (i,j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hz : Tendsto (fun N => averagedDistance f (φ N) i i) atTop (𝓝 0) := by
      simpa [averagedDistance, average] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    exact tendsto_nhds_unique (hlim i i) hz
  · intro i j
    have he : Tendsto (fun N => averagedDistance f (φ N) i j) atTop (𝓝 (d (j,i))) := by
      simpa [averagedDistance, abs_sub_comm] using hlim j i
    exact tendsto_nhds_unique (hlim i j) he
  · intro i j k
    exact le_of_tendsto_of_tendsto (hlim i k) ((hlim i j).add (hlim j k))
      (Filter.Eventually.of_forall (fun N => averagedDistance_triangle f (φ N) i j k))
  · intro i j t
    have hs := (average_shift_difference_tendsto_zero
      (fun n => |f (n+i)-f (n+j)|) h (abs_difference_bounds f h hf i j) t).comp hφ.tendsto_atTop
    have hz : Tendsto (fun N => averagedDistance f (φ N) (i+t) (j+t) -
        averagedDistance f (φ N) i j) atTop (𝓝 0) := by
      simpa [averagedDistance, Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
    have he := tendsto_nhds_unique ((hlim (i+t) (j+t)).sub (hlim i j)) hz
    linarith

end OMA.CoinCesaro489584

#print axioms OMA.CoinCesaro489584.average_shift_difference_le
#print axioms OMA.CoinCesaro489584.average_shift_difference_tendsto_zero
#print axioms OMA.CoinCesaro489584.exists_distance_limits
#print axioms OMA.CoinCesaro489584.distance_properties_of_limits


namespace OMA.CoinFiniteBudget489584

/-- A bound on all finite sums gives convergence to zero along denominations. -/
theorem tail_small_of_finite_budget (S : Set ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hbudget : ∀ T : Finset ℕ, (∀ s ∈ T, s ∈ S) → ∑ s ∈ T, w s ≤ B) :
    ∀ e : ℝ, 0 < e → ∃ a : ℕ, ∀ s ∈ S, a ≤ s → w s < e := by
  classical
  intro e he
  by_contra! hfail
  have many (k : ℕ) : ∃ T : Finset ℕ, T.card = k ∧ ∀ s ∈ T, s ∈ S ∧ e ≤ w s := by
    induction k with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨T, hc, hall⟩ := ih
      obtain ⟨s, hs, hbound, hweight⟩ := hfail (T.sup id + 1)
      have hnot : s ∉ T := by
        intro hm
        have hle : s ≤ T.sup id := Finset.le_sup (f := id) hm
        omega
      refine ⟨insert s T, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnot, hc]
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact ⟨hs, hweight⟩
        · exact hall t ht
  obtain ⟨k, hk⟩ := exists_nat_gt (B/e)
  have hbig : B < (k:ℝ)*e := (div_lt_iff₀ he).mp hk
  obtain ⟨T, hcard, hall⟩ := many k
  have hsum : (k:ℝ)*e ≤ ∑ s ∈ T, w s := by
    calc
      (k:ℝ)*e = ∑ _s ∈ T, e := by simp [hcard, nsmul_eq_mul]
      _ ≤ ∑ s ∈ T, w s := Finset.sum_le_sum (fun s hs => (hall s hs).2)
  exact (not_lt_of_ge (hsum.trans (hbudget T (fun s hs => (hall s hs).1)))) hbig

/-- Each distinct denomination in a normal multiset consumes one of its slots. -/
theorem sum_membership_le_card (T : Finset ℕ) (M : Multiset ℕ) :
    (∑ s ∈ T, if s ∈ M then (1:ℝ) else 0) ≤ (M.card:ℝ) := by
  classical
  let U := T.filter (fun s => s ∈ M)
  have hsub : U.val ≤ M := (Multiset.le_iff_subset U.nodup).2 (by
    intro s hs
    exact (Finset.mem_filter.mp (show s ∈ U from hs)).2)
  have hcard : U.card ≤ M.card := Multiset.card_le_card hsub
  calc
    (∑ s ∈ T, if s ∈ M then (1:ℝ) else 0) = ∑ _s ∈ U, (1:ℝ) := by
      simp only [U, Finset.sum_filter]
    _ = (U.card:ℝ) := by simp
    _ ≤ (M.card:ℝ) := by exact_mod_cast hcard

end OMA.CoinFiniteBudget489584

#print axioms OMA.CoinFiniteBudget489584.tail_small_of_finite_budget
#print axioms OMA.CoinFiniteBudget489584.sum_membership_le_card

/- Append after ConditionalClassification, CesaroDistance, and FiniteBudget.
The cardinalities, coin membership, and uniqueness below use original payments. -/

namespace OMA.CoinCesaroBudget489584

open Filter Topology OMA.S_mo_489584 OMA.CoinMaximum489584
open OMA.CoinCesaro489584 OMA.CoinFiniteBudget489584

noncomputable section

def occupancy (R : ℕ → Multiset ℕ) (s n : ℕ) : ℝ := if s ∈ R n then 1 else 0

def realRank (R : ℕ → Multiset ℕ) (n : ℕ) : ℝ := (R n).card

/-- The positive increment is exactly the event that the appended coin occurs
in the new unique optimum. -/
theorem absolute_rank_change {S : Set ℕ} (hu : UniqueSSR S) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (s : ℕ) (hs : s ∈ S) (n : ℕ) :
    |realRank R n-realRank R (n+s)| =
      2*occupancy R s (n+s) - (realRank R (n+s)-realRank R n) := by
  let T := s ::ₘ R n
  have hT : IsRep S (n+s) T := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | hm
      · exact hs
      · exact (hR n).1.1 a hm
    · change (s ::ₘ R n).sum = n+s
      rw [Multiset.sum_cons, (hR n).1.2, Nat.add_comm]
  have hupper : (R (n+s)).card ≤ (R n).card+1 := by
    simpa only [T, Multiset.card_cons] using (hR _).2 T hT
  by_cases hhit : s ∈ R (n+s)
  · obtain ⟨U, hU⟩ := Multiset.exists_cons_of_mem hhit
    have hsum := (hR (n+s)).1.2
    rw [hU, Multiset.sum_cons] at hsum
    have hrep : IsRep S n U := by
      refine ⟨?_, by omega⟩
      intro a ha
      apply (hR (n+s)).1.1
      rw [hU]
      exact Multiset.mem_cons.mpr (Or.inr ha)
    have hmin := (hR n).2 U hrep
    have hcard : (R (n+s)).card = U.card+1 := by rw [hU, Multiset.card_cons]
    have he : (R (n+s)).card = (R n).card+1 := by omega
    have hreal : realRank R (n+s) = realRank R n+1 := by
      unfold realRank
      exact_mod_cast he
    rw [hreal, occupancy, if_pos hhit, abs_of_nonpos (by linarith)]
    ring
  · have hlow : (R (n+s)).card ≤ (R n).card := by
      by_contra! hgt
      have hcard : T.card = (R (n+s)).card := by
        change (s ::ₘ R n).card = _
        rw [Multiset.card_cons]
        omega
      have hshort : IsShortest S (n+s) T := ⟨hT, fun V hV => hcard.trans_le ((hR _).2 V hV)⟩
      have heq := shortest_unique hu hshort (hR _)
      apply hhit
      rw [← heq]
      exact Multiset.mem_cons_self _ _
    have hr : realRank R (n+s) ≤ realRank R n := by
      unfold realRank
      exact_mod_cast hlow
    rw [occupancy, if_neg hhit, abs_of_nonneg (by linarith)]
    ring

private theorem average_change_identity {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n)) (s : ℕ) (hs : s ∈ S) (N : ℕ) :
    averagedDistance (realRank R) N 0 s =
      2*average (fun n => occupancy R s (n+s)) N -
        (average (fun n => realRank R (n+s)) N - average (realRank R) N) := by
  have hsum : (∑ n ∈ Finset.range N, |realRank R n-realRank R (n+s)|) =
      ∑ n ∈ Finset.range N, (2*occupancy R s (n+s)-(realRank R (n+s)-realRank R n)) :=
    Finset.sum_congr rfl (fun n _ => absolute_rank_change hu R hR s hs n)
  unfold averagedDistance average
  simp only [Nat.add_zero]
  rw [hsum]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem finite_occupancy_bound (R : ℕ → Multiset ℕ) (K : ℕ)
    (hK : ∀ n, (R n).card ≤ K) (T : Finset ℕ) (N : ℕ) :
    ∑ s ∈ T, 2*average (occupancy R s) N ≤ 2*(K:ℝ) := by
  classical
  by_cases hz : N = 0
  · subst N
    simp [average]
  have hp : 0 < (N:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
  have htotal : (∑ n ∈ Finset.range N, ∑ s ∈ T, occupancy R s n) ≤ (N:ℝ)*K := by
    calc
      _ ≤ ∑ _n ∈ Finset.range N, (K:ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        exact (sum_membership_le_card T (R n)).trans (by exact_mod_cast hK n)
      _ = _ := by simp [nsmul_eq_mul]
  have hfrac : (∑ n ∈ Finset.range N, ∑ s ∈ T, occupancy R s n)/(N:ℝ) ≤ K := by
    apply (div_le_iff₀ hp).mpr
    simpa only [mul_comm (K:ℝ) (N:ℝ)] using htotal
  unfold average
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
  linarith

/-- Finite total distance budget for denominations along the same extracted
Cesàro subsequence used for the additive distance. -/
theorem finite_distance_budget {S : Set ℕ} (hu : UniqueSSR S) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (K : ℕ) (hK : ∀ n, (R n).card ≤ K)
    (d : ℕ × ℕ → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ i j, Tendsto (fun n => averagedDistance (realRank R) (φ n) i j)
      atTop (𝓝 (d (i,j)))) (T : Finset ℕ) (hT : ∀ s ∈ T, s ∈ S) :
    ∑ s ∈ T, d (0,s) ≤ 2*(K:ℝ) := by
  classical
  have hphi : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hrank (n : ℕ) : 0 ≤ realRank R n ∧ realRank R n ≤ (K:ℝ) := by
    unfold realRank
    exact ⟨by positivity, by exact_mod_cast hK n⟩
  have hsingle (s : ℕ) (hs : s ∈ S) :
      Tendsto (fun j => 2*average (occupancy R s) (φ j)) atTop (𝓝 (d (0,s))) := by
    have hocc (n : ℕ) : 0 ≤ occupancy R s n ∧ occupancy R s n ≤ 1 := by
      by_cases hm : s ∈ R n <;> simp [occupancy, hm]
    have hdR := (average_shift_difference_tendsto_zero (realRank R) K hrank s).comp hphi
    have hdO := (average_shift_difference_tendsto_zero (occupancy R s) 1 hocc s).comp hphi
    have hexpr : Tendsto (fun j => averagedDistance (realRank R) (φ j) 0 s +
        (average (fun n => realRank R (n+s)) (φ j)-average (realRank R) (φ j)) -
        2*(average (fun n => occupancy R s (n+s)) (φ j)-average (occupancy R s) (φ j)))
        atTop (𝓝 (d (0,s))) := by
      simpa [Function.comp_def] using ((hlim 0 s).add hdR).sub (hdO.const_mul 2)
    apply hexpr.congr'
    filter_upwards with j
    rw [average_change_identity hu R hR s hs]
    ring
  have hsum : Tendsto (fun j => ∑ s ∈ T, 2*average (occupancy R s) (φ j))
      atTop (𝓝 (∑ s ∈ T, d (0,s))) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      have hs := hsingle a (hT a (Finset.mem_insert_self _ _))
      have hrest := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
      simpa only [Finset.sum_insert ha] using hs.add hrest
  exact le_of_tendsto_of_tendsto' hsum tendsto_const_nhds
    (fun j => finite_occupancy_bound R K hK T (φ j))

theorem denomination_distance_tends_to_zero {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (K : ℕ) (hK : ∀ n, (R n).card ≤ K) (d : ℕ × ℕ → ℝ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ i j, Tendsto (fun n => averagedDistance (realRank R) (φ n) i j)
      atTop (𝓝 (d (i,j)))) :
    ∀ e : ℝ, 0 < e → ∃ a : ℕ, ∀ s ∈ S, a ≤ s → d (0,s) < e :=
  tail_small_of_finite_budget S (fun s => d (0,s)) (2*(K:ℝ))
    (finite_distance_budget hu R hR K hK d φ hφ hlim)

end
end OMA.CoinCesaroBudget489584

#print axioms OMA.CoinCesaroBudget489584.absolute_rank_change
#print axioms OMA.CoinCesaroBudget489584.finite_distance_budget
#print axioms OMA.CoinCesaroBudget489584.denomination_distance_tends_to_zero

/- Append to ProfileCore. The subsequence and the translation distance are
constructed from the actual integer shortest-payment lengths. -/
namespace OMA.CoinProfileFromPayments489584

open Filter Topology OMA.S_mo_489584 OMA.CoinMaximum489584
open OMA.CoinFiniteKernel489584 OMA.CoinPeriodProfile489584
open OMA.CoinProfileAssembly489584 OMA.CoinProfileEndpoints489584
open OMA.CoinCesaro489584 OMA.CoinCesaroBudget489584

theorem rareFailures_of_zero_distance (f : ℕ → ℕ) (p : ℕ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hz : Tendsto (fun j => averagedDistance (fun n => (f n : ℝ)) (φ j) 0 p)
      atTop (𝓝 0)) : RareFailures f p := by
  apply rareFailures_of_small_sums
  intro B hB
  let a := fun j : ℕ =>
    (∑ n ∈ Finset.range (φ j), |(f (n+p) : ℝ) - (f n : ℝ)|) / (φ j : ℝ)
  have hzero : Tendsto a atTop (𝓝 0) := by
    simpa only [a, averagedDistance, average, Nat.add_zero, abs_sub_comm] using hz
  have hscaled : Tendsto (fun j => (2*(B:ℝ))*a j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hzero.const_mul (2*(B:ℝ))
  have hlt : ∀ᶠ j in atTop, (2*(B:ℝ))*a j < 1 :=
    (tendsto_order.1 hscaled).2 1 zero_lt_one
  have hge : ∀ᶠ j in atTop, 2*B ≤ φ j :=
    hφ.tendsto_atTop.eventually (eventually_ge_atTop (2*B))
  obtain ⟨j, hj, hv⟩ := (hge.and hlt).exists
  have hpos : 0 < (φ j : ℝ) := by exact_mod_cast (show 0 < φ j by omega)
  have hfrac : ((2*(B:ℝ))*
      (∑ n ∈ Finset.range (φ j), |(f (n+p):ℝ)-(f n:ℝ)|)) / (φ j:ℝ) < 1 := by
    simpa only [a, mul_div_assoc] using hv
  exact ⟨φ j, hj, by simpa only [one_mul] using (div_lt_iff₀ hpos).1 hfrac⟩

/-- On the bounded-length branch, the original gap and uniqueness hypotheses
produce the full period and lower-layer progression obstruction. -/
theorem bounded_payments_profile {S : Set ℕ} (hu : UniqueSSR S)
    (hgap : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (K : ℕ) (hK : ∀ n, (R n).card ≤ K) :
    ∃ p H : ℕ, 0 < p ∧ 2 ≤ H ∧ (∃ A : ℕ, ∀ s ∈ S, A ≤ s → p ∣ s) ∧
      (∃ A : ℕ, ∀ n ≥ A, (R (p*n)).card ≤ H) ∧
      ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H := by
  have hrank (n : ℕ) : 0 ≤ realRank R n ∧ realRank R n ≤ (K:ℝ) := by
    unfold realRank
    exact ⟨by positivity, by exact_mod_cast hK n⟩
  obtain ⟨d, φ, hφ, hlim, hb⟩ := exists_distance_limits (realRank R) K hrank
  obtain ⟨hrefl, hsymm, htriangle, hshift⟩ :=
    distance_properties_of_limits (realRank R) K hrank d φ hφ hlim
  let D : AdditiveDistance := {
    dist := fun i j => d (i,j)
    nonneg := fun i j => (hb i j).1
    symm := hsymm
    triangle := htriangle
    shift := hshift }
  have hrare (p : ℕ) (hp : D.dist 0 p = 0) :
      RareFailures (fun n => (R n).card) p := by
    change d (0,p) = 0 at hp
    apply rareFailures_of_zero_distance _ p φ hφ
    have h := hlim 0 p
    rw [hp] at h
    have hfun : (fun n : ℕ => ((R n).card : ℝ)) = realRank R := by
      funext n
      rfl
    rw [hfun]
    exact h
  have htail := denomination_distance_tends_to_zero hu R hR K hK d φ hφ hlim
  have hinf := denominations_unbounded_of_bounded_payments R hR K hK
  obtain ⟨p,H,hp,hdiv,⟨A,hA⟩,hprogress⟩ :=
    zero_class_profile hu hinf R hR K hK D hrefl htail hrare
  exact ⟨p,H,hp,height_at_least_two_of_unbounded_gaps hgap R hR p H A hp hA,
    hdiv,⟨A,hA⟩,hprogress⟩

/-- A direct source-level reduction, including the choice of the unique
shortest payments at every amount and the exceptional zero amount. -/
theorem binary_or_profile {S : Set ℕ} (hpos : ∀ a ∈ S, 0 < a)
    (hg : ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a)
    (hgap : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c)
    (hu : UniqueSSR S) :
    S = Set.range (fun k : ℕ => 2^k) ∨
    ∃ (R : ℕ → Multiset ℕ) (K p H : ℕ), (∀ n, IsShortest S n (R n)) ∧
      (∀ n, (R n).card ≤ K) ∧ 0 < p ∧ 2 ≤ H ∧
      (∃ A : ℕ, ∀ s ∈ S, A ≤ s → p ∣ s) ∧
      (∃ A : ℕ, ∀ n ≥ A, (R (p*n)).card ≤ H) ∧
      ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H := by
  classical
  have hex (n : ℕ) : ∃ M, IsShortest S n M := by
    cases n with
    | zero => exact ⟨0, by simp [IsShortest, IsRep]⟩
    | succ n =>
      obtain ⟨M, hm, hmin, _⟩ := hu (n+1) (by omega)
      exact ⟨M, hm, hmin⟩
  choose R hR using hex
  rcases binary_or_bounded_shortest_lengths hpos hg hu R hR with hbinary | ⟨K,hK⟩
  · exact Or.inl hbinary
  · obtain ⟨p,H,hp,hH,hdiv,hbound,hprogress⟩ := bounded_payments_profile hu hgap R hR K hK
    exact Or.inr ⟨R,K,p,H,hR,hK,hp,hH,hdiv,hbound,hprogress⟩

end OMA.CoinProfileFromPayments489584

#print axioms OMA.CoinProfileFromPayments489584.rareFailures_of_zero_distance
#print axioms OMA.CoinProfileFromPayments489584.bounded_payments_profile
#print axioms OMA.CoinProfileFromPayments489584.binary_or_profile

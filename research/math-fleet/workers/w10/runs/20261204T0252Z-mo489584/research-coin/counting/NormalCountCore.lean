
/- BEGIN WordCountCore.lean -/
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
open scoped Classical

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
    _ ≤ _ := by
      rw [Finset.card_range]
      exact Nat.add_le_add_left (Finset.card_image_le
        (s := denomPrefix {s | p*s ∈ S} X) (f := (p*·))) A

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
    have hzS : p*z ∈ S := by rw [← hz]; exact hsS
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨z, mem_denomPrefix.mpr ⟨hzS, hzX⟩, hz.symm⟩)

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
    let cons (a : ℕ) (v : Fin j → ℕ) : Fin (j+1) → ℕ := Fin.cases a v
    let F (a : ℕ) := (alphabetWords A j).image (cons a)
    let J (a : ℕ) := (failingWords A g (b+a) j).image (cons a)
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
      have hcons : cons (w 0) v = w := by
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


namespace OMA.CoinWordGrowth489584

/-- A power cutoff for every natural X, including points between consecutive
perfect powers. The coefficient is independent of X. -/
theorem exists_power_cutoff (l X : ℕ) (hl : 0 < l) :
    ∃ y : ℕ, 0 < y ∧ X ≤ y^l ∧ y^l ≤ 2^l*(X+1) := by
  have hex : ∃ y : ℕ, 0 < y ∧ X ≤ y^l :=
    ⟨X+1,by omega,(Nat.le_succ _).trans (Nat.le_self_pow (by omega : l ≠ 0) _)⟩
  let y := Nat.find hex
  obtain ⟨hy,hX⟩ : 0 < y ∧ X ≤ y^l := Nat.find_spec hex
  refine ⟨y,hy,hX,?_⟩
  by_cases hy1 : y = 1
  · rw [hy1,one_pow]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  · have hy2 : 0 < y-1 := by omega
    have hsmall : (y-1)^l < X := by
      by_contra! h
      have := Nat.find_min' hex ⟨hy2,h⟩
      change y ≤ y-1 at this
      omega
    calc
      _ ≤ (2*(y-1))^l := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Absorb the first-failure term in the unrestricted word count. -/
theorem critical_power_bound (h m s l U V : ℕ) (hl : h+1 ≤ l)
    (hm : m^(h+1) ≤ U+(h+1)*s*m^h) (hs : s^l ≤ V) :
    m^(h+1) ≤ 2*U+(2*(h+1))^(h+1)*(V+1) := by
  by_cases hsmall : m ≤ 2*(h+1)*s
  · have hs' : s^(h+1) ≤ V+1 := by
      by_cases hz : s = 0
      · simp [hz]
      · exact (Nat.pow_le_pow_right (by omega : 0 < s) hl).trans (hs.trans (Nat.le_succ _))
    calc
      _ ≤ (2*(h+1)*s)^(h+1) := Nat.pow_le_pow_left hsmall _
      _ = (2*(h+1))^(h+1)*s^(h+1) := mul_pow _ _ _
      _ ≤ (2*(h+1))^(h+1)*(V+1) := Nat.mul_le_mul_left _ hs'
      _ ≤ _ := Nat.le_add_left _ _
  · have hh := Nat.mul_le_mul_right (m^h) (show 2*(h+1)*s ≤ m by omega)
    have hhalf : 2*((h+1)*s*m^h) ≤ m^(h+1) := by
      calc
        _ = (2*(h+1)*s)*m^h := by ring
        _ ≤ m*m^h := hh
        _ = _ := by rw [pow_succ,Nat.mul_comm]
    omega

/-- Critical global growth with coefficients fixed across all amounts. -/
theorem critical_power_linear (h l U V : ℕ) (hl : h+1 ≤ l) (M L : ℕ → ℕ)
    (hm : ∀ n, (M n)^(h+1) ≤ U*(n+1)+(h+1)*L n*(M n)^h)
    (hs : ∀ n, (L n)^l ≤ V*(n+1)) :
    ∃ C : ℕ, ∀ n, (M n)^(h+1) ≤ C*(n+1) := by
  refine ⟨2*U+(2*(h+1))^(h+1)*(V+1),?_⟩
  intro n
  have hh := critical_power_bound h (M n) (L n) l _ _ hl (hm n) (hs n)
  have hv : V*(n+1)+1 ≤ (V+1)*(n+1) := by rw [Nat.succ_mul]; omega
  calc
    _ ≤ _ := hh
    _ ≤ 2*(U*(n+1))+(2*(h+1))^(h+1)*((V+1)*(n+1)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _
    _ = _ := by ring

/-- An elementary fixed-threshold substitute for comparing real fractional
powers. For every integer coefficient, the lower-order term is at most the
scale plus an absolute constant, independent of the scale. -/
theorem subcritical_product (h l CM CL v m s X : ℕ) (hl : h+2 ≤ l)
    (hm : m^(h+1) ≤ CM*X) (hs : s^l ≤ CL*X) :
    let F := v*(CM+1)
    let D := v*F^h
    let T := (CL+1)*D
    v*m^h*s ≤ D*T^(h+1) + X := by
  dsimp only
  let F := v*(CM+1)
  let D := v*F^h
  let T := (CL+1)*D
  change v*m^h*s ≤ D*T^(h+1)+X
  by_cases hlarge : F*s ≤ m
  · have hbound : (CM+1)*(v*m^h*s) ≤ (CM+1)*X := calc
      _ = (F*s)*m^h := by dsimp [F]; ring
      _ ≤ m*m^h := Nat.mul_le_mul_right _ hlarge
      _ = m^(h+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ CM*X := hm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
    exact (Nat.le_of_mul_le_mul_left hbound (by omega)).trans (Nat.le_add_left _ _)
  · have hb : v*m^h*s ≤ D*s^(h+1) := calc
      _ ≤ v*(F*s)^h*s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega : m ≤ F*s) h))
      _ = _ := by dsimp [D]; rw [mul_pow,pow_succ]; ring
    by_cases hsmall : s ≤ T
    · exact hb.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall _)).trans
        (Nat.le_add_right _ _))
    · have hsp : 0 < s := by omega
      have hbound : (CL+1)*(D*s^(h+1)) ≤ (CL+1)*X := calc
        _ = T*s^(h+1) := by dsimp [T]; ring
        _ ≤ s*s^(h+1) := Nat.mul_le_mul_right _ (by omega)
        _ = s^(h+2) := by rw [show h+2=(h+1)+1 by omega, pow_succ s (h+1),Nat.mul_comm]
        _ ≤ s^l := Nat.pow_le_pow_right hsp hl
        _ ≤ CL*X := hs
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact hb.trans ((Nat.le_of_mul_le_mul_left hbound (by omega)).trans (Nat.le_add_left _ _))

/-- The little-o bound in precisely the affine-error form required by the
finite Laplace lemma. -/
theorem subcritical_affine_error (h l CM CL : ℕ) (hl : h+2 ≤ l) (M L : ℕ → ℕ)
    (hm : ∀ n, (M n)^(h+1) ≤ CM*(n+1)) (hs : ∀ n, (L n)^l ≤ CL*(n+1)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      (((M n)^h*L n : ℕ):ℝ) ≤ C+ε*(n:ℝ) := by
  intro ε he
  obtain ⟨v,hv⟩ := exists_nat_gt (1/ε)
  have hvpos : 0 < (v:ℝ) := (div_pos zero_lt_one he).trans hv
  have hrec : 1/(v:ℝ) ≤ ε := (div_le_iff₀ hvpos).2 (by
    have hh := (div_lt_iff₀ he).1 hv
    linarith)
  let F := v*(CM+1)
  let D := v*F^h
  let T := (CL+1)*D
  let C₀ := D*T^(h+1)+1
  refine ⟨(C₀:ℝ)/v,?_⟩
  intro n
  have hn := subcritical_product h l CM CL v (M n) (L n) (n+1) hl (hm n) (hs n)
  have hn' : v*((M n)^h*L n) ≤ C₀+n := by
    change v*(M n)^h*L n ≤ D*T^(h+1)+(n+1) at hn
    dsimp [C₀]
    simpa only [Nat.mul_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hn
  have hc : (v:ℝ)*(((M n)^h*L n : ℕ):ℝ) ≤ (C₀:ℝ)+n := by exact_mod_cast hn'
  calc
    _ ≤ ((C₀:ℝ)+n)/v := (le_div_iff₀ hvpos).2 (by simpa only [mul_comm] using hc)
    _ = (C₀:ℝ)/v+(1/(v:ℝ))*(n:ℝ) := by ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hrec (Nat.cast_nonneg n)) _

end OMA.CoinWordGrowth489584

#print axioms OMA.CoinWordGrowth489584.exists_power_cutoff
#print axioms OMA.CoinWordGrowth489584.critical_power_bound
#print axioms OMA.CoinWordGrowth489584.critical_power_linear
#print axioms OMA.CoinWordGrowth489584.subcritical_product
#print axioms OMA.CoinWordGrowth489584.subcritical_affine_error

/- Append after IntegerWordGrowth. -/
namespace OMA.CoinWordGrowth489584

theorem affine_power_linear (a c h C : ℕ) (M : ℕ → ℕ)
    (hm : ∀ n, (M n)^h ≤ C*(n+1)) :
    ∃ K : ℕ, ∀ n, (a+c*M n)^h ≤ K*(n+1) := by
  refine ⟨(a+c)^h*(C+1),?_⟩
  intro n
  let z := max 1 (M n)
  have hz : 1 ≤ z := le_max_left _ _
  have hzm : M n ≤ z := le_max_right _ _
  have hbase : a+c*M n ≤ (a+c)*z := by
    have ha : a ≤ a*z := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left a hz
    rw [Nat.add_mul]
    exact Nat.add_le_add ha (Nat.mul_le_mul_left c hzm)
  have hzp : z^h ≤ (C+1)*(n+1) := by
    by_cases hp : 1 ≤ M n
    · rw [show z = M n from max_eq_right hp]
      exact (hm n).trans (Nat.mul_le_mul_right (n+1) (Nat.le_succ _))
    · have hz1 : z = 1 := max_eq_left (by omega)
      rw [hz1,one_pow]
      exact Nat.mul_pos (by omega) (by omega)
  calc
    _ ≤ ((a+c)*z)^h := Nat.pow_le_pow_left hbase h
    _ = (a+c)^h*z^h := mul_pow _ _ _
    _ ≤ (a+c)^h*((C+1)*(n+1)) := Nat.mul_le_mul_left _ hzp
    _ = _ := by ring

/-- The integer upper root required by the positive and negative partner
bounds can be chosen at every actual p-scaled prefix. -/
theorem exists_uniform_link_scale (l p a c : ℕ) (hl : 0 < l) :
    ∃ (Y : ℕ → ℕ) (C : ℕ), (∀ n, 0 < Y n ∧ p*n ≤ (Y n)^l) ∧
      ∀ n, (a+c*Y n)^l ≤ C*(n+1) := by
  classical
  choose Y hY using fun n : ℕ => exists_power_cutoff l (p*n) hl
  have hpow (n : ℕ) : (Y n)^l ≤ (2^l*(p+1))*(n+1) := calc
    _ ≤ 2^l*(p*n+1) := (hY n).2.2
    _ ≤ 2^l*((p+1)*(n+1)) := Nat.mul_le_mul_left _ (by ring_nf; omega)
    _ = _ := by ring
  obtain ⟨C,hC⟩ := affine_power_linear a c l _ Y hpow
  exact ⟨Y,C,fun n => ⟨(hY n).1,(hY n).2.1⟩,hC⟩

/-- A finite sandwich with fixed additive exceptions and error coefficients
supplies the real affine-error premise of the analytic moment theorem. -/
theorem affine_error_of_word_sandwich (h l CM CL a b c₀ c₁ : ℕ)
    (hl : h+2 ≤ l) (M L : ℕ → ℕ) (B : ℕ → ℝ) (slope : ℝ)
    (hm : ∀ n, (M n)^(h+1) ≤ CM*(n+1))
    (hs : ∀ n, (L n)^l ≤ CL*(n+1))
    (herr : ∀ n : ℕ, |B n - slope*(n:ℝ)| ≤
      ((c₀+c₁*(a+M n)^h*(b+L n) : ℕ):ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |B n-slope*(n:ℝ)| ≤ C+ε*(n:ℝ) := by
  obtain ⟨CM',hM'⟩ := affine_power_linear a 1 (h+1) CM M hm
  obtain ⟨CL',hL'⟩ := affine_power_linear (c₁*b) c₁ l CL L hs
  intro ε he
  obtain ⟨C,hC⟩ := subcritical_affine_error h l CM' CL' hl
    (fun n => a+1*M n) (fun n => c₁*b+c₁*L n) hM' hL' ε he
  refine ⟨(c₀:ℝ)+C,?_⟩
  intro n
  have heq : c₀+c₁*(a+M n)^h*(b+L n) =
      c₀+(a+1*M n)^h*(c₁*b+c₁*L n) := by ring
  calc
    _ ≤ _ := herr n
    _ = (c₀:ℝ)+(((a+1*M n)^h*(c₁*b+c₁*L n):ℕ):ℝ) := by rw [heq,Nat.cast_add]
    _ ≤ (c₀:ℝ)+(C+ε*n) := add_le_add_left (hC n) _
    _ = _ := by ring

end OMA.CoinWordGrowth489584

#print axioms OMA.CoinWordGrowth489584.affine_power_linear
#print axioms OMA.CoinWordGrowth489584.exists_uniform_link_scale
#print axioms OMA.CoinWordGrowth489584.affine_error_of_word_sandwich

/- END WordCountCore.lean -/

/- BEGIN PermutationWords.lean -/

namespace OMA.CoinPermutation489584

theorem exists_word_of_length (L : List ℕ) (H : ℕ) (hL : L.length = H) :
    ∃ w : Fin H → ℕ, List.ofFn w = L := by
  let w : Fin H → ℕ := fun i => L.get (Fin.cast hL.symm i)
  refine ⟨w, ?_⟩
  calc
    List.ofFn w = List.ofFn L.get := (List.ofFn_congr hL L.get).symm
    _ = L := List.ofFn_get L

/-- Injectively encoded orderings of one multiset number at most its factorial. -/
theorem card_le_factorial_of_permutations {α : Type*} [DecidableEq α]
    (F : Finset α) (encode : α → List ℕ) (hinj : Function.Injective encode)
    (L : List ℕ) (hperm : ∀ w ∈ F, (encode w).Perm L) :
    F.card ≤ L.length.factorial := by
  classical
  have hsub : F.image encode ⊆ L.permutations.toFinset := by
    intro U hU
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hU
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (hperm w hw))
  calc
    F.card = (F.image encode).card := (Finset.card_image_of_injective F hinj).symm
    _ ≤ L.permutations.toFinset.card := Finset.card_le_card hsub
    _ ≤ L.permutations.length := List.toFinset_card_le
    _ = L.length.factorial := List.length_permutations L

/-- Every distinct ordering occurs when a tuple family is exactly one
permutation fiber of a list without repeated entries. -/
theorem card_words_of_nodup {H : ℕ} (F : Finset (Fin H → ℕ))
    (L : List ℕ) (hlen : L.length = H) (hnd : L.Nodup)
    (hF : ∀ w, w ∈ F ↔ (List.ofFn w).Perm L) :
    F.card = H.factorial := by
  classical
  have heq : F.image List.ofFn = L.permutations.toFinset := by
    ext U
    constructor
    · intro hU
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hU
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr ((hF w).mp hw))
    · intro hU
      have hp := List.mem_permutations.mp (List.mem_toFinset.mp hU)
      obtain ⟨w, hw⟩ := exists_word_of_length U H (hp.length_eq.trans hlen)
      exact Finset.mem_image.mpr ⟨w, (hF w).mpr (by simpa only [hw] using hp), hw⟩
  calc
    F.card = (F.image List.ofFn).card :=
      (Finset.card_image_of_injective F List.ofFn_injective).symm
    _ = L.permutations.toFinset.card := congrArg Finset.card heq
    _ = L.permutations.length := List.toFinset_card_of_nodup (List.nodup_permutations L hnd)
    _ = H.factorial := by rw [List.length_permutations, hlen]

theorem card_eq_factorial_of_permutations {α : Type*} [DecidableEq α]
    (F : Finset α) (encode : α → List ℕ) (hinj : Function.Injective encode)
    (L : List ℕ) (hnd : L.Nodup)
    (hperm : ∀ w ∈ F, (encode w).Perm L)
    (hcover : ∀ U : List ℕ, U.Perm L → ∃ w ∈ F, encode w = U) :
    F.card = L.length.factorial := by
  classical
  have heq : F.image encode = L.permutations.toFinset := by
    ext U
    constructor
    · intro hU
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hU
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr (hperm w hw))
    · intro hU
      obtain ⟨w, hw, he⟩ := hcover U (List.mem_permutations.mp (List.mem_toFinset.mp hU))
      exact Finset.mem_image.mpr ⟨w, hw, he⟩
  calc
    F.card = (F.image encode).card := (Finset.card_image_of_injective F hinj).symm
    _ = L.permutations.toFinset.card := congrArg Finset.card heq
    _ = L.permutations.length := List.toFinset_card_of_nodup (List.nodup_permutations L hnd)
    _ = L.length.factorial := List.length_permutations L

theorem scaled_ofFn_injective {H p : ℕ} (hp : 0 < p) :
    Function.Injective (fun w : Fin H → ℕ => List.ofFn (fun i => p * w i)) := by
  intro w v he
  have hf := List.ofFn_injective he
  funext i
  have hi := congrFun hf i
  exact (Nat.le_of_mul_le_mul_left hi.le hp).antisymm
    (Nat.le_of_mul_le_mul_left hi.ge hp)

theorem map_mul_div_eq (p : ℕ) (L : List ℕ) (hdiv : ∀ s ∈ L, p ∣ s) :
    (L.map (fun s => s / p)).map (fun s => p*s) = L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : p * (a / p) = a := Nat.mul_div_cancel' (hdiv a (by simp))
    have htail : ∀ s ∈ L, p ∣ s := fun s hs => hdiv s (by simp [hs])
    simp only [List.map_cons, ha, ih htail]

theorem word_sum_fiber_total {α : Type*} [DecidableEq α] (F : Finset α)
    (value : α → ℕ) (X : ℕ) (hbound : ∀ w ∈ F, value w ≤ X) :
    ∑ n ∈ Finset.range (X+1), (F.filter (fun w => value w = n)).card = F.card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    (∑ w ∈ F, ∑ n ∈ Finset.range (X+1), if value w = n then 1 else 0) =
        ∑ _w ∈ F, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro w hw
      simp [hbound w hw, Nat.lt_succ_iff]
    _ = F.card := by simp

end OMA.CoinPermutation489584

#print axioms OMA.CoinPermutation489584.exists_word_of_length
#print axioms OMA.CoinPermutation489584.card_le_factorial_of_permutations
#print axioms OMA.CoinPermutation489584.card_words_of_nodup
#print axioms OMA.CoinPermutation489584.card_eq_factorial_of_permutations
#print axioms OMA.CoinPermutation489584.scaled_ofFn_injective
#print axioms OMA.CoinPermutation489584.map_mul_div_eq
#print axioms OMA.CoinPermutation489584.word_sum_fiber_total

/- END PermutationWords.lean -/

/- BEGIN NormalWordsSuffix.lean -/
/- Append after ConditionalClassification, WordSandwichSuffix and PermutationWords. -/
namespace OMA.CoinNormalCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584
open OMA.CoinAnalytic489584 OMA.CoinPermutation489584

noncomputable def wordFiber (S : Set ℕ) (p H X n : ℕ) : Finset (Fin H → ℕ) :=
  (orderedPrefix {s | p*s ∈ S} H X).filter (fun w => ∑ i, w i = n)

theorem scaled_word_isRep {S : Set ℕ} {p H n : ℕ} (w : Fin H → ℕ)
    (hS : ∀ i, p*w i ∈ S) (hn : ∑ i, w i = n) :
    IsRep S (p*n) (List.ofFn (fun i => p*w i) : Multiset ℕ) := by
  constructor
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha)
    exact hS i
  · simp only [Multiset.sum_coe, List.sum_ofFn, ← Finset.mul_sum, hn]

theorem normal_word_perm {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {p H X n : ℕ} (hcard : (R (p*n)).card = H)
    (w : Fin H → ℕ) (hw : w ∈ wordFiber S p H X n) :
    (List.ofFn (fun i => p*w i)).Perm (R (p*n)).toList := by
  obtain ⟨hprefix, hsum⟩ := Finset.mem_filter.mp hw
  obtain ⟨hS, _⟩ := mem_orderedPrefix.mp hprefix
  have hrep := scaled_word_isRep w hS hsum
  have hlen : (List.ofFn (fun i => p*w i) : Multiset ℕ).card = H := by simp
  have hshort : IsShortest S (p*n) (List.ofFn (fun i => p*w i) : Multiset ℕ) := by
    refine ⟨hrep, ?_⟩
    intro T hT
    have h := (hR (p*n)).2 T hT
    omega
  have he := shortest_unique hu hshort (hR (p*n))
  apply Multiset.coe_eq_coe.mp
  simpa only [Multiset.coe_toList] using he

theorem normal_fiber_card_le {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {p H X n : ℕ} (hp : 0 < p) (hcard : (R (p*n)).card = H) :
    (wordFiber S p H X n).card ≤ H.factorial := by
  have h := card_le_factorial_of_permutations (wordFiber S p H X n)
    (fun w => List.ofFn (fun i => p*w i)) (scaled_ofFn_injective hp)
    (R (p*n)).toList (normal_word_perm hu R hR hcard)
  simpa only [Multiset.length_toList, hcard] using h

theorem normal_fiber_card_eq {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {p H X n : ℕ} (hp : 0 < p) (hnX : n ≤ X)
    (hcard : (R (p*n)).card = H) (hnd : (R (p*n)).Nodup)
    (hpure : ∀ a ∈ R (p*n), p ∣ a) :
    (wordFiber S p H X n).card = H.factorial := by
  classical
  have hlist : (R (p*n)).toList.Nodup := by
    apply Multiset.coe_nodup.mp
    simpa only [Multiset.coe_toList] using hnd
  have hcover (V : List ℕ) (hV : V.Perm (R (p*n)).toList) :
      ∃ w ∈ wordFiber S p H X n, List.ofFn (fun i => p*w i) = V := by
    have hmem (a : ℕ) (ha : a ∈ V) : a ∈ R (p*n) :=
      Multiset.mem_toList.mp (hV.mem_iff.mp ha)
    have hdiv : ∀ a ∈ V, p ∣ a := fun a ha => hpure a (hmem a ha)
    have hlen : (V.map (fun a => a/p)).length = H := by
      rw [List.length_map, hV.length_eq, Multiset.length_toList, hcard]
    obtain ⟨w, hw⟩ := exists_word_of_length (V.map (fun a => a/p)) H hlen
    have hencoded : List.ofFn (fun i => p*w i) = V := by
      calc
        _ = (List.ofFn w).map (fun a => p*a) := by simp
        _ = (V.map (fun a => a/p)).map (fun a => p*a) := by rw [hw]
        _ = V := map_mul_div_eq p V hdiv
    have hs (i : Fin H) : p*w i ∈ S := by
      have hi : p*w i ∈ List.ofFn (fun j => p*w j) := List.mem_ofFn.mpr ⟨i, rfl⟩
      rw [hencoded] at hi
      exact (hR (p*n)).1.1 _ (hmem _ hi)
    have hscale : p * (∑ i, w i) = p*n := by
      calc
        _ = (List.ofFn (fun i => p*w i)).sum := by simp [Finset.mul_sum]
        _ = V.sum := by rw [hencoded]
        _ = (R (p*n)).toList.sum := hV.sum_eq
        _ = p*n := by
          change ((R (p*n)).toList : Multiset ℕ).sum = p*n
          rw [Multiset.coe_toList]
          exact (hR (p*n)).1.2
    have hsum : ∑ i, w i = n :=
      (Nat.le_of_mul_le_mul_left hscale.le hp).antisymm
        (Nat.le_of_mul_le_mul_left hscale.ge hp)
    refine ⟨w, Finset.mem_filter.mpr ⟨mem_orderedPrefix.mpr ⟨hs, ?_⟩, hsum⟩, hencoded⟩
    rw [hsum]
    exact hnX
  have he := card_eq_factorial_of_permutations (wordFiber S p H X n)
    (fun w => List.ofFn (fun i => p*w i)) (scaled_ofFn_injective hp)
    (R (p*n)).toList hlist (normal_word_perm hu R hR hcard) hcover
  simpa only [Multiset.length_toList, hcard] using he

end OMA.CoinNormalCount489584

#print axioms OMA.CoinNormalCount489584.scaled_word_isRep
#print axioms OMA.CoinNormalCount489584.normal_word_perm
#print axioms OMA.CoinNormalCount489584.normal_fiber_card_le
#print axioms OMA.CoinNormalCount489584.normal_fiber_card_eq

/- END NormalWordsSuffix.lean -/

/- Normal-family grouping prefix. -/
/- Append after NormalWordsSuffix, CriticalWordCountSuffix and ScaledWordLinksSuffix. -/
namespace OMA.CoinWordCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinAnalytic489584
open OMA.CoinNormalCount489584 OMA.CoinPermutation489584

theorem card_normal_orderedPrefix_le {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p H X : ℕ) (hp : 0 < p) :
    ((orderedPrefix {s | p*s ∈ S} H X).filter
      (fun w => (R (p*∑ i, w i)).card = H)).card ≤ H.factorial*(X+1) := by
  classical
  let F := (orderedPrefix {s | p*s ∈ S} H X).filter
    (fun w => (R (p*∑ i, w i)).card = H)
  let val := fun w : Fin H → ℕ => ∑ i, w i
  have hcap (w : Fin H → ℕ) (hw : w ∈ F) : val w ≤ X :=
    (mem_orderedPrefix.mp (Finset.mem_filter.mp hw).1).2
  have hsmall (n : ℕ) : (F.filter (fun w => val w = n)).card ≤ H.factorial := by
    let T := F.filter (fun w => val w = n)
    rcases Finset.eq_empty_or_nonempty T with hz | ⟨w,hw⟩
    · simpa only [show F.filter (fun w => val w = n) = ∅ from hz, Finset.card_empty]
        using Nat.zero_le H.factorial
    · obtain ⟨hF,hsum⟩ := Finset.mem_filter.mp hw
      have hr : (R (p*val w)).card = H := (Finset.mem_filter.mp hF).2
      rw [hsum] at hr
      apply le_trans (b := (wordFiber S p H X n).card)
      · apply Finset.card_le_card
        intro v hv
        obtain ⟨hV,hval⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hV).1,hval⟩
      · exact normal_fiber_card_le hu R hR hp hr
  calc
    F.card = ∑ n ∈ Finset.range (X+1), (F.filter (fun w => val w=n)).card :=
      (word_sum_fiber_total F val X hcap).symm
    _ ≤ ∑ _n ∈ Finset.range (X+1), H.factorial := Finset.sum_le_sum (fun n _ => hsmall n)
    _ = _ := by simp [Nat.mul_comm]


end OMA.CoinWordCount489584

#print axioms OMA.CoinWordCount489584.card_normal_orderedPrefix_le

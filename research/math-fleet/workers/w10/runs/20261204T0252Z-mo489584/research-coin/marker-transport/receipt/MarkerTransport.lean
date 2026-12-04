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

/-!
For every denomination y above the available binary powers through 2^k, an
optimum of y−1 of length at most k bounds all shortest lengths from y onward.
The proof only uses existence and uniqueness of shortest multiset representations.
-/
namespace OMA.CoinPredecessor489584

open OMA.S_mo_489584 OMA.CoinMaximum489584

private def lowPowers : ℕ → Multiset ℕ
  | 0 => 0
  | j + 1 => 2 ^ j ::ₘ lowPowers j

private theorem mem_lowPowers {a j : ℕ} :
    a ∈ lowPowers j ↔ ∃ i < j, a = 2 ^ i := by
  induction j with
  | zero => simp [lowPowers]
  | succ j ih =>
    rw [lowPowers, Multiset.mem_cons, ih]
    constructor
    · rintro (ha | ⟨i, hi, ha⟩)
      · exact ⟨j, by omega, ha⟩
      · exact ⟨i, by omega, ha⟩
    · rintro ⟨i, hi, ha⟩
      by_cases he : i = j
      · exact Or.inl (he ▸ ha)
      · exact Or.inr ⟨i, by omega, ha⟩

private theorem lowPowers_card (j : ℕ) : (lowPowers j).card = j := by
  induction j with
  | zero => simp [lowPowers]
  | succ j ih => simp [lowPowers, ih]

private theorem lowPowers_sum (j : ℕ) : (lowPowers j).sum + 1 = 2 ^ j := by
  induction j with
  | zero => simp [lowPowers]
  | succ j ih =>
    rw [lowPowers, Multiset.sum_cons, pow_succ]
    omega

private theorem lowPowers_nodup (j : ℕ) : (lowPowers j).Nodup := by
  induction j with
  | zero => simp [lowPowers]
  | succ j ih =>
    rw [lowPowers, Multiset.nodup_cons]
    refine ⟨?_, ih⟩
    intro he
    obtain ⟨i, hi, hpow⟩ := mem_lowPowers.mp he
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
    omega

private theorem cons_rep {S : Set ℕ} {a n : ℕ} {U : Multiset ℕ}
    (ha : a ∈ S) (hU : IsRep S n U) : IsRep S (a + n) (a ::ₘ U) := by
  refine ⟨?_, ?_⟩
  · intro b hb
    rcases Multiset.mem_cons.mp hb with h | h
    · exact h ▸ ha
    · exact hU.1 b h
  · rw [Multiset.sum_cons, hU.2]

private theorem eq_of_first_failure {S : Set ℕ} (hu : UniqueSSR S)
    {n m : ℕ} {V W : Multiset ℕ} (hV : IsShortest S n V)
    (hfailure : m < V.card) (hW : IsRep S n W) (hcard : W.card ≤ m + 1) :
    W = V := by
  apply shortest_unique hu _ hV
  refine ⟨hW, ?_⟩
  intro T hT
  have := hV.2 T hT
  omega

/-- Predecessor-rank ceiling on the entire tail after an actual denomination.
The positivity of S is available in the original problem but is unnecessary
for this bound on natural-number multiset representations. -/
theorem tail_le_predecessor {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {k y : ℕ} (hpows : ∀ i ≤ k, 2 ^ i ∈ S) (hy : y ∈ S)
    (habove : 2 ^ k < y) (hcount : (R (y - 1)).card ≤ k) :
    ∀ n ≥ y, (R n).card ≤ (R (y - 1)).card := by
  classical
  let m := (R (y - 1)).card
  have hm : m ≤ k := hcount
  have hpow_y : 2 ^ m < y :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans_lt habove
  have hypos : 0 < y := (Nat.zero_le _).trans_lt habove
  have hYP : y ∉ R (y - 1) := by
    intro hmem
    obtain ⟨U, he⟩ := Multiset.exists_cons_of_mem hmem
    have hs := (hR (y - 1)).1.2
    rw [he, Multiset.sum_cons] at hs
    omega
  have tail (t : ℕ) : (R (y + t)).card ≤ m := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_contra! hfail
      by_cases hsmall : t < 2 ^ m
      · obtain ⟨T, hexp, hsum, hcard⟩ := exists_binary_finset m t hsmall
        have hT : IsRep S t T.val := by
          refine ⟨?_, hsum⟩
          intro a ha
          obtain ⟨i, hi, he⟩ := hexp a (by simpa using ha)
          exact he ▸ hpows i (by omega)
        have hleft := eq_of_first_failure hu (hR (y+t)) hfail
          (cons_rep hy hT) (by simp only [Multiset.card_cons]; change T.card + 1 ≤ m + 1; omega)
        have hlen : m ≤ T.card := by
          rw [← hleft, Multiset.card_cons] at hfail
          change m < T.card + 1 at hfail
          omega
        have hsub : T.val ≤ lowPowers m := by
          apply (Multiset.le_iff_subset T.nodup).2
          intro a ha
          exact mem_lowPowers.mpr (hexp a (by simpa using ha))
        have heq := Multiset.eq_of_le_of_card_le hsub
          (show (lowPowers m).card ≤ T.val.card by rw [lowPowers_card]; exact hlen)
        have ht : t + 1 = 2 ^ m := by
          rw [← hsum, heq, lowPowers_sum]
        have hrightRep : IsRep S (y + t) (2 ^ m ::ₘ R (y - 1)) := by
          have he : 2 ^ m + (y - 1) = y+t := by omega
          rw [← he]
          exact cons_rep (hpows m hm) (hR (y - 1)).1
        have hright := eq_of_first_failure hu (hR (y+t)) hfail hrightRep
          (by rw [Multiset.card_cons])
        have hmem : y ∈ 2 ^ m ::ₘ R (y - 1) := by
          rw [hright, ← hleft]
          exact Multiset.mem_cons_self _ _
        rcases Multiset.mem_cons.mp hmem with he | he
        · omega
        · exact hYP he
      · have forced (i : ℕ) (hi : i ≤ m) :
            2 ^ i ::ₘ R (y + (t - 2 ^ i)) = R (y+t) := by
          have hp : 0 < 2 ^ i := Nat.pow_pos (by decide : 0 < 2)
          have hle : 2 ^ i ≤ t :=
            (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans (by omega)
          have hprev := ih (t - 2 ^ i) (by omega)
          apply eq_of_first_failure hu (hR (y+t)) hfail
          · have he : 2 ^ i + (y + (t - 2 ^ i)) = y+t := by omega
            rw [← he]
            exact cons_rep (hpows i (hi.trans hm)) (hR _).1
          · rw [Multiset.card_cons]
            omega
        have hsub : lowPowers (m+1) ≤ R (y+t) := by
          apply (Multiset.le_iff_subset (lowPowers_nodup _)).2
          intro a ha
          obtain ⟨i, hi, rfl⟩ := mem_lowPowers.mp ha
          rw [← forced i (by omega)]
          exact Multiset.mem_cons_self _ _
        have h0 := forced 0 (Nat.zero_le _)
        have hprev := ih (t-1) (by have hp : 0 < 2 ^ m := Nat.pow_pos (by decide); omega)
        have hupper : (R (y+t)).card ≤ m+1 := by
          rw [← h0, Multiset.card_cons, pow_zero]
          omega
        have heq := Multiset.eq_of_le_of_card_le hsub
          (show (R (y+t)).card ≤ (lowPowers (m+1)).card by rw [lowPowers_card]; exact hupper)
        have hs := lowPowers_sum (m+1)
        rw [heq, (hR _).1.2, pow_succ] at hs
        omega
  intro n hn
  have := tail (n-y)
  rwa [show y+(n-y)=n by omega] at this

/-- The ceiling from one coin applies at every later coin's predecessor. -/
theorem predecessor_antitone_on_high_coins {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {k : ℕ} (hpows : ∀ i ≤ k, 2 ^ i ∈ S)
    (hbound : ∀ y ∈ S, 2 ^ k < y → (R (y - 1)).card ≤ k) :
    AntitoneOn (fun y => (R (y - 1)).card) {y | y ∈ S ∧ 2 ^ k < y} := by
  intro y hy z _hz hyz
  by_cases he : y = z
  · subst z
    exact le_rfl
  · exact tail_le_predecessor hu R hR hpows hy.1 hy.2
      (hbound y hy.1 hy.2) (z - 1) (by omega)

/-- An actual extra coin after a complete binary prefix supplies the rank
hypothesis of the predecessor ceiling for every high denomination. -/
theorem tail_le_predecessor_of_binary_extra {S : Set ℕ}
    (hpos : ∀ a ∈ S, 0 < a)
    (hunbounded : ∀ b : ℕ, ∃ a ∈ S, b < a) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {k C : ℕ} (hC : C ∈ S) (hlo : 2 ^ k < C) (hhi : C < 2 ^ (k+1))
    (hpows : ∀ i ≤ k, 2 ^ i ∈ S) :
    ∀ y ∈ S, 2 ^ k < y → ∀ n ≥ y, (R n).card ≤ (R (y - 1)).card := by
  intro y hy hyB
  have hbound := global_length_bound_of_binary_extra hpos hunbounded hu R hR
    k C hC hlo hhi hpows (y - 1)
  exact tail_le_predecessor hu R hR hpows hy hyB hbound

/-- Interface guard with the externally named quantities B and m. -/
example {S : Set ℕ} (_hpos : ∀ a ∈ S, 0 < a) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (B k y m : ℕ) (hB : B = 2 ^ k) (hpows : ∀ i ≤ k, 2 ^ i ∈ S)
    (hy : y ∈ S) (hyB : B < y) (hm : m = (R (y - 1)).card)
    (hmk : m ≤ k) : ∀ n ≥ y, (R n).card ≤ m := by
  subst B
  subst m
  exact tail_le_predecessor hu R hR hpows hy hyB hmk

end OMA.CoinPredecessor489584

#print axioms OMA.CoinPredecessor489584.tail_le_predecessor
#print axioms OMA.CoinPredecessor489584.predecessor_antitone_on_high_coins
#print axioms OMA.CoinPredecessor489584.tail_le_predecessor_of_binary_extra

/-!
The single-step ray lemma. This suffix is a candidate until the associated
kernel receipt records a successful run. It does not prove the original root.
-/
namespace OMA.CoinPredecessor489584

open OMA.S_mo_489584 OMA.CoinMaximum489584

private def gridPowers (Q : ℕ) : ℕ → Multiset ℕ
  | 0 => 0
  | j + 1 => (2^j * Q) ::ₘ gridPowers Q j

private theorem mem_gridPowers {a Q j : ℕ} :
    a ∈ gridPowers Q j ↔ ∃ i < j, a = 2^i * Q := by
  induction j with
  | zero => simp [gridPowers]
  | succ j ih =>
    rw [gridPowers, Multiset.mem_cons, ih]
    constructor
    · rintro (ha | ⟨i, hi, ha⟩)
      · exact ⟨j, by omega, ha⟩
      · exact ⟨i, by omega, ha⟩
    · rintro ⟨i, hi, ha⟩
      by_cases he : i = j
      · exact Or.inl (he ▸ ha)
      · exact Or.inr ⟨i, by omega, ha⟩

private theorem gridPowers_card (Q j : ℕ) : (gridPowers Q j).card = j := by
  induction j with
  | zero => simp [gridPowers]
  | succ j ih => simp [gridPowers, ih]

private theorem gridPowers_sum (Q j : ℕ) :
    (gridPowers Q j).sum + Q = 2^j * Q := by
  induction j with
  | zero => simp [gridPowers]
  | succ j ih =>
    have hp : 2^(j+1) * Q = 2^j * Q + 2^j * Q := by
      rw [pow_succ, Nat.mul_right_comm, Nat.mul_two]
    rw [gridPowers, Multiset.sum_cons, hp]
    omega

private theorem gridPowers_nodup (Q j : ℕ) (hQ : 0 < Q) :
    (gridPowers Q j).Nodup := by
  induction j with
  | zero => simp [gridPowers]
  | succ j ih =>
    rw [gridPowers, Multiset.nodup_cons]
    refine ⟨?_, ih⟩
    intro hm
    obtain ⟨i, hi, he⟩ := mem_gridPowers.mp hm
    have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
    have := Nat.mul_lt_mul_of_pos_right hpow hQ
    omega

private theorem sum_map_scale (M : Multiset ℕ) (Q : ℕ) :
    (M.map (fun a => a*Q)).sum = M.sum * Q := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Nat.add_mul]

/-- Strictly below the all-ones value, binary expansion omits a digit. -/
private theorem exists_short_binary_scaled {S : Set ℕ} (Q j n : ℕ)
    (hpows : ∀ i < j, 2^i * Q ∈ S) (hn : n+1 < 2^j) :
    ∃ T : Multiset ℕ, IsRep S (n*Q) T ∧ T.card < j := by
  obtain ⟨D, hD, hsum, hcard⟩ := exists_binary_finset j n (by omega)
  have hsub : D.val ≤ lowPowers j := by
    apply (Multiset.le_iff_subset D.nodup).2
    intro a ha
    exact mem_lowPowers.mpr (hD a (by simpa using ha))
  have hlt : D.card < j := by
    by_contra! hge
    have he : D.val = lowPowers j := Multiset.eq_of_le_of_card_le hsub
      (by rw [lowPowers_card]; exact hge)
    have hs := lowPowers_sum j
    rw [← he, hsum] at hs
    omega
  refine ⟨D.val.map (fun a => a*Q), ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨i, hi, rfl⟩ := hD b (by simpa using hb)
    exact hpows i hi
  · rw [sum_map_scale, hsum]
  · simpa only [Multiset.card_map, Finset.card_def] using hlt

/-- A failed binary step from an optimum omitting that step propagates its
rank bound to the entire forward arithmetic progression. -/
theorem rank_step_ray {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (x Q q : ℕ) (hQ : 0 < Q) (hq : 1 ≤ q)
    (hfx : (R x).card = q)
    (hpows : ∀ i ≤ q, 2^i * Q ∈ S)
    (hx : 2^q * Q ≤ x) (homit : Q ∉ R x)
    (hstep : (R (x+Q)).card ≤ q) :
    ∀ t : ℕ, (R (x+Q+t*Q)).card ≤ q := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_contra! hfail
    have ht : 0 < t := by
      by_contra! he
      have he0 : t = 0 := by omega
      simp only [he0, Nat.zero_mul, Nat.add_zero] at hfail
      omega
    have forced (i : ℕ) (hi : i ≤ q) (hit : 2^i ≤ t) :
        (2^i * Q) ::ₘ R (x+Q+(t-2^i)*Q) = R (x+Q+t*Q) := by
      have hpow : 0 < 2^i := Nat.pow_pos (by decide)
      have hprev := ih (t-2^i) (by omega)
      have he : 2^i*Q + (x+Q+(t-2^i)*Q) = x+Q+t*Q := by
        have hm := congrArg (fun a : ℕ => a*Q) (Nat.sub_add_cancel hit)
        simp only [Nat.add_mul] at hm
        omega
      apply eq_of_first_failure hu (hR (x+Q+t*Q)) hfail
      · rw [← he]
        exact cons_rep (hpows i hi) (hR _).1
      · rw [Multiset.card_cons]
        omega
    have hzero := forced 0 (by omega) (by simpa only [pow_zero] using (show 1 ≤ t by omega))
    have hupper : (R (x+Q+t*Q)).card ≤ q+1 := by
      rw [← hzero, Multiset.card_cons]
      have hprev := ih (t-2^0) (by simp; omega)
      omega
    have hcard : (R (x+Q+t*Q)).card = q+1 := by omega
    by_cases hbig : 2^q ≤ t
    · have hsub : gridPowers Q (q+1) ≤ R (x+Q+t*Q) := by
        apply (Multiset.le_iff_subset (gridPowers_nodup Q _ hQ)).2
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_gridPowers.mp ha
        have hit : 2^i ≤ t :=
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ q)).trans hbig
        rw [← forced i (by omega) hit]
        exact Multiset.mem_cons_self _ _
      have he := Multiset.eq_of_le_of_card_le hsub
        (by rw [gridPowers_card]; exact hupper)
      have hs := gridPowers_sum Q (q+1)
      rw [he, (hR _).1.2] at hs
      have hm := Nat.mul_le_mul_right Q hbig
      have hp : 2^(q+1)*Q = 2^q*Q + 2^q*Q := by
        rw [pow_succ, Nat.mul_right_comm, Nat.mul_two]
      rw [hp] at hs
      omega
    · have hex : ∃ j : ℕ, t < 2^j := ⟨q, by omega⟩
      let j := Nat.find hex
      have hjt : t < 2^j := Nat.find_spec hex
      have hjq : j ≤ q := Nat.find_min' hex (by omega)
      have hjpos : 0 < j := by
        by_contra! he
        have hj0 : j = 0 := by omega
        simp only [hj0, pow_zero] at hjt
        omega
      have hjmin : ∀ i < j, 2^i ≤ t := by
        intro i hi
        have hnot := Nat.find_min hex hi
        omega
      have hsub : gridPowers Q j ≤ R (x+Q+t*Q) := by
        apply (Multiset.le_iff_subset (gridPowers_nodup Q _ hQ)).2
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_gridPowers.mp ha
        rw [← forced i (by omega) (hjmin i hi)]
        exact Multiset.mem_cons_self _ _
      obtain ⟨V, hV⟩ := Multiset.le_iff_exists_add.mp hsub
      have hVshort : IsShortest S V.sum V := by
        have hs := hR (x+Q+t*Q)
        rw [hV, add_comm (gridPowers Q j) V] at hs
        exact shortest_part hs
      have hVcard : j+V.card = q+1 := by
        rw [hV, Multiset.card_add, gridPowers_card] at hcard
        exact hcard
      let z := 2^j-1-t
      have hzt : z+t+1 = 2^j := by dsimp [z]; omega
      have hzlt : z < 2^(j-1) := by
        have hjm := hjmin (j-1) (by omega)
        have hjrec : j = (j-1)+1 := by omega
        have hp : 2^j = 2^(j-1)+2^(j-1) := by
          conv_lhs => rw [hjrec, pow_succ, Nat.mul_two]
        omega
      have hVs : V.sum+z*Q = x+Q := by
        have hs := (hR (x+Q+t*Q)).1.2
        rw [hV, Multiset.sum_add] at hs
        have hgrid := gridPowers_sum Q j
        have hm := congrArg (fun a : ℕ => a*Q) hzt
        simp only [Nat.add_mul, Nat.one_mul] at hm
        omega
      by_cases hz : z = 0
      · have he : 2^j*Q+x = x+Q+t*Q := by
          have hm := congrArg (fun a : ℕ => a*Q) hzt
          simp only [hz, Nat.zero_add, Nat.add_mul, Nat.one_mul] at hm
          omega
        have hother : (2^j*Q) ::ₘ R x = R (x+Q+t*Q) := by
          apply eq_of_first_failure hu (hR _) hfail
          · rw [← he]
            exact cons_rep (hpows j hjq) (hR x).1
          · rw [Multiset.card_cons, hfx]
        have hmem : Q ∈ (2^j*Q) ::ₘ R x := by
          rw [hother, ← hzero]
          exact Multiset.mem_cons.mpr (Or.inl (by simp))
        rcases Multiset.mem_cons.mp hmem with heq | hm
        · have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) hjpos
          have hlt := Nat.mul_lt_mul_of_pos_right hpow hQ
          simp only [pow_zero, Nat.one_mul] at hlt
          omega
        · exact homit hm
      · have hzpos : 0 < z := by omega
        obtain ⟨T, hT, hTc⟩ := exists_short_binary_scaled Q (j-1) (z-1)
          (fun i hi => hpows i (by omega)) (by omega)
        have hrep : IsRep S x (V+T) := by
          refine ⟨?_, ?_⟩
          · intro a ha
            rcases Multiset.mem_add.mp ha with hm | hm
            · exact hVshort.1.1 a hm
            · exact hT.1 a hm
          · rw [Multiset.sum_add, hT.2]
            have hm := congrArg (fun a : ℕ => a*Q)
              (show (z-1)+1=z by omega)
            simp only [Nat.add_mul, Nat.one_mul] at hm
            omega
        have hc := (hR x).2 (V+T) hrep
        rw [hfx, Multiset.card_add] at hc
        omega

end OMA.CoinPredecessor489584

#print axioms OMA.CoinPredecessor489584.rank_step_ray

/-! A changed multiplicity of a large coin also forces a rank-step ray.
Candidate until the exact source passes the kernel. -/
namespace OMA.CoinPredecessor489584
open OMA.S_mo_489584 OMA.CoinMaximum489584

theorem rank_step_ray_of_large_count_change {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (x Q q : ℕ) (hQ : 0 < Q) (hq : 1 ≤ q)
    (hfx : (R x).card = q)
    (hpows : ∀ i ≤ q, 2^i * Q ∈ S)
    (hx : 2^q * Q ≤ x)
    (hchange : ∃ c, 2^q * Q < c ∧ (R (x+Q)).count c ≠ (R x).count c)
    (hstep : (R (x+Q)).card ≤ q) :
    ∀ t : ℕ, (R (x+Q+t*Q)).card ≤ q := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_contra! hfail
    have ht : 0 < t := by
      by_contra! he
      have he0 : t = 0 := by omega
      simp only [he0, Nat.zero_mul, Nat.add_zero] at hfail
      omega
    have forced (i : ℕ) (hi : i ≤ q) (hit : 2^i ≤ t) :
        (2^i * Q) ::ₘ R (x+Q+(t-2^i)*Q) = R (x+Q+t*Q) := by
      have hpow : 0 < 2^i := Nat.pow_pos (by decide)
      have hprev := ih (t-2^i) (by omega)
      have he : 2^i*Q + (x+Q+(t-2^i)*Q) = x+Q+t*Q := by
        have hm := congrArg (fun a : ℕ => a*Q) (Nat.sub_add_cancel hit)
        simp only [Nat.add_mul] at hm
        omega
      apply eq_of_first_failure hu (hR (x+Q+t*Q)) hfail
      · rw [← he]
        exact cons_rep (hpows i hi) (hR _).1
      · rw [Multiset.card_cons]
        omega
    have hzero := forced 0 (by omega) (by simpa only [pow_zero] using (show 1 ≤ t by omega))
    have hupper : (R (x+Q+t*Q)).card ≤ q+1 := by
      rw [← hzero, Multiset.card_cons]
      have hprev := ih (t-2^0) (by simp; omega)
      omega
    have hcard : (R (x+Q+t*Q)).card = q+1 := by omega
    by_cases hbig : 2^q ≤ t
    · have hsub : gridPowers Q (q+1) ≤ R (x+Q+t*Q) := by
        apply (Multiset.le_iff_subset (gridPowers_nodup Q _ hQ)).2
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_gridPowers.mp ha
        have hit : 2^i ≤ t :=
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ q)).trans hbig
        rw [← forced i (by omega) hit]
        exact Multiset.mem_cons_self _ _
      have he := Multiset.eq_of_le_of_card_le hsub
        (by rw [gridPowers_card]; exact hupper)
      have hs := gridPowers_sum Q (q+1)
      rw [he, (hR _).1.2] at hs
      have hm := Nat.mul_le_mul_right Q hbig
      have hp : 2^(q+1)*Q = 2^q*Q + 2^q*Q := by
        rw [pow_succ, Nat.mul_right_comm, Nat.mul_two]
      rw [hp] at hs
      omega
    · have hex : ∃ j : ℕ, t < 2^j := ⟨q, by omega⟩
      let j := Nat.find hex
      have hjt : t < 2^j := Nat.find_spec hex
      have hjq : j ≤ q := Nat.find_min' hex (by omega)
      have hjpos : 0 < j := by
        by_contra! he
        have hj0 : j = 0 := by omega
        simp only [hj0, pow_zero] at hjt
        omega
      have hjmin : ∀ i < j, 2^i ≤ t := by
        intro i hi
        have hnot := Nat.find_min hex hi
        omega
      have hsub : gridPowers Q j ≤ R (x+Q+t*Q) := by
        apply (Multiset.le_iff_subset (gridPowers_nodup Q _ hQ)).2
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_gridPowers.mp ha
        rw [← forced i (by omega) (hjmin i hi)]
        exact Multiset.mem_cons_self _ _
      obtain ⟨V, hV⟩ := Multiset.le_iff_exists_add.mp hsub
      have hVshort : IsShortest S V.sum V := by
        have hs := hR (x+Q+t*Q)
        rw [hV, add_comm (gridPowers Q j) V] at hs
        exact shortest_part hs
      have hVcard : j+V.card = q+1 := by
        rw [hV, Multiset.card_add, gridPowers_card] at hcard
        exact hcard
      let z := 2^j-1-t
      have hzt : z+t+1 = 2^j := by dsimp [z]; omega
      have hzlt : z < 2^(j-1) := by
        have hjm := hjmin (j-1) (by omega)
        have hjrec : j = (j-1)+1 := by omega
        have hp : 2^j = 2^(j-1)+2^(j-1) := by
          conv_lhs => rw [hjrec, pow_succ, Nat.mul_two]
        omega
      have hVs : V.sum+z*Q = x+Q := by
        have hs := (hR (x+Q+t*Q)).1.2
        rw [hV, Multiset.sum_add] at hs
        have hgrid := gridPowers_sum Q j
        have hm := congrArg (fun a : ℕ => a*Q) hzt
        simp only [Nat.add_mul, Nat.one_mul] at hm
        omega
      by_cases hz : z = 0
      · have he : 2^j*Q+x = x+Q+t*Q := by
          have hm := congrArg (fun a : ℕ => a*Q) hzt
          simp only [hz, Nat.zero_add, Nat.add_mul, Nat.one_mul] at hm
          omega
        have hother : (2^j*Q) ::ₘ R x = R (x+Q+t*Q) := by
          apply eq_of_first_failure hu (hR _) hfail
          · rw [← he]
            exact cons_rep (hpows j hjq) (hR x).1
          · rw [Multiset.card_cons, hfx]
        obtain ⟨c, hc, hcount⟩ := hchange
        have hjpow : 2^j*Q ≤ 2^q*Q :=
          Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 0 < 2) hjq)
        have hcne : c ≠ 2^j*Q := by omega
        have hcgrid : c ∉ gridPowers Q j := by
          intro hm
          obtain ⟨i, hi, heq⟩ := mem_gridPowers.mp hm
          have hipow : 2^i*Q ≤ 2^q*Q :=
            Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ q))
          omega
        have hVs0 : V.sum = x+Q := by
          simpa only [hz, Nat.zero_mul, Nat.add_zero] using hVs
        have hVeq : V = R (x+Q) := shortest_unique hu
          (by simpa only [hVs0] using hVshort) (hR (x+Q))
        have hc1 := congrArg (fun M : Multiset ℕ => M.count c) hother
        rw [Multiset.count_cons_of_ne hcne] at hc1
        have hc2 := congrArg (fun M : Multiset ℕ => M.count c) hV
        rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem hcgrid, Nat.zero_add, hVeq] at hc2
        exact hcount (hc2.symm.trans hc1.symm)
      · have hzpos : 0 < z := by omega
        obtain ⟨T, hT, hTc⟩ := exists_short_binary_scaled Q (j-1) (z-1)
          (fun i hi => hpows i (by omega)) (by omega)
        have hrep : IsRep S x (V+T) := by
          refine ⟨?_, ?_⟩
          · intro a ha
            rcases Multiset.mem_add.mp ha with hm | hm
            · exact hVshort.1.1 a hm
            · exact hT.1 a hm
          · rw [Multiset.sum_add, hT.2]
            have hm := congrArg (fun a : ℕ => a*Q)
              (show (z-1)+1=z by omega)
            simp only [Nat.add_mul, Nat.one_mul] at hm
            omega
        have hc := (hR x).2 (V+T) hrep
        rw [hfx, Multiset.card_add] at hc
        omega

end OMA.CoinPredecessor489584
#print axioms OMA.CoinPredecessor489584.rank_step_ray_of_large_count_change

/- Append to w05's archived MarkerRay.lean. -/
namespace OMA.CoinPredecessor489584

open OMA.S_mo_489584 OMA.CoinMaximum489584

/-- A shortest length can increase by only one upon adjoining a coin. If it
does increase, the new optimum is the old multiset with that coin adjoined. -/
theorem optimum_eq_cons_of_rise {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {x Q : ℕ} (hQ : Q ∈ S) (hrise : (R x).card < (R (x+Q)).card) :
    R (x+Q) = Q ::ₘ R x := by
  have hrep : IsRep S (x+Q) (Q ::ₘ R x) := by
    simpa only [Nat.add_comm Q x] using cons_rep hQ (hR x).1
  symm
  apply eq_of_first_failure hu (hR (x+Q)) hrise hrep
  simp only [Multiset.card_cons, le_refl]

/-- If any denomination above the scale changes multiplicity, the whole ray
is bounded by the rank at its predecessor. No assumption is made about the
next rank. -/
theorem rank_ray_of_large_count_change {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (x Q q : ℕ) (hQ : 0 < Q) (hq : 1 ≤ q) (hfx : (R x).card = q)
    (hpows : ∀ i ≤ q, 2^i * Q ∈ S) (hx : 2^q * Q ≤ x)
    (hchange : ∃ c, 2^q * Q < c ∧ (R (x+Q)).count c ≠ (R x).count c) :
    ∀ t : ℕ, (R (x+Q+t*Q)).card ≤ q := by
  apply rank_step_ray_of_large_count_change hu R hR x Q q hQ hq hfx hpows hx hchange
  by_contra! hrise
  obtain ⟨c, hc, hcount⟩ := hchange
  have hQmem : Q ∈ S := by simpa using hpows 0 (Nat.zero_le q)
  have hQle : Q ≤ 2^q * Q := by
    have hpow : 1 ≤ (2 : ℕ)^q := Nat.pow_pos (by decide)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right Q hpow
  have hne : c ≠ Q := by omega
  have heq := optimum_eq_cons_of_rise hu R hR hQmem (by omega : (R x).card < (R (x+Q)).card)
  apply hcount
  rw [heq, Multiset.count_cons_of_ne hne]

/-- A single later higher rank protects every large denomination's multiplicity
on the initial binary step of the ray. -/
theorem large_count_eq_of_later_higher_rank {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (x Q q : ℕ) (hQ : 0 < Q) (hq : 1 ≤ q) (hfx : (R x).card = q)
    (hpows : ∀ i ≤ q, 2^i * Q ∈ S) (hx : 2^q * Q ≤ x)
    (hlater : ∃ t : ℕ, q < (R (x+Q+t*Q)).card) :
    ∀ c : ℕ, 2^q * Q < c → (R (x+Q)).count c = (R x).count c := by
  intro c hc
  by_contra hne
  obtain ⟨t, ht⟩ := hlater
  exact (Nat.not_le_of_lt ht) (rank_ray_of_large_count_change hu R hR x Q q
    hQ hq hfx hpows hx ⟨c, hc, hne⟩ t)

end OMA.CoinPredecessor489584

#check @OMA.CoinPredecessor489584.optimum_eq_cons_of_rise
#print axioms OMA.CoinPredecessor489584.optimum_eq_cons_of_rise
#check @OMA.CoinPredecessor489584.rank_ray_of_large_count_change
#print axioms OMA.CoinPredecessor489584.rank_ray_of_large_count_change
#check @OMA.CoinPredecessor489584.large_count_eq_of_later_higher_rank
#print axioms OMA.CoinPredecessor489584.large_count_eq_of_later_higher_rank

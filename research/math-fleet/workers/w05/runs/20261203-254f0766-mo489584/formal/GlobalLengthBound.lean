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

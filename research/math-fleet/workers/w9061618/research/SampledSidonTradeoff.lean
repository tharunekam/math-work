import SampledSidonScales
import SampledDifferenceDeletion
import PrimeCRTBlock
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# A Sidon set with simultaneous exponents two sevenths and three sevenths

Pair counting makes it possible to keep a square number of points in each
translated prime CRT block. Consecutive scales have a three-halves ratio in
the exponent. The lower count in an entire gap and at the following endpoint
then gives two different exponents for the same set of positive integers.
-/

namespace DenseSidon.SampledTradeoff

open DenseSidon.Blocks DenseSidon.Greedy DenseSidon.SampledScales

private structure Stage where
  a : ℕ
  large : 4 ≤ a
  cap : ℕ
  radius : cap ≤ 128*(scale a)^14
  points : Finset ℕ
  positiveBound : ∀ x ∈ points, 0 < x ∧ x ≤ cap
  sidon : Sidon (fun x => x ∈ points)
  low : (scale a)^4 ≤ 16*points.card
  high : points.card ≤ (scale a)^4

private theorem translated_sidon (Q : Finset ℕ) (L : ℕ) (qs : Sidon (fun x => x ∈ Q)) :
    Sidon (fun x => x ∈ Q.image (fun y => L+y)) := by
  intro a b c d ha hb hc hd eq
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
  rcases qs a' b' c' d' ha' hb' hc' hd' (by omega) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

private theorem seed_exists : Nonempty Stage := by
  classical
  obtain ⟨p, hp, lower, upper⟩ := Nat.exists_prime_lt_and_le_two_mul 65536 (by decide)
  obtain ⟨Q, size, bounded, _, qs⟩ := ExponentialBlock.exists_positive_prime_block p hp
  obtain ⟨A, sub, card⟩ := Finset.exists_subset_card_eq (show 65536 ≤ Q.card by omega)
  have pbound : p*p ≤ 131072*131072 := Nat.mul_le_mul upper upper
  refine ⟨{ a := 4, large := le_rfl, cap := 131072*131072, radius := by decide,
    points := A, positiveBound := ?_, sidon := ?_, low := ?_, high := ?_ }⟩
  · intro x hx
    have q := bounded x (sub hx)
    exact ⟨q.1, q.2.le.trans ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans pbound)⟩
  · intro a b c d ha hb hc hd
    exact qs a b c d (sub ha) (sub hb) (sub hc) (sub hd)
  · rw [card]; decide
  · rw [card]; decide

private theorem next_exists (s : Stage) :
    ∃ y : Stage, s.points ⊆ y.points ∧
      y.cap = 1024*(scale s.a)^14 ∧ y.points.card = s.points.card+(scale s.a)^6 ∧
      s.cap < y.cap := by
  classical
  let t := scale s.a
  have large : 16 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) s.large
  have pos : 0 < t := by omega
  obtain ⟨p, prime, enough, width⟩ := prime_for_sample pos
  obtain ⟨Q, card, bound, _, qs⟩ := ExponentialBlock.exists_positive_prime_block p prime
  let L := 2*s.cap + p*p + 1
  let shifted := Q.image (fun x => L+x)
  have shiftedCard : shifted.card = Q.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have newBound (x : ℕ) (hx : x ∈ shifted) : L ≤ x ∧ x ≤ L+p*p := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have small := (bound v hv).2.le.trans (Nat.mul_le_mul_left p (Nat.sub_le _ _))
    omega
  have fresh := translate_room pos s.radius width
  change 2*s.cap<L ∧ s.cap+(L+p*p)<L+L ∧ L+p*p ≤ 1024*t^14 at fresh
  have capacity : 4*s.points.card*t^3+1 ≤ shifted.card := calc
    _ ≤ 4*t^4*t^3+1 := Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s.high)) _
    _ = 4*t^7+1 := by ring
    _ ≤ p-1 := enough
    _ = shifted.card := (shiftedCard.trans card).symm
  obtain ⟨R, sub, many, both⟩ := glue_square_sample s.points shifted s.sidon
    (translated_sidon Q L qs) (lo := 0) (hi := s.cap) (lo' := L) (hi' := L+p*p)
    (fun x hx => ⟨Nat.zero_le _, (s.positiveBound x hx).2⟩) newBound
    (by have := fresh.1; omega) fresh.2.1
    (show 1 ≤ t^3 from Nat.pow_pos pos) (sample_parameter_fits large s.low) capacity
  have find : t^6 ≤ R.card := by simpa only [show t^3*t^3 = t^6 by ring] using many
  obtain ⟨T, subset, exactly⟩ := Finset.exists_subset_card_eq find
  have dis : Disjoint s.points T := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have h := (s.positiveBound x hx).2
    have h' := (newBound x (sub (subset hx'))).1
    have gap := fresh.1
    omega
  have size : (s.points ∪ T).card = s.points.card+t^6 := by
    rw [Finset.card_union_of_disjoint dis, exactly]
  have boundNext : s.cap < 1024*t^14 := by
    have nonzero : 0<t^14 := Nat.pow_pos pos
    have prev : s.cap ≤ 128*t^14 := s.radius
    omega
  have mass := sampled_mass_step s.high
  let next : Stage := {
    a := nextDegree s.a
    large := by have h := s.large; unfold nextDegree; omega
    cap := 1024*t^14
    radius := next_radius _
    points := s.points ∪ T
    positiveBound := by
      intro x hx
      rcases Finset.mem_union.mp hx with old | newPoint
      · exact ⟨(s.positiveBound x old).1, (s.positiveBound x old).2.trans boundNext.le⟩
      · have h := newBound x (sub (subset newPoint))
        have gap := fresh.1
        exact ⟨by omega, h.2.trans fresh.2.2⟩
    sidon := by
      intro a b c d ha hb hc hd
      have include {x} (hx : x ∈ s.points ∪ T) : x ∈ s.points ∨ x ∈ R := by
        rcases Finset.mem_union.mp hx with h | h
        · exact Or.inl h
        · exact Or.inr (subset h)
      exact both a b c d (include ha) (include hb) (include hc) (include hd)
    low := by rw [size]; exact mass.1
    high := by rw [size]; exact mass.2 }
  exact ⟨next, Finset.subset_union_left, rfl, size, boundNext⟩

private noncomputable def stages : ℕ → Stage
  | 0 => Classical.choice seed_exists
  | n+1 => Classical.choose (next_exists (stages n))

private theorem step_spec (n : ℕ) :
    (stages n).points ⊆ (stages (n+1)).points ∧
    (stages (n+1)).cap = 1024*(scale (stages n).a)^14 ∧
    (stages (n+1)).points.card = (stages n).points.card + (scale (stages n).a)^6 ∧
    (stages n).cap < (stages (n+1)).cap := Classical.choose_spec (next_exists (stages n))

private def A : Set ℕ := {x | ∃ n, x ∈ (stages n).points}

private theorem persists {n m : ℕ} (hm : n ≤ m) : (stages n).points ⊆ (stages m).points := by
  induction hm with
  | refl => exact fun _ h => h
  | step j ih => exact ih.trans (step_spec j).1

private theorem sidonA : Sidon (fun x => x ∈ A) := by
  rintro a b c d ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩ eq
  let m := i+j+k+l
  exact (stages m).sidon a b c d
    (persists (by dsimp [m]; omega) hi) (persists (by dsimp [m]; omega) hj)
    (persists (by dsimp [m]; omega) hk) (persists (by dsimp [m]; omega) hl) eq

private theorem counted {n N : ℕ} (hn : (stages n).cap ≤ N) :
    (stages n).points.card ≤ (Set.Icc 1 N ∩ A).ncard := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard (t := Set.Icc 1 N ∩ A)
  · intro x hx
    have h := (stages n).positiveBound x hx
    exact ⟨⟨h.1, h.2.trans hn⟩, n, hx⟩
  · exact (Set.finite_Icc _ _).subset Set.inter_subset_left

private theorem cap_ge (n : ℕ) : n ≤ (stages n).cap := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have h := (step_spec n).2.2.2; omega

private theorem bracket (N n : ℕ) (lo : (stages 0).cap ≤ N) (hi : N < (stages (n+1)).cap) :
    ∃ k, (stages k).cap ≤ N ∧ N < (stages (k+1)).cap := by
  induction n with
  | zero => exact ⟨0, lo, hi⟩
  | succ n ih =>
    by_cases prev : N < (stages (n+1)).cap
    · exact ih prev
    · exact ⟨n+1, Nat.le_of_not_gt prev, hi⟩

private theorem bounds :
    ∃ S : Set ℕ, Sidon (fun x => x ∈ S) ∧ (∀ x ∈ S, 0 < x) ∧
      (∃ T, ∀ N, T ≤ N → N^2 ≤ (1024^2*16^7)*(Set.Icc 1 N ∩ S).ncard^7) ∧
      ∀ M, ∃ N, M < N ∧ N^3 ≤ 1024^3*(Set.Icc 1 N ∩ S).ncard^7 := by
  refine ⟨A, sidonA, ?_, ⟨(stages 0).cap, ?_⟩, ?_⟩
  · rintro x ⟨n,hx⟩
    exact ((stages n).positiveBound x hx).1
  · intro N above
    obtain ⟨k, lo, hi⟩ := bracket N N above (by have := cap_ge (N+1); omega)
    have height := hi.le.trans_eq (step_spec k).2.1
    have mass := (stages k).low.trans (Nat.mul_le_mul_left 16 (counted lo))
    exact all_cutoff_bound height mass
  · intro M
    let N := (stages (M+1)).cap
    have greater : M < N := by have h := cap_ge (M+1); dsimp [N]; omega
    have bound := (step_spec M).2.1
    have gain := (step_spec M).2.2.1
    have peak : (scale (stages M).a)^6 ≤ (stages (M+1)).points.card := by omega
    exact ⟨N, greater, cofinal_bound bound.le (peak.trans (counted (n := M+1) le_rfl))⟩

/-- One infinite Sidon set of positive naturals has a two-sevenths counting
bound at every sufficiently large cutoff and a three-sevenths bound at
arbitrarily large cutoffs, using the upstream Sidon predicate and interval count. -/
theorem exists_two_sevenths_and_three_sevenths :
    ∃ S : Set ℕ, IsSidon S ∧ S.Infinite ∧ (∀ x ∈ S, 0 < x) ∧
      (∃ T, ∀ N, T ≤ N → N^2 ≤ (1024^2*16^7)*(Set.Icc 1 N ∩ S).ncard^7) ∧
      ∀ M, ∃ N, M < N ∧ N^3 ≤ 1024^3*(Set.Icc 1 N ∩ S).ncard^7 := by
  obtain ⟨S, sidon, positive, regular, peaks⟩ := bounds
  refine ⟨S, ?_, ?_, positive, regular, peaks⟩
  · intro a ha b hb c hc d hd eq
    exact sidon a c b d ha hc hb hd eq
  · intro finite
    let K := 1024^3*S.ncard^7
    obtain ⟨N, above, peak⟩ := peaks K
    have c : (Set.Icc 1 N ∩ S).ncard ≤ S.ncard :=
      Set.ncard_le_ncard Set.inter_subset_right finite
    have bound : N^3 ≤ K := peak.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left c 7))
    have pos : 0 < N := by omega
    have self : N ≤ N^3 := by
      simpa only [Nat.pow_one] using (Nat.pow_le_pow_right pos (by decide : 1 ≤ 3))
    omega

end DenseSidon.SampledTradeoff

#print axioms DenseSidon.SampledTradeoff.exists_two_sevenths_and_three_sevenths

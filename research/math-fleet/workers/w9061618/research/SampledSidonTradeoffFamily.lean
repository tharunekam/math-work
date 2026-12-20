import SampledSidonExponentParameters
import SampledDifferenceDeletion
import PrimeCRTBlock
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# A family of simultaneous Sidon counting exponents

Pair counting makes it possible to keep a square number of points in each
translated prime CRT block. Consecutive dyadic degrees are chosen to maintain the prescribed
integer exponent pair. The lower count in an entire gap and at the following endpoint
then gives two different exponents for the same set of positive integers.
-/

namespace DenseSidon.SampledFamily.Construction

open DenseSidon.Blocks DenseSidon.Greedy DenseSidon.SampledScales DenseSidon.SampledFamily

variable {e : Exponents}

private structure Stage (e : Exponents) where
  a : ℕ
  large : e.u ≤ a
  cap : ℕ
  radius : cap ≤ 128*(scale a)^e.height
  points : Finset ℕ
  positiveBound : ∀ x ∈ points, 0 < x ∧ x ≤ cap
  sidon : Sidon (fun x => x ∈ points)
  low : (scale a)^e.u ≤ 2^e.u*points.card
  high : points.card ≤ (scale a)^e.u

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

/-- Calibrate the first stage to an arbitrary prescribed finite positive Sidon
prefix, by deleting the old differences from one oversized translated prime block. -/
private theorem calibrated_seed (e : Exponents) (P : Finset ℕ) (B : ℕ)
    (bounded : ∀ x ∈ P, 0<x ∧ x≤B) (ps : Sidon (fun x => x ∈ P)) :
    ∃ seed : Stage e, B ≤ seed.cap ∧ ∀ x, x ≤ B → (x ∈ seed.points ↔ x ∈ P) := by
  classical
  let a := e.u+B+P.card
  let t := scale a
  have growth (n : ℕ) : n+1 ≤ scale n := by
    induction n with
    | zero => decide
    | succ n ih =>
      change n+1 ≤ 2^n at ih
      change n+1+1 ≤ 2^(n+1)
      rw [Nat.pow_succ]
      omega
  have positiveU : 2 ≤ e.u := by have := e.positive; have := e.sparse; omega
  have positiveH : 1 ≤ e.height := by dsimp [Exponents.height]; omega
  have expo : 2*e.u ≤ e.height := by dsimp [Exponents.height]; omega
  have g : a+1 ≤ t := growth a
  have ht : 0<t := by omega
  have m : P.card ≤ t := by dsimp [a] at g; omega
  have oldBound : B ≤ t := by dsimp [a] at g; omega
  have lift (k : ℕ) (positive : 1 ≤ k) : t ≤ t^k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right ht positive
  obtain ⟨p, prime, above, cap⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2*t^e.u+1) (by omega)
  obtain ⟨Q, card, bound, _, qs⟩ := ExponentialBlock.exists_positive_prime_block p prime
  have one : 0<t^e.u := Nat.pow_pos ht
  have pbound : p ≤ 6*t^e.u := by omega
  have width : p*p ≤ 36*t^(2*e.u) := by
    refine (Nat.mul_le_mul pbound pbound).trans_eq ?_
    rw [show 2*e.u=e.u+e.u by omega, Nat.pow_add t e.u e.u]
    ring
  let L := 2*B+p*p+1
  let shifted := Q.image (fun x => L+x)
  have scard : shifted.card = p-1 :=
    (Finset.card_image_of_injective Q (show Function.Injective (fun x : ℕ => L+x)
      from fun _ _ h => Nat.add_left_cancel h)).trans card
  have newBound (x : ℕ) (hx : x ∈ shifted) : L ≤ x ∧ x ≤ L+p*p := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have small := (bound v hv).2.le.trans (Nat.mul_le_mul_left p (Nat.sub_le _ _))
    omega
  have gap : 2*B < L := by dsimp [L]; omega
  have bands : B+(L+p*p) < L+L := by dsimp [L]; omega
  obtain ⟨R, sub, kept, both⟩ := glue_after_pruning_differences P shifted ps
    (translated_sidon Q L qs) (lo:=0) (hi:=B) (lo':=L) (hi':=L+p*p)
    (fun x hx => ⟨Nat.zero_le _, (bounded x hx).2⟩) newBound (by omega) bands
  have d : P.card.choose 2 ≤ t^e.u := calc
    _ ≤ P.card*P.card := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ ≤ t*t := Nat.mul_le_mul m m
    _ = t^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_right ht positiveU
  have target : t^e.u-P.card ≤ R.card := by omega
  obtain ⟨T, portion, size⟩ := Finset.exists_subset_card_eq target
  have dis : Disjoint P T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have low := (bounded x hx).2
    have high := (newBound x (sub (portion hy))).1
    omega
  have msmall := m.trans (lift e.u (by omega))
  have exactSize : (P ∪ T).card = t^e.u := by
    rw [Finset.card_union_of_disjoint dis, size]
    omega
  have oldHeight : B ≤ t^e.height := oldBound.trans (lift e.height positiveH)
  have width' : p*p ≤ 36*t^e.height :=
    width.trans (Nat.mul_le_mul_left 36 (Nat.pow_le_pow_right ht expo))
  have power : 0 < t^e.height := Nat.pow_pos ht
  have fullHeight : L+p*p ≤ 128*t^e.height := by dsimp [L]; omega
  let seed : Stage e := {
    a := a
    large := by dsimp [a]; omega
    cap := 128*t^e.height
    radius := le_rfl
    points := P ∪ T
    positiveBound := by
      intro x hx
      rcases Finset.mem_union.mp hx with old | newPoint
      · exact ⟨(bounded x old).1, by have := (bounded x old).2; omega⟩
      · have h := newBound x (sub (portion newPoint))
        exact ⟨by omega, h.2.trans fullHeight⟩
    sidon := by
      intro a b c d ha hb hc hd
      have include {x} (hx : x ∈ P ∪ T) : x ∈ P ∨ x ∈ R := by
        rcases Finset.mem_union.mp hx with h | h
        · exact Or.inl h
        · exact Or.inr (portion h)
      exact both a b c d (include ha) (include hb) (include hc) (include hd)
    low := by
      rw [exactSize]
      have factor : 1 ≤ (2:ℕ)^e.u := Nat.pow_pos (by decide)
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (t^e.u) factor
    high := by rw [exactSize] }
  refine ⟨seed, ?_, ?_⟩
  · change B ≤ 128*t^e.height
    omega
  · intro x hx
    change x ∈ P ∪ T ↔ x ∈ P
    constructor
    · intro h
      rcases Finset.mem_union.mp h with old | upper
      · exact old
      · have above := (newBound x (sub (portion upper))).1
        omega
    · exact Finset.mem_union_left _

private theorem next_exists (s : Stage e) :
    ∃ y : Stage e, s.points ⊆ y.points ∧
      y.cap = 1024*(scale s.a)^e.height ∧ y.points.card = s.points.card+(scale s.a)^(2*e.v) ∧
      s.cap < y.cap ∧ (∀ x, x ≤ s.cap → (x ∈ y.points ↔ x ∈ s.points)) := by
  classical
  let t := scale s.a
  have large : 2^e.u ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) s.large
  have pos : 0 < t := Nat.pow_pos (by decide)
  obtain ⟨p, prime, enough, width⟩ := e.prime_for_step pos
  obtain ⟨Q, card, bound, _, qs⟩ := ExponentialBlock.exists_positive_prime_block p prime
  let L := 2*s.cap + p*p + 1
  let shifted := Q.image (fun x => L+x)
  have shiftedCard : shifted.card = Q.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have newBound (x : ℕ) (hx : x ∈ shifted) : L ≤ x ∧ x ≤ L+p*p := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have small := (bound v hv).2.le.trans (Nat.mul_le_mul_left p (Nat.sub_le _ _))
    omega
  have fresh : 2*s.cap<L ∧ s.cap+(L+p*p)<L+L ∧ L+p*p ≤ 1024*t^e.height := by
    have old : s.cap ≤ 128*t^e.height := s.radius
    have nonzero : 0<t^e.height := Nat.pow_pos pos
    dsimp [L]
    omega
  have capacity : 4*s.points.card*t^e.v+1 ≤ shifted.card := calc
    _ ≤ 4*t^e.u*t^e.v+1 := Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s.high)) _
    _ = 4*t^(e.u+e.v)+1 := by rw [Nat.pow_add t e.u e.v]; ring
    _ ≤ p-1 := enough
    _ = shifted.card := (shiftedCard.trans card).symm
  obtain ⟨R, sub, many, both⟩ := glue_square_sample s.points shifted s.sidon
    (translated_sidon Q L qs) (lo := 0) (hi := s.cap) (lo' := L) (hi' := L+p*p)
    (fun x hx => ⟨Nat.zero_le _, (s.positiveBound x hx).2⟩) newBound
    (by have := fresh.1; omega) fresh.2.1
    (show 1 ≤ t^e.v from Nat.pow_pos pos) (e.fit_parameter large s.low) capacity
  have find : t^(2*e.v) ≤ R.card := by simpa only [show t^e.v*t^e.v = t^(2*e.v) by rw [show 2*e.v=e.v+e.v by omega, Nat.pow_add]] using many
  obtain ⟨T, subset, exactly⟩ := Finset.exists_subset_card_eq find
  have dis : Disjoint s.points T := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have h := (s.positiveBound x hx).2
    have h' := (newBound x (sub (subset hx'))).1
    have gap := fresh.1
    omega
  have size : (s.points ∪ T).card = s.points.card+t^(2*e.v) := by
    rw [Finset.card_union_of_disjoint dis, exactly]
  have boundNext : s.cap < 1024*t^e.height := by
    have nonzero : 0<t^e.height := Nat.pow_pos pos
    have prev : s.cap ≤ 128*t^e.height := s.radius
    omega
  have mass := e.next_mass s.high
  let next : Stage e := {
    a := e.next s.a
    large := s.large.trans (e.next_strict s.a).le
    cap := 1024*t^e.height
    radius := e.radius_step _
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
  refine ⟨next, Finset.subset_union_left, rfl, size, boundNext, ?_⟩
  intro x hx
  change x ∈ s.points ∪ T ↔ x ∈ s.points
  constructor
  · intro h
    rcases Finset.mem_union.mp h with old | moved
    · exact old
    · have h' := (newBound x (sub (subset moved))).1
      have gap := fresh.1
      omega
  · exact Finset.mem_union_left _

private noncomputable def stages (seed : Stage e) : ℕ → Stage e
  | 0 => seed
  | n+1 => Classical.choose (next_exists (stages seed n))

private theorem step_spec (seed : Stage e) (n : ℕ) :
    (stages seed n).points ⊆ (stages seed (n+1)).points ∧
    (stages seed (n+1)).cap = 1024*(scale (stages seed n).a)^e.height ∧
    (stages seed (n+1)).points.card = (stages seed n).points.card + (scale (stages seed n).a)^(2*e.v) ∧
    (stages seed n).cap < (stages seed (n+1)).cap ∧
    (∀ x, x ≤ (stages seed n).cap → (x ∈ (stages seed (n+1)).points ↔ x ∈ (stages seed n).points)) :=
  Classical.choose_spec (next_exists (stages seed n))

private def A (seed : Stage e) : Set ℕ := {x | ∃ n, x ∈ (stages seed n).points}

private theorem persists (seed : Stage e) {n m : ℕ} (hm : n ≤ m) : (stages seed n).points ⊆ (stages seed m).points := by
  induction hm with
  | refl => exact fun _ h => h
  | step j ih => exact ih.trans (step_spec seed j).1

private theorem sidonA (seed : Stage e) : Sidon (fun x => x ∈ (A seed)) := by
  rintro a b c d ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩ eq
  let m := i+j+k+l
  exact (stages seed m).sidon a b c d
    (persists seed (by dsimp [m]; omega) hi) (persists seed (by dsimp [m]; omega) hj)
    (persists seed (by dsimp [m]; omega) hk) (persists seed (by dsimp [m]; omega) hl) eq

private theorem counted (seed : Stage e) {n N : ℕ} (hn : (stages seed n).cap ≤ N) :
    (stages seed n).points.card ≤ (Set.Icc 1 N ∩ (A seed)).ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Icc 1 N).subset Set.inter_subset_left)
  intro x hx
  have h := (stages seed n).positiveBound x hx
  exact ⟨⟨h.1, h.2.trans hn⟩, n, hx⟩

private theorem cap_ge (seed : Stage e) (n : ℕ) : n ≤ (stages seed n).cap := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have h := (step_spec seed n).2.2.2.1; omega

private theorem bracket (seed : Stage e) (N n : ℕ) (lo : (stages seed 0).cap ≤ N) (hi : N < (stages seed (n+1)).cap) :
    ∃ k, (stages seed k).cap ≤ N ∧ N < (stages seed (k+1)).cap := by
  induction n with
  | zero => exact ⟨0, lo, hi⟩
  | succ n ih =>
    by_cases prev : N < (stages seed (n+1)).cap
    · exact ih prev
    · exact ⟨n+1, Nat.le_of_not_gt prev, hi⟩

private theorem seed_agreement (seed : Stage e) {x : ℕ} (hx : x ≤ seed.cap) :
    x ∈ A seed ↔ x ∈ seed.points := by
  have bounded (n : ℕ) : seed.cap ≤ (stages seed n).cap := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (step_spec seed n).2.2.2.1.le
  constructor
  · rintro ⟨n, hn⟩
    induction n with
    | zero => exact hn
    | succ n ih =>
      exact ih (((step_spec seed n).2.2.2.2 x (hx.trans (bounded n))).mp hn)
  · exact fun h => ⟨0, h⟩

private theorem bounds (seed : Stage e) :
    ∃ S : Set ℕ, (∀ x, x ≤ seed.cap → (x ∈ S ↔ x ∈ seed.points)) ∧
      Sidon (fun x => x ∈ S) ∧ (∀ x ∈ S, 0 < x) ∧
      (∃ T, ∀ N, T ≤ N → N^e.u ≤ (1024^e.u*(2^e.u)^e.height)*(Set.Icc 1 N ∩ S).ncard^e.height) ∧
      ∀ M, ∃ N, M < N ∧ N^e.v ≤ 1024^e.v*(Set.Icc 1 N ∩ S).ncard^(e.u+e.v) := by
  refine ⟨A seed, fun _ hx => seed_agreement seed hx, sidonA seed, ?_, ⟨(stages seed 0).cap, ?_⟩, ?_⟩
  · rintro x ⟨n,hx⟩
    exact ((stages seed n).positiveBound x hx).1
  · intro N above
    obtain ⟨k, lo, hi⟩ := bracket seed N N above (by have := cap_ge seed (N+1); omega)
    have height := hi.le.trans_eq (step_spec seed k).2.1
    have mass := (stages seed k).low.trans (Nat.mul_le_mul_left (2^e.u) (counted seed lo))
    exact e.regular height mass
  · intro M
    let N := (stages seed (M+1)).cap
    have greater : M < N := by have h := cap_ge seed (M+1); dsimp [N]; omega
    have bound := (step_spec seed M).2.1
    have gain := (step_spec seed M).2.2.1
    have peak : (scale (stages seed M).a)^(2*e.v) ≤ (stages seed (M+1)).points.card := by omega
    exact ⟨N, greater, e.peak bound.le (peak.trans (counted seed (n := M+1) le_rfl))⟩

/-- Extend every prescribed finite positive Sidon prefix. With v<u≤2v the resulting
set attains u/[2(u+v)] eventually and v/(u+v) cofinally. Constants are uniform
in the prefix. -/
theorem seeded_sidon_exponent_tradeoff (e : Exponents) (P : Finset ℕ) (B : ℕ)
    (bounded : ∀ x ∈ P, 0<x ∧ x≤B) (ps : Sidon (fun x => x ∈ P)) :
    ∃ S : Set ℕ, (∀ x, x ≤ B → (x ∈ S ↔ x ∈ P)) ∧ IsSidon S ∧ S.Infinite ∧
      (∀ x ∈ S, 0 < x) ∧
      (∃ T, ∀ N, T ≤ N → N^e.u ≤ (1024^e.u*(2^e.u)^e.height)*(Set.Icc 1 N ∩ S).ncard^e.height) ∧
      ∀ M, ∃ N, M < N ∧ N^e.v ≤ 1024^e.v*(Set.Icc 1 N ∩ S).ncard^(e.u+e.v) := by
  obtain ⟨seed, bound, agree⟩ := calibrated_seed e P B bounded ps
  obtain ⟨S, prefix, sidon, positive, regular, peaks⟩ := bounds seed
  refine ⟨S, fun x hx => (prefix x (hx.trans bound)).trans (agree x hx), ?_, ?_, positive, regular, peaks⟩
  · intro a ha b hb c hc d hd eq
    exact sidon a c b d ha hc hb hd eq
  · intro finite
    let K := 1024^e.v*S.ncard^(e.u+e.v)
    obtain ⟨N, above, peak⟩ := peaks K
    have c : (Set.Icc 1 N ∩ S).ncard ≤ S.ncard :=
      Set.ncard_le_ncard Set.inter_subset_right finite
    have bound : N^e.v ≤ K := peak.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left c _))
    have pos : 0 < N := by omega
    have self : N ≤ N^e.v := by
      simpa only [Nat.pow_one] using (Nat.pow_le_pow_right pos e.positive)
    omega

end DenseSidon.SampledFamily.Construction

#print axioms DenseSidon.SampledFamily.Construction.seeded_sidon_exponent_tradeoff

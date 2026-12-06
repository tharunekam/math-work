import W34RecordPerturbation

/-! # Triple-sum collisions under division at arbitrary scales

Compress each label in `[1,N]` to the index of its block of length `q`.
At a regularized density record, a subset above the exact cubic comparison
threshold must have two distinct triples with the same compressed sum.
Their original sums differ by at most three times the within-block range.
-/

namespace W872QuotientCollision

open W34B3 W34FiniteRecords W34RecordPerturbation

def blockIndex (q x : ℕ) : ℕ := (x - 1) / q + 1

def blockOffset (q x : ℕ) : ℕ := (x - 1) % q

theorem block_sum_identity (q : ℕ) (u : Multiset ℕ)
    (hpos : ∀ x ∈ u, 1 ≤ x) :
    u.sum + q * u.card =
      q * (u.map (blockIndex q)).sum + (u.map (blockOffset q)).sum + u.card := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    obtain ⟨hx, hu⟩ := Multiset.forall_mem_cons.mp hpos
    have hdiv := Nat.mod_add_div (x - 1) q
    have hpred := Nat.sub_add_cancel hx
    have htail := ih hu
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.succ_eq_add_one, blockIndex, blockOffset] at htail ⊢
    nlinarith only [hdiv, hpred, htail]

theorem block_offset_sum_le {q : ℕ} (hq : 0 < q) (u : Multiset ℕ) :
    (u.map (blockOffset q)).sum ≤ u.card * (q - 1) := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    have hx : blockOffset q x ≤ q - 1 := by
      unfold blockOffset
      have := Nat.mod_lt (x - 1) hq
      omega
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
    omega

theorem quotient_collision_of_record {K N q : ℕ} (hK : 0 < K) (hr : IsRecord K N)
    (hN : 0 < N) (hq : 0 < q) {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 N) (hb : IsBh B 3)
    (hdense : (Erdos241.f N 3) ^ 3 * (blockIndex q N + K) <
      B.card ^ 3 * (N + K)) :
    ∃ u v, TripleIn B u ∧ TripleIn B v ∧ u.sum ≠ v.sum ∧
      (u.map (blockIndex q)).sum = (v.map (blockIndex q)).sum ∧
      u.sum ≤ v.sum + 3 * (q - 1) ∧ v.sum ≤ u.sum + 3 * (q - 1) := by
  classical
  have hL : blockIndex q N ≤ N := by
    unfold blockIndex
    have := Nat.div_le_self (N - 1) q
    omega
  have hsub : B.image (blockIndex q) ⊆ Finset.Icc 1 (blockIndex q N) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hle := (Finset.mem_Icc.mp (hB hx)).2
    have hdiv : (x - 1) / q ≤ (N - 1) / q :=
      Nat.div_le_div_right (Nat.sub_le_sub_right hle 1)
    exact Finset.mem_Icc.mpr ⟨by unfold blockIndex; omega, Nat.add_le_add_right hdiv 1⟩
  by_contra hnone
  have keep {u v : Multiset ℕ} (hu : TripleIn B u) (hv : TripleIn B v)
      (hsum : (u.map (blockIndex q)).sum = (v.map (blockIndex q)).sum) : u = v := by
    by_contra hne
    have horig : u.sum ≠ v.sum := fun he => hne (hb u v hu.1 hv.1 hu.2 hv.2 he)
    have hpos {s : Multiset ℕ} (hs : TripleIn B s) : ∀ x ∈ s, 1 ≤ x :=
      fun x hx => (Finset.mem_Icc.mp (hB (hs.2 x hx))).1
    have huId := block_sum_identity q u (hpos hu)
    have hvId := block_sum_identity q v (hpos hv)
    have huOff := block_offset_sum_le hq u
    have hvOff := block_offset_sum_le hq v
    rw [hu.1, hsum] at huId
    rw [hv.1] at hvId hvOff
    rw [hu.1] at huOff
    exact hnone ⟨u, v, hu, hv, horig, hsum, by omega, by omega⟩
  obtain ⟨hcard, hmodel⟩ := model_of_preserving (blockIndex q) keep
  have hcomp := comparison hK hr hL hsub hmodel
  rw [hcard] at hcomp
  have hdense' : (Erdos241.f N 3 : ℝ) ^ 3 * ((blockIndex q N : ℝ) + K) <
      (B.card : ℝ) ^ 3 * ((N : ℝ) + K) := by exact_mod_cast hdense
  exact (not_le_of_gt hdense') hcomp

end W872QuotientCollision

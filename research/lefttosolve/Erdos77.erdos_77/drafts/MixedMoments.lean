import MixedPins

/-!
Finite mixed-color moment inequalities from clique deletion and exact incidence
counting. No asymptotic Ramsey limit is asserted.
-/

namespace Erdos77MixedMoments

open scoped BigOperators
open Erdos77Moments Erdos77Deletion

/-- Two deletion estimates control the product without a quadratic baseline term. -/
theorem mul_le_scaled_add_of_le_add {A c d f h : ℕ}
    (hc : c ≤ A + f) (hd : d ≤ A + h) :
    c * d ≤ A * (c + d) + f * h := by
  by_cases hcA : c ≤ A
  · calc
      c * d ≤ A * d := Nat.mul_le_mul_right d hcA
      _ ≤ A * (c + d) := Nat.mul_le_mul_left A (by omega)
      _ ≤ A * (c + d) + f * h := Nat.le_add_right _ _
  by_cases hdA : d ≤ A
  · calc
      c * d ≤ c * A := Nat.mul_le_mul_left c hdA
      _ = A * c := Nat.mul_comm _ _
      _ ≤ A * (c + d) := Nat.mul_le_mul_left A (by omega)
      _ ≤ A * (c + d) + f * h := Nat.le_add_right _ _
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (show A ≤ c by omega)
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show A ≤ d by omega)
  have hxy : x * y ≤ f * h := Nat.mul_le_mul (by omega) (by omega)
  calc
    (A + x) * (A + y) = A * (A + x + y) + x * y := by
      simp only [Nat.add_mul, Nat.mul_add]
      ac_rfl
    _ ≤ A * (A + x + y) + f * h := Nat.add_le_add_left hxy _
    _ ≤ A * ((A + x) + (A + y)) + f * h :=
      Nat.add_le_add_right (Nat.mul_le_mul_left A (by omega)) _

/-- Sum the pointwise mixed deletion bound over any finite index type. -/
theorem sum_mul_le_of_deletion {I : Type*} [Fintype I]
    (c d f h : I → ℕ) (A : ℕ)
    (hc : ∀ i, c i ≤ A + f i) (hd : ∀ i, d i ≤ A + h i) :
    (∑ i, c i * d i) ≤ A * (∑ i, (c i + d i)) + ∑ i, f i * h i := by
  calc
    _ ≤ ∑ i, (A * (c i + d i) + f i * h i) :=
      Finset.sum_le_sum (fun i _ => mul_le_scaled_add_of_le_add (hc i) (hd i))
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For positive integer exponents, the two degree powers are bounded by the
power of their fixed sum. The statement deliberately excludes exponent zero. -/
theorem sum_degree_moment_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) (hq : 0 < q) :
    (∑ v : V, (G.degree v ^ q + Gᶜ.degree v ^ q)) ≤
      Fintype.card V * (Fintype.card V - 1) ^ q := by
  calc
    _ ≤ ∑ _v : V, (Fintype.card V - 1) ^ q := by
      apply Finset.sum_le_sum
      intro v _
      have h := pow_add_pow_le (Nat.zero_le (G.degree v))
        (Nat.zero_le (Gᶜ.degree v)) (Nat.ne_of_gt hq)
      simpa only [degree_add_compl_degree] using h
    _ = _ := by simp

/-- A bound on every mixed common neighborhood controls its exact pair-family moment. -/
theorem mixed_family_moment_le_card_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (q B : ℕ) (F H : Finset (Finset V))
    (hB : ∀ S ∈ F, ∀ T ∈ H, (Erdos77Mixed.mixedCommon G S T).card ≤ B) :
    (∑ S ∈ F, ∑ T ∈ H, (Erdos77Mixed.mixedCommon G S T).card ^ q) ≤
      F.card * H.card * B ^ q := by
  calc
    _ ≤ ∑ _S ∈ F, ∑ _T ∈ H, B ^ q := by
      apply Finset.sum_le_sum
      intro S hS
      exact Finset.sum_le_sum (fun T hT => Nat.pow_le_pow_left (hB S hS T hT) q)
    _ = _ := by simp [Nat.mul_assoc]

/-- Sum mixed deletion estimates and evaluate both incidence counts exactly. -/
theorem mixed_commonTuple_moment_of_deletion (G : SimpleGraph V) [DecidableRel G.Adj]
    (q A B : ℕ) (F H : Finset (Finset V))
    (hred : ∀ t : Fin q → V,
      (commonTuple G t).card ≤ A + (F.filter (fun S => S ⊆ commonTuple G t)).card)
    (hblue : ∀ t : Fin q → V,
      (commonTuple Gᶜ t).card ≤ A + (H.filter (fun T => T ⊆ commonTuple Gᶜ t)).card)
    (hB : ∀ S ∈ F, ∀ T ∈ H, (Erdos77Mixed.mixedCommon G S T).card ≤ B) :
    (∑ t : Fin q → V, (commonTuple G t).card * (commonTuple Gᶜ t).card) ≤
      A * (∑ v : V, (G.degree v ^ q + Gᶜ.degree v ^ q)) +
        F.card * H.card * B ^ q := by
  have hsum := sum_mul_le_of_deletion
    (fun t : Fin q → V => (commonTuple G t).card)
    (fun t : Fin q → V => (commonTuple Gᶜ t).card)
    (fun t : Fin q → V => (F.filter (fun S => S ⊆ commonTuple G t)).card)
    (fun t : Fin q → V => (H.filter (fun T => T ⊆ commonTuple Gᶜ t)).card)
    A hred hblue
  have hfirst :
      (∑ t : Fin q → V, ((commonTuple G t).card + (commonTuple Gᶜ t).card)) =
        ∑ v : V, (G.degree v ^ q + Gᶜ.degree v ^ q) := by
    rw [Finset.sum_add_distrib, sum_commonTuple_card, sum_commonTuple_card,
      ← Finset.sum_add_distrib]
  rw [hfirst, Erdos77Mixed.sum_family_product_in_commonTuple G q F H] at hsum
  exact hsum.trans (Nat.add_le_add_left (mixed_family_moment_le_card_mul G q B F H hB) _)

/-- The mixed tuple moment of an actual Ramsey avoider reaches the smaller
diagonal threshold `R(k-s)-1`, with every deletion hypothesis discharged. -/
theorem mixed_ramsey_commonTuple_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (s k q : ℕ) (hs : 0 < s) (hsk : s ≤ k)
    (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree k) :
    (∑ t : Fin q → V, (commonTuple G t).card * (commonTuple Gᶜ t).card) ≤
      (SimpleGraph.classicalRamsey s k - 1) *
          (∑ v : V, (G.degree v ^ q + Gᶜ.degree v ^ q)) +
        (cliquesIn G Finset.univ s).card * (cliquesIn Gᶜ Finset.univ s).card *
          (SimpleGraph.diagonalRamsey (k - s) - 1) ^ q := by
  classical
  apply mixed_commonTuple_moment_of_deletion G q
    (SimpleGraph.classicalRamsey s k - 1)
    (SimpleGraph.diagonalRamsey (k - s) - 1)
    (cliquesIn G Finset.univ s) (cliquesIn Gᶜ Finset.univ s)
  · intro t
    exact Erdos77Finite.clique_deletion_ramsey G s k hs hGc _
  · intro t
    exact Erdos77Finite.clique_deletion_ramsey Gᶜ s k hs (by simpa using hG) _
  · intro S hS T hT
    exact Erdos77Mixed.mixedCommon_card_le_diagonalRamsey_pred G hsk hG hGc S T
      ((mem_cliquesIn G Finset.univ S s).mp hS).2
      ((mem_cliquesIn Gᶜ Finset.univ T s).mp hT).2

/-- Exact finite mixed-color recurrence, written as a sum over vertex pairs.
This form remains valid at exponent zero. -/
theorem mixed_ramsey_moment_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (s k q : ℕ) (hs : 0 < s) (hsk : s ≤ k)
    (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree k) :
    (∑ v : V, ∑ w : V, (G.neighborFinset v ∩ Gᶜ.neighborFinset w).card ^ q) ≤
      (SimpleGraph.classicalRamsey s k - 1) *
          (∑ v : V, (G.degree v ^ q + Gᶜ.degree v ^ q)) +
        (cliquesIn G Finset.univ s).card * (cliquesIn Gᶜ Finset.univ s).card *
          (SimpleGraph.diagonalRamsey (k - s) - 1) ^ q := by
  rw [← Erdos77Mixed.sum_commonTuple_card_mul G q]
  exact mixed_ramsey_commonTuple_bound G s k q hs hsk hG hGc

/-- At positive exponents, the mixed recurrence has a purely numerical degree term. -/
theorem mixed_ramsey_moment_bound_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (s k q : ℕ) (hs : 0 < s) (hsk : s ≤ k) (hq : 0 < q)
    (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree k) :
    (∑ v : V, ∑ w : V, (G.neighborFinset v ∩ Gᶜ.neighborFinset w).card ^ q) ≤
      (SimpleGraph.classicalRamsey s k - 1) *
          Fintype.card V * (Fintype.card V - 1) ^ q +
        (cliquesIn G Finset.univ s).card * (cliquesIn Gᶜ Finset.univ s).card *
          (SimpleGraph.diagonalRamsey (k - s) - 1) ^ q := by
  apply (mixed_ramsey_moment_bound G s k q hs hsk hG hGc).trans
  simpa only [Nat.mul_assoc] using
    Nat.add_le_add_right
      (Nat.mul_le_mul_left (SimpleGraph.classicalRamsey s k - 1)
        (sum_degree_moment_le G q hq))
      ((cliquesIn G Finset.univ s).card * (cliquesIn Gᶜ Finset.univ s).card *
        (SimpleGraph.diagonalRamsey (k - s) - 1) ^ q)

end Erdos77MixedMoments

#print axioms Erdos77MixedMoments.mul_le_scaled_add_of_le_add
#print axioms Erdos77MixedMoments.sum_mul_le_of_deletion
#print axioms Erdos77MixedMoments.sum_degree_moment_le

#print axioms Erdos77MixedMoments.mixed_family_moment_le_card_mul
#print axioms Erdos77MixedMoments.mixed_commonTuple_moment_of_deletion
#print axioms Erdos77MixedMoments.mixed_ramsey_commonTuple_bound
#print axioms Erdos77MixedMoments.mixed_ramsey_moment_bound
#print axioms Erdos77MixedMoments.mixed_ramsey_moment_bound_pos

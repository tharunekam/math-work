import RamseyTableCertificate
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Erdos77Handshake

open Erdos77Bounds Erdos77Asymmetric Erdos77Conference Erdos77DegreeWindow Erdos77Moments Erdos77Table
open scoped BigOperators

variable {V : Type*} [Fintype V]

/-- An odd-order graph has a vertex of even degree. -/
theorem exists_even_red_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (oddN : Fintype.card V % 2 = 1) : ∃ v, G.degree v % 2 = 0 := by
  classical
  by_contra! none
  have allOdd (i : V) : Odd (G.degree i) := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨m, hm⟩
    have h := none i
    omega
  have full : Finset.univ.filter (fun i : V => Odd (G.degree i)) = Finset.univ := by
    ext i
    simp [allOdd]
  have he := G.even_card_odd_degree_vertices
  rw [full, Finset.card_univ] at he
  obtain ⟨m, hm⟩ := he
  omega

/-- One distinguished vertex supplies one copy of the extra error U-M. -/
theorem single_vertex_excess (f : V → ℤ) (M U : ℤ) (all : ∀ i, M ≤ f i)
    (one : ∃ i, U ≤ f i) : (Fintype.card V : ℤ) * M + (U - M) ≤ ∑ i, f i := by
  obtain ⟨i, hi⟩ := one
  have hs := Finset.single_le_sum (f := fun v : V => f v - M)
    (fun v _ => sub_nonneg.mpr (all v)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  omega

private theorem native_pair {k l N P Q : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hP : SimpleGraph.classicalRamsey (k - 1) l ≤ P)
    (hQ : SimpleGraph.classicalRamsey (l - 1) k ≤ Q)
    (hG : G.CliqueFree k) (hC : Gᶜ.CliqueFree l) (i : Fin N) :
    degreePair N (P - 1) (Q - 1) (G.degree i) (Gᶜ.degree i) := by
  refine ⟨(asymmetric_degree_cap G hk hG hC i).trans (Nat.sub_le_sub_right hP 1),
    (asymmetric_degree_cap Gᶜ hl hC (by simpa using hG) i).trans (Nat.sub_le_sub_right hQ 1), ?_⟩
  rw [SimpleGraph.degree_compl, Fintype.card_fin]
  have h := G.degree_lt_card_verts i
  rw [Fintype.card_fin] at h
  omega

/-- At odd order, an admissible degree interval containing only odd red degrees
is already incompatible with the handshaking lemma. -/
theorem le_of_odd_degrees (k l N P Q : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) (oddN : N % 2 = 1)
    (hP : SimpleGraph.classicalRamsey (k - 1) l ≤ P)
    (hQ : SimpleGraph.classicalRamsey (l - 1) k ≤ Q)
    (allOdd : ∀ d e : ℕ, degreePair N (P - 1) (Q - 1) d e → d % 2 = 1) :
    SimpleGraph.classicalRamsey k l ≤ N := by
  classical
  by_contra bad
  obtain ⟨G, hG, hC⟩ := exists_ramseyFree_of_lt (n := N) (k := k) (l := l) (by omega)
  obtain ⟨i, he⟩ := exists_even_red_degree G (by simpa only [Fintype.card_fin] using oddN)
  have ho := allOdd _ _ (native_pair G hk hl hP hQ hG hC i)
  omega

abbrev signedGap (A B t d e : ℕ) : Prop :=
  3 * ((d : ℤ) - (e : ℤ)) - ((A : ℤ) - (B : ℤ)) ≤ -(t : ℤ) ∨
    (t : ℤ) ≤ 3 * ((d : ℤ) - (e : ℤ)) - ((A : ℤ) - (B : ℤ))

/-- Sharpen the square certificate by paying the even-degree error once.
Both quantified residual bounds are linear degree-gap statements. -/
theorem le_of_even_gap (k l N P Q A B t u : ℕ)
    (hk : 2 ≤ k) (hl : 2 ≤ l) (oddN : N % 2 = 1) (posA : 0 < A) (posB : 0 < B)
    (hP : SimpleGraph.classicalRamsey (k - 1) l ≤ P)
    (hQ : SimpleGraph.classicalRamsey (l - 1) k ≤ Q)
    (hA : SimpleGraph.classicalRamsey (k - 2) l ≤ A)
    (hB : SimpleGraph.classicalRamsey (l - 2) k ≤ B)
    (allGap : ∀ d e : ℕ, degreePair N (P - 1) (Q - 1) d e → signedGap A B t d e)
    (evenGap : ∀ d e : ℕ, degreePair N (P - 1) (Q - 1) d e → d % 2 = 0 → signedGap A B u d e)
    (reject : (N : ℤ) * ((A : ℤ) - (B : ℤ)) ^ 2 <
      3 * (N : ℤ) * ((N : ℤ) - 1) * (((N : ℤ) - 1) - 2 * ((A : ℤ) + (B : ℤ))) +
      (N : ℤ) * (t : ℤ) ^ 2 + ((u : ℤ) ^ 2 - (t : ℤ) ^ 2)) :
    SimpleGraph.classicalRamsey k l ≤ N := by
  classical
  by_contra bad
  obtain ⟨G, hG, hC⟩ := exists_ramseyFree_of_lt (n := N) (k := k) (l := l) (by omega)
  have hr (i j : Fin N) (h : G.Adj i j) : ((commonFinset G {i, j}).card : ℤ) ≤ (A : ℤ) - 1 := by
    have hc := (asymmetric_pair_cap G hk hG hC h).trans (Nat.sub_le_sub_right hA 1)
    omega
  have hb (i j : Fin N) (h : Gᶜ.Adj i j) : ((commonFinset Gᶜ {i, j}).card : ℤ) ≤ (B : ℤ) - 1 := by
    have hc := (asymmetric_pair_cap Gᶜ hl hC (by simpa using hG) h).trans (Nat.sub_le_sub_right hB 1)
    omega
  have pair := native_pair G (by omega : 1 ≤ k) (by omega : 1 ≤ l) hP hQ hG hC
  let score (i : Fin N) : ℤ := (3 * (∑ j : Fin N, edgeSign G i j) - ((A : ℤ) - (B : ℤ))) ^ 2
  have eval (i : Fin N) : score i =
      (3 * ((G.degree i : ℤ) - (Gᶜ.degree i : ℤ)) - ((A : ℤ) - (B : ℤ))) ^ 2 := by
    dsimp only [score]
    rw [row_degree_difference]
  have hall (i : Fin N) : (t : ℤ) ^ 2 ≤ score i := by
    rw [eval]
    exact square_of_gap (allGap _ _ (pair i))
  obtain ⟨i, even⟩ := exists_even_red_degree G (by simpa only [Fintype.card_fin] using oddN)
  have heven : (u : ℤ) ^ 2 ≤ score i := by
    rw [eval]
    exact square_of_gap (evenGap _ _ (pair i) even)
  have lo := single_vertex_excess score ((t : ℤ) ^ 2) ((u : ℤ) ^ 2) hall ⟨i, heven⟩
  rw [Fintype.card_fin] at lo
  have he := asymmetric_order_with_residual (A : ℤ) (B : ℤ) (N : ℤ) (triples (triangle G))
    (fun v : Fin N => ∑ w : Fin N, edgeSign G v w) (by rw [Fintype.card_fin])
    (by simpa only [Fintype.card_fin] using triangle_identity G)
    (by simpa only [Fintype.card_fin] using graph_weighted_cap G A B hr hb)
  change 3 * (N : ℤ) * ((N : ℤ) - 1) * (((N : ℤ) - 1) - 2 * ((A : ℤ) + (B : ℤ))) +
    ∑ v, score v ≤ (N : ℤ) * ((A : ℤ) - (B : ℤ)) ^ 2 at he
  linarith only [lo, he, reject]

/-- At order 71, the square-only comparison is exactly tight for the four supplied caps. -/
theorem four_seven_square_equality :
    3 * (71 : ℤ) * (71 - 1) * ((71 - 1) - 2 * (7 + 30)) + 71 * 37 ^ 2 =
      71 * (7 - 30) ^ 2 := by decide

/-- At the same order, the compulsory even red degree contributes 480 beyond the common minimum. -/
theorem four_seven_handshake_example
    (hP : SimpleGraph.classicalRamsey 3 7 ≤ 26) (hQ : SimpleGraph.classicalRamsey 6 4 ≤ 48)
    (hA : SimpleGraph.classicalRamsey 2 7 ≤ 7) (hB : SimpleGraph.classicalRamsey 5 4 ≤ 30) :
    SimpleGraph.classicalRamsey 4 7 ≤ 71 := by
  apply le_of_even_gap 4 7 71 26 48 7 30 37 43 (by decide) (by decide) (by decide)
    (by decide) (by decide) hP hQ hA hB
  · rintro d e ⟨hd, he, total⟩
    unfold signedGap
    omega
  · rintro d e ⟨hd, he, total⟩ even
    unfold signedGap
    omega
  · decide

/-- A concrete odd-degree-only certificate. -/
theorem three_four_odd_degree_example : SimpleGraph.classicalRamsey 3 4 ≤ 9 := by
  apply le_of_odd_degrees 3 4 9 4 6 (by decide) (by decide) (by decide)
    (Erdos77Certificate.classicalRamsey_two_le 4) Erdos77Certificate.diagonalRamsey_three_le_six
  rintro d e ⟨hd, he, total⟩
  omega

end Erdos77Handshake

#print axioms Erdos77Handshake.exists_even_red_degree
#print axioms Erdos77Handshake.single_vertex_excess
#print axioms Erdos77Handshake.le_of_odd_degrees
#print axioms Erdos77Handshake.le_of_even_gap
#print axioms Erdos77Handshake.four_seven_square_equality
#print axioms Erdos77Handshake.four_seven_handshake_example
#print axioms Erdos77Handshake.three_four_odd_degree_example

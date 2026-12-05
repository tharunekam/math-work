import AsymmetricRamsey
import RamseyCertificate

namespace Erdos77DegreeWindow

open Erdos77Asymmetric Erdos77Bounds Erdos77Moments Erdos77Conference
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Both degrees are integers and sum to N-1. Thus their difference has the
parity of N-1, even if the separate cap interval contains both parities. -/
def degreePair (N redMax blueMax d e : ℕ) : Prop :=
  d ≤ redMax ∧ e ≤ blueMax ∧ d + e = N - 1

theorem signed_parity {N redMax blueMax d e : ℕ} (p : degreePair N redMax blueMax d e) :
    ∃ q : ℤ, (d : ℤ) - (e : ℤ) = ((N - 1 : ℕ) : ℤ) + 2 * q := by
  obtain ⟨_, _, h⟩ := p
  exact ⟨-(e : ℤ), by omega⟩

/-- Every signed row sum is the difference of its two native graph degrees. -/
theorem row_degree_difference (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (∑ j : V, edgeSign G i j) = (G.degree i : ℤ) - (Gᶜ.degree i : ℤ) := by
  have indicator (H : SimpleGraph V) [DecidableRel H.Adj] :
      (∑ j : V, (if H.Adj i j then (1 : ℤ) else 0)) = (H.degree i : ℤ) := by
    have hf : Finset.univ.filter (H.Adj i) = H.neighborFinset i := by
      ext j
      simp
    rw [Finset.sum_boole, hf, SimpleGraph.card_neighborFinset_eq_degree]
  have term (j : V) : edgeSign G i j =
      (if G.Adj i j then (1 : ℤ) else 0) - (if Gᶜ.Adj i j then (1 : ℤ) else 0) := by
    by_cases e : i = j
    · subst j
      simp [edgeSign]
    · by_cases h : G.Adj i j
      · have hc : ¬ Gᶜ.Adj i j := fun hc => hc.2 h
        simp only [edgeSign, if_neg e, if_pos h, if_neg hc, sub_zero]
      · have hc : Gᶜ.Adj i j := ⟨e, h⟩
        simp only [edgeSign, if_neg e, if_neg h, if_pos hc, zero_sub]
  simp_rw [term]
  rw [Finset.sum_sub_distrib, indicator G, indicator Gᶜ]

/-- A positive lower bound over the admissible degree window strengthens the
off-diagonal recurrence by that amount after division by the order. -/
theorem order_with_degree_window (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B M : ℤ) (redMax blueMax : ℕ) (hN : 0 < Fintype.card V)
    (hr : ∀ i j, G.Adj i j → ((commonFinset G {i, j}).card : ℤ) ≤ A - 1)
    (hb : ∀ i j, Gᶜ.Adj i j → ((commonFinset Gᶜ {i, j}).card : ℤ) ≤ B - 1)
    (hdr : ∀ i, G.degree i ≤ redMax) (hdb : ∀ i, Gᶜ.degree i ≤ blueMax)
    (window : ∀ d e, degreePair (Fintype.card V) redMax blueMax d e →
      M ≤ (3 * ((d : ℤ) - (e : ℤ)) - (A - B)) ^ 2) :
    3 * ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 1 - 2 * (A + B)) + M ≤
      (A - B) ^ 2 := by
  have hrw (i : V) : degreePair (Fintype.card V) redMax blueMax (G.degree i) (Gᶜ.degree i) := by
    refine ⟨hdr i, hdb i, ?_⟩
    rw [SimpleGraph.degree_compl]
    have hd := G.degree_lt_card_verts i
    omega
  have he := asymmetric_order_with_residual A B _ (triples (triangle G))
    (fun i : V => ∑ j : V, edgeSign G i j) rfl (triangle_identity G) (graph_weighted_cap G A B hr hb)
  have hs : (∑ _i : V, M) ≤ ∑ i : V, (3 * (∑ j : V, edgeSign G i j) - (A - B)) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    rw [row_degree_difference]
    exact window _ _ (hrw i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  by_contra! bad
  have hp := mul_pos (show (0 : ℤ) < Fintype.card V by exact_mod_cast hN) (sub_pos.mpr bad)
  nlinarith only [he, hs, hp]

/-- The one-vertex common-neighborhood bound for two distinct forbidden clique orders. -/
theorem asymmetric_degree_cap (G : SimpleGraph V) [DecidableRel G.Adj] {k l : ℕ}
    (hk : 1 ≤ k) (hG : G.CliqueFree k) (hC : Gᶜ.CliqueFree l) (i : V) :
    G.degree i ≤ SimpleGraph.classicalRamsey (k - 1) l - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Erdos77Common.common_card_le_of_ramsey_bound
    (s := {i}) (a := 1) (b := k - 1) (k := l)
    (by simpa only [Nat.add_sub_of_le hk] using hG) hC
  · simp
  · intro u hu v hv
    have hui : u = i := Finset.mem_singleton.mp hu
    subst u
    exact (SimpleGraph.mem_neighborFinset G i v).mp hv
  · intro h
    apply clique_or_compl_of_classicalRamsey_le_card G (k - 1) l (G.neighborFinset i)
    omega

/-- In the (3,4) problem at N=9, red degree at most 3 forces row
error at least 16, although the triangle budget allows only 4 on average. -/
theorem nine_vertex_error (d e : ℕ) (hw : degreePair 9 3 8 d e) :
    (16 : ℤ) ≤ (3 * ((d : ℤ) - (e : ℤ)) - ((1 : ℤ) - 3)) ^ 2 := by
  obtain ⟨hd, _, hde⟩ := hw
  let t : ℤ := 3 * ((d : ℤ) - (e : ℤ)) - ((1 : ℤ) - 3)
  have ht : t ≤ -4 := by dsimp only [t]; omega
  change 16 ≤ t ^ 2
  have hs := mul_nonneg (show 0 ≤ -t - 4 by omega) (show 0 ≤ -t + 4 by omega)
  nlinarith only [hs]

theorem classicalRamsey_three_four_le_nine : SimpleGraph.classicalRamsey 3 4 ≤ 9 := by
  classical
  by_contra bad
  obtain ⟨G, hG, hC⟩ := exists_ramseyFree_of_lt (k := 3) (l := 4) (n := 9) (by omega)
  have hr (i j : Fin 9) (hij : G.Adj i j) : ((commonFinset G {i, j}).card : ℤ) ≤ 1 - 1 := by
    have cap := asymmetric_pair_cap G (by decide : 2 ≤ 3) hG hC hij
    change (commonFinset G {i, j}).card ≤ SimpleGraph.classicalRamsey 1 4 - 1 at cap
    have one := Erdos77Certificate.classicalRamsey_one_le 4
    omega
  have hb (i j : Fin 9) (hij : Gᶜ.Adj i j) : ((commonFinset Gᶜ {i, j}).card : ℤ) ≤ 3 - 1 := by
    have cap := asymmetric_pair_cap Gᶜ (by decide : 2 ≤ 4) hC (by simpa using hG) hij
    change (commonFinset Gᶜ {i, j}).card ≤ SimpleGraph.classicalRamsey 2 3 - 1 at cap
    have two := Erdos77Certificate.classicalRamsey_two_le 3
    omega
  have hdr (i : Fin 9) : G.degree i ≤ 3 := by
    have cap := asymmetric_degree_cap G (by decide : 1 ≤ 3) hG hC i
    change G.degree i ≤ SimpleGraph.classicalRamsey 2 4 - 1 at cap
    have two := Erdos77Certificate.classicalRamsey_two_le 4
    omega
  have hdb (i : Fin 9) : Gᶜ.degree i ≤ 8 := by
    have h := Gᶜ.degree_lt_card_verts i
    rw [Fintype.card_fin] at h
    omega
  have h := order_with_degree_window G 1 3 16 3 8 (by decide) hr hb hdr hdb
    (fun d e h => nine_vertex_error d e (by simpa only [Fintype.card_fin] using h))
  norm_num at h

end Erdos77DegreeWindow

#print axioms Erdos77DegreeWindow.signed_parity
#print axioms Erdos77DegreeWindow.row_degree_difference
#print axioms Erdos77DegreeWindow.order_with_degree_window
#print axioms Erdos77DegreeWindow.asymmetric_degree_cap
#print axioms Erdos77DegreeWindow.nine_vertex_error
#print axioms Erdos77DegreeWindow.classicalRamsey_three_four_le_nine

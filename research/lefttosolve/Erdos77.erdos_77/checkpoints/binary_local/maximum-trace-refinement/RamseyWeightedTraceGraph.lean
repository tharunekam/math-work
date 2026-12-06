import RamseyMaximumTraces
import RamseyWeightedFinset
import Mathlib.Data.Nat.Choose.Sum

namespace Erdos77Traces

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def missingTrace (I : Finset V) (x : V) : Finset V := I.filter (fun i => ¬ G.Adj i x)

theorem face_eq_trace_filter (S I T : Finset V) :
    face G S I T = (S \ I).filter (fun x => missingTrace G I x ⊆ T) := by
  classical
  ext x
  simp only [face, Finset.mem_filter]
  constructor
  · rintro ⟨hx, all⟩
    refine ⟨hx, fun i hi => ?_⟩
    by_contra hT
    obtain ⟨hI, nonedge⟩ := Finset.mem_filter.mp hi
    exact nonedge (all i (Finset.mem_sdiff.mpr ⟨hI, hT⟩))
  · rintro ⟨hx, sub⟩
    refine ⟨hx, fun i hi => ?_⟩
    by_contra nonedge
    have p := Finset.mem_sdiff.mp hi
    exact p.2 (sub (Finset.mem_filter.mpr ⟨p.1, nonedge⟩))

private theorem choose_weight (q k t : ℕ) :
    (k+t).choose t * q^k ≤ (q+1)^(k+t) := by
  have term := Finset.single_le_sum
    (f := fun j : ℕ => q^j * 1^(k+t-j) * (k+t).choose j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : k<k+t+1))
  have total : (∑ j ∈ Finset.range (k+t+1), q^j * 1^(k+t-j) * (k+t).choose j) =
      (q+1)^(k+t) := by simpa only [Nat.cast_id] using (add_pow q 1 (k+t)).symm
  rw [total] at term
  rw [← Nat.choose_symm_add, Nat.mul_comm]
  simpa only [one_pow, mul_one] using term

/-- The full distribution of missing traces at a maximum clique, with
natural-number weights. The power moment controls all trace widths at once. -/
theorem graph_weighted_trace (S I : Finset V) (k q : ℕ) (positive : 0 < q) (hI : I ⊆ S)
    (red : G.IsClique (I : Set V))
    (maximal : ∀ J ⊆ S, G.IsClique (J : Set V) → J.card ≤ I.card)
    (blue : Gᶜ.CliqueFree (k+1)) :
    q^k * ((q*q)^I.card + ∑ x ∈ S \ I, (q*q)^(I.card-(missingTrace G I x).card)) ≤
      (q+1)^k * (q*q+q)^I.card := by
  classical
  let a := q*q-1
  have aa : a+1=q*q := by
    have : 0<q*q := Nat.mul_pos positive positive
    dsimp [a]
    omega
  have uniform (T : Finset V) (ht : T ∈ I.powerset) :
      q^k * (1+(face G S I T).card) ≤ (q+1)^(k+T.card) := by
    have localCap := face_bound G S I T k hI red maximal (Finset.mem_powerset.mp ht) blue
    have binomial := Erdos77Rules.classicalRamsey_choose T.card k
    rw [Nat.add_comm T.card k] at binomial
    have cap : 1+(face G S I T).card ≤ (k+T.card).choose T.card := by omega
    exact (Nat.mul_le_mul_left _ cap).trans (by
      rw [Nat.mul_comm]
      exact choose_weight q k T.card)
  have emptySum : (a+1)^I.card = ∑ T ∈ I.powerset, a^(I.card-T.card) := by
    simpa only [one_pow, one_mul, Nat.add_comm 1 a] using
      (Finset.sum_pow_mul_eq_add_pow (1:ℕ) a I).symm
  have count := Erdos77WeightedFinset.weighted_face_count (S \ I) I
    (missingTrace G I) (fun x _ => Finset.filter_subset _ _) a
  simp_rw [← face_eq_trace_filter] at count
  calc
    _ = q^k * ((∑ T ∈ I.powerset, a^(I.card-T.card)) +
        ∑ T ∈ I.powerset, a^(I.card-T.card) * (face G S I T).card) := by
      rw [← aa, emptySum, count]
    _ = ∑ T ∈ I.powerset, a^(I.card-T.card) * (q^k * (1+(face G S I T).card)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      ring
    _ ≤ ∑ T ∈ I.powerset, a^(I.card-T.card) * (q+1)^(k+T.card) :=
      Finset.sum_le_sum fun T ht => Nat.mul_le_mul_left _ (uniform T ht)
    _ = (q+1)^k * (∑ T ∈ I.powerset, (q+1)^T.card * a^(I.card-T.card)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      rw [pow_add]
      ac_rfl
    _ = _ := by
      rw [Finset.sum_pow_mul_eq_add_pow, show q+1+a=q*q+q by omega]

end Erdos77Traces

#print axioms Erdos77Traces.face_eq_trace_filter
#print axioms Erdos77Traces.graph_weighted_trace

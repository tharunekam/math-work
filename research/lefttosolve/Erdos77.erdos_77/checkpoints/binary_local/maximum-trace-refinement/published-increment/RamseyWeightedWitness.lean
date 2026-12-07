import RamseyWitnessScales
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos77SplitTrace

open Finset SimpleGraph

open scoped Classical in
noncomputable def witnessCharge {V I : Type*} (F : Finset I) (U : I → Finset V)
    (w : I → ℕ) (v : V) : ℕ :=
  ∑ i∈F, if v∈U i then w i else 0

/-- Count a weighted set of incidences in the two possible orders.
This applies to rational weights after clearing a common denominator. -/
theorem witness_weighted_incidence {V I : Type*} (O : Finset V) (F : Finset I)
    (U : I → Finset V) (w : I → ℕ) (cap : ℕ) (bound : ∀ i∈F,(U i).card≤cap) :
    (∑ v∈O,witnessCharge F U w v) ≤ cap*(∑ i∈F,w i) := by
  classical
  unfold witnessCharge
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_filter]
  have sub : O.filter (fun v => v∈U i) ⊆ U i :=
    fun v hv => (Finset.mem_filter.mp hv).2
  calc
    (∑ _v∈O.filter (fun v => v∈U i), w i) =
        (O.filter (fun v => v∈U i)).card*w i := by simp
    _ ≤ cap*w i := Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans (bound i hi))

open scoped Classical in
/-- A fractional old-clique witness cover in a genuinely avoiding graph
bounds the next order by its weighted cost. Red and blue witnesses have
their own capacities, also for unequal increases in the Ramsey indices. -/
theorem fractional_witness_order {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M : Finset V) (k l i j d : ℕ) (wr wb : Finset V → ℕ)
    (red : G.CliqueFree (k+i)) (blue : Gᶜ.CliqueFree (l+j))
    (cover : ∀ v∈Finset.univ \ M,d ≤
      witnessCharge (witnesses G M (k-1)) (supported G M) wr v +
      witnessCharge (witnesses Gᶜ M (l-1)) (supported Gᶜ M) wb v) :
    (Finset.univ \ M).card*d ≤
      (classicalRamsey (i+1) (l+j)-1)*(∑ P∈witnesses G M (k-1), wr P) +
      (classicalRamsey (j+1) (k+i)-1)*(∑ P∈witnesses Gᶜ M (l-1), wb P) := by
  classical
  let O := Finset.univ \ M
  let R := witnesses G M (k-1)
  let B := witnesses Gᶜ M (l-1)
  have ar : ∀ P∈R,(supported G M P).card ≤ classicalRamsey (i+1) (l+j)-1 :=
    fun P hp => witness_support_bound G M P k i (l+j) red blue (Finset.mem_filter.mp hp).2
  have comp : Gᶜᶜ.CliqueFree (k+i) := by simpa only [compl_compl] using red
  have ab : ∀ P∈B,(supported Gᶜ M P).card ≤ classicalRamsey (j+1) (k+i)-1 :=
    fun P hp => witness_support_bound Gᶜ M P l j (k+i) blue comp (Finset.mem_filter.mp hp).2
  calc
    O.card*d = ∑ _v∈O,d := by simp
    _ ≤ ∑ v∈O,(witnessCharge R (supported G M) wr v +
        witnessCharge B (supported Gᶜ M) wb v) := Finset.sum_le_sum cover
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := Nat.add_le_add (witness_weighted_incidence O R (supported G M) wr _ ar)
        (witness_weighted_incidence O B (supported Gᶜ M) wb _ ab)

end Erdos77SplitTrace

#print axioms Erdos77SplitTrace.witness_weighted_incidence
#print axioms Erdos77SplitTrace.fractional_witness_order

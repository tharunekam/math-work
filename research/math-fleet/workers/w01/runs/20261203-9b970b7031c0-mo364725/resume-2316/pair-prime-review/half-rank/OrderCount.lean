import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace W01MO364725.PairPrime.HalfRank
open scoped BigOperators Classical

section Swap
variable {V : Type*} [DecidableEq V] (s t : Finset V) (e : ↥s ≃ ↥t)
private def exchangeFun (x : V) : V :=
  if hx : x ∈ s then e ⟨x,hx⟩ else if hx : x ∈ t then e.symm ⟨x,hx⟩ else x

private theorem exchange_left (i : ↥s) : exchangeFun s t e i = e i := by
  simp [exchangeFun, i.property]

private theorem exchange_right (h : Disjoint s t) (i : ↥t) : exchangeFun s t e i = e.symm i := by
  have hn : (i : V) ∉ s := fun hi => Finset.disjoint_left.mp h hi i.property
  simp [exchangeFun, hn, i.property]

private theorem exchange_inv (h : Disjoint s t) : Function.Involutive (exchangeFun s t e) := by
  intro a
  by_cases ha : a ∈ s
  · let i : ↥s := ⟨a,ha⟩
    change exchangeFun s t e (exchangeFun s t e i) = i
    rw [exchange_left, exchange_right _ _ _ h]
    simp
  · by_cases ht : a ∈ t
    · let i : ↥t := ⟨a,ht⟩
      change exchangeFun s t e (exchangeFun s t e i) = i
      rw [exchange_right _ _ _ h, exchange_left]
      simp
    · simp [exchangeFun, ha, ht]

private def exchange (h : Disjoint s t) : Equiv.Perm V :=
  ⟨exchangeFun s t e, exchangeFun s t e, exchange_inv s t e h, exchange_inv s t e h⟩

end Swap

/-- An extension vertex precedes every vertex of this ridge. -/
def Hit {V : Type*} [LinearOrder V] (o : Equiv.Perm V) (s t : Finset V) : Prop :=
  ∃ u ∈ t, ∀ a ∈ s, o u < o a

/-- At least half of all orders hit a given ridge whenever it has as many extensions as vertices. -/
theorem order_bound {V : Type*} [LinearOrder V] [Fintype V] (s t : Finset V)
    (hs : s.Nonempty) (hd : Disjoint s t) (hc : s.card ≤ t.card) :
    Fintype.card (Equiv.Perm V) ≤ 2 * Fintype.card {o : Equiv.Perm V // Hit o s t} := by
  classical
  obtain ⟨t', ht', hct⟩ := Finset.exists_subset_card_eq hc
  let e : ↥s ≃ ↥t' := Fintype.equivOfCardEq (by simpa using hct.symm)
  have hd' : Disjoint s t' := Finset.disjoint_left.mpr fun _ ha hb => Finset.disjoint_left.mp hd ha (ht' hb)
  let τ := exchange s t' e hd'
  have maps (o : Equiv.Perm V) (bad : ¬Hit o s t) : Hit (τ.trans o) s t := by
    obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image s o hs
    have lt_ext (b : V) (hb : b ∈ t) : o a < o b := by
      by_contra! h
      have hne : o b ≠ o a := fun he => Finset.disjoint_left.mp hd ha (o.injective he ▸ hb)
      exact bad ⟨b,hb,fun z hz => lt_of_lt_of_le (lt_of_le_of_ne h hne) (hmin z hz)⟩
    let i : ↥s := ⟨a,ha⟩
    refine ⟨e i, ht' (e i).property, ?_⟩
    intro z hz
    let j : ↥s := ⟨z,hz⟩
    change o (exchangeFun s t' e (e i)) < o (exchangeFun s t' e j)
    rw [exchange_right _ _ _ hd', exchange_left]
    simp only [Equiv.symm_apply_apply]
    exact lt_ext (e j) (ht' (e j).property)
  let f : {o : Equiv.Perm V // ¬ Hit o s t} → {o : Equiv.Perm V // Hit o s t} :=
    fun o => ⟨τ.trans o.val, maps o.val o.property⟩
  have hf : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    apply Equiv.ext
    intro v
    have ev := congrArg (fun z : {o : Equiv.Perm V // Hit o s t} => z.val (τ.symm v)) eq
    simpa [f] using ev
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_subtype_compl] at h
  omega

private theorem card_indicator {U : Type*} [Fintype U] (b : U → Prop) [DecidablePred b] :
        (Finset.univ.filter b).card = ∑ u : U, if b u then 1 else 0 := by
  exact_mod_cast (Finset.natCast_card_filter (R := ℕ) b Finset.univ)

/-- Finite double counting, independent of the incidence geometry. -/
theorem order_with_many_hits {O R : Type*} [Fintype O] [Nonempty O] [Fintype R]
    (hit : O → R → Prop) [DecidableRel hit]
    (hr : ∀ r, Fintype.card O ≤ 2 * (Finset.univ.filter fun o => hit o r).card) :
    ∃ o : O, Fintype.card R ≤ 2 * (Finset.univ.filter fun r => hit o r).card := by
  classical
  by_contra! bad
  have lo : ∑ r : R, Fintype.card O ≤ ∑ r : R, 2 * (Finset.univ.filter fun o => hit o r).card :=
    Finset.sum_le_sum fun r _ => hr r
  have hi : ∑ o : O, 2 * (Finset.univ.filter fun r => hit o r).card < ∑ _ : O, Fintype.card R :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun o _ => bad o
  have e : (∑ r : R, 2 * (Finset.univ.filter fun o => hit o r).card) =
      ∑ o : O, 2 * (Finset.univ.filter fun r => hit o r).card := by
    calc
      _ = ∑ r : R, ∑ o : O, 2 * (if hit o r then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [card_indicator (U := O) (fun o => hit o r), Finset.mul_sum]
      _ = ∑ o : O, ∑ r : R, 2 * (if hit o r then 1 else 0) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro o _
        rw [card_indicator (U := R) (fun r => hit o r), Finset.mul_sum]
  rw [e] at lo
  have absurd := lt_of_le_of_lt lo hi
  simp [Nat.mul_comm] at absurd

#print axioms order_bound
#print axioms order_with_many_hits
end W01MO364725.PairPrime.HalfRank

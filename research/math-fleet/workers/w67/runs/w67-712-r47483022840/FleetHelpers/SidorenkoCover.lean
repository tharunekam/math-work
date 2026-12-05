import FleetHelpers.CyclicOccupancy
import FleetHelpers.NestedSelection
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

/-! Sidorenko's cyclic-colour construction. The first r selected vertices meet the
strict prefix requirements in a rotating window of r−1 colour classes. -/

namespace FleetHelpers.SidorenkoCover

open Finset FleetHelpers.CyclicOccupancy

variable {V : Type*} [DecidableEq V] {q : ℕ} [NeZero q]

def freq (S : Finset V) (χ : V → Fin q) (i : ℕ) : ℕ :=
  (S.filter (fun x => χ x = Fin.ofNat q i)).card

def prefixSet (S : Finset V) (χ : V → Fin q) (j : Fin q) (s : ℕ) : Finset V :=
  S.filter fun x => (χ x - j).val < s

omit [DecidableEq V] in
theorem freq_total (S : Finset V) (χ : V → Fin q) :
    ∑ i ∈ range q, freq S χ i = S.card := by
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ i : Fin q, (S.filter fun x => χ x = Fin.ofNat q i.val).card) = _
  simp only [Fin.ofNat_val_eq_self, card_filter]
  rw [sum_comm]
  simp

theorem colour_at_offset (c j : Fin q) (t : ℕ) (ht : t < q) :
    c = Fin.ofNat q (j.val+t) ↔ (c-j).val = t := by
  have add : Fin.ofNat q t + j = Fin.ofNat q (j.val+t) := by
    apply Fin.ext
    simp [Fin.val_add,Nat.add_comm,Nat.add_mod]
  rw [← add, ← sub_eq_iff_eq_add]
  constructor
  · intro h
    simpa [Fin.ofNat, Nat.mod_eq_of_lt ht] using congrArg Fin.val h
  · intro h
    apply Fin.ext
    simpa [Fin.ofNat, Nat.mod_eq_of_lt ht] using h

omit [DecidableEq V] in
theorem window_eq_card (S : Finset V) (χ : V → Fin q) (j : Fin q) (s : ℕ) (hs : s ≤ q) :
    window q (freq S χ) j.val s = (prefixSet S χ j s).card := by
  unfold window
  have term (i : ℕ) (hi : i ∈ range s) :
      freq S χ ((j.val+i)%q) = ∑ x ∈ S, if (χ x-j).val = i then 1 else 0 := by
    have reduce : Fin.ofNat q ((j.val+i)%q) = Fin.ofNat q (j.val+i) := by apply Fin.ext; simp
    unfold freq
    rw [reduce,card_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : χ x = Fin.ofNat q (j.val+i)
    · exact (if_pos h).trans (if_pos ((colour_at_offset (χ x) j i ((mem_range.mp hi).trans_le hs)).mp h)).symm
    · exact (if_neg h).trans (if_neg (mt (colour_at_offset (χ x) j i ((mem_range.mp hi).trans_le hs)).mpr h)).symm
  rw [sum_congr rfl term,sum_comm]
  unfold prefixSet
  rw [card_filter]
  apply sum_congr rfl
  intro x _
  simp

def Missing (r : ℕ) (χ : V → Fin q) (E : Finset V) : Prop :=
  ∃ j : Fin q, ∀ s : Fin r, 0 < s.val → s.val < (prefixSet E χ j s.val).card

instance (r : ℕ) (χ : V → Fin q) (E : Finset V) : Decidable (Missing r χ E) := by
  unfold Missing
  infer_instance

theorem exists_missing (d : ℕ) (hd : d+1 ≤ q) (S : Finset V) (size : S.card = q+1)
    (χ : V → Fin q) : ∃ E ∈ S.powersetCard (d+2), Missing (d+2) χ E := by
  obtain ⟨idx,good,_⟩ := exists_unique_admissible (Nat.pos_of_ne_zero (NeZero.ne q)) (freq S χ)
    ((freq_total S χ).trans size)
  let j : Fin q := ⟨idx,good.1⟩
  let A := fun t => prefixSet S χ j (t+1)
  have nested : Monotone A := by
    intro a b hab x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by have h := (mem_filter.mp hx).2; omega⟩
  have enough (t : ℕ) (ht : t ≤ d) : t+2 ≤ (A t).card := by
    have lt := good.2 (t+1) (by omega) (by omega)
    change t+1 < window q (freq S χ) j.val (t+1) at lt
    rw [window_eq_card _ _ _ _ (by omega)] at lt
    exact lt
  obtain ⟨E,inside,card,quota⟩ := FleetHelpers.NestedSelection.select A nested d enough
  have sub : E ⊆ S := inside.trans (filter_subset _ _)
  refine ⟨E,mem_powersetCard.mpr ⟨sub,card⟩,j,?_⟩
  intro s hs
  have srange := s.isLt
  have bound := quota (s.val-1) (by omega)
  have eq : E ∩ A (s.val-1) = prefixSet E χ j s.val := by
    ext x
    simp only [A,prefixSet,mem_inter,mem_filter,show s.val-1+1 = s.val by omega]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  rw [eq] at bound
  omega

def edges [Fintype V] (r : ℕ) (χ : V → Fin q) : Finset (Finset V) :=
  univ.powersetCard r |>.filter (fun E => ¬ Missing r χ E)

theorem edges_free [Fintype V] (d : ℕ) (hd : d+1 ≤ q) (χ : V → Fin q) :
    ¬ (edges (d+2) χ).ContainsCompleteHypergraph (d+2) (q+1) := by
  rintro ⟨S,size,all⟩
  obtain ⟨E,inside,missing⟩ := exists_missing d hd S size χ
  exact (mem_filter.mp (all inside)).2 missing

end FleetHelpers.SidorenkoCover

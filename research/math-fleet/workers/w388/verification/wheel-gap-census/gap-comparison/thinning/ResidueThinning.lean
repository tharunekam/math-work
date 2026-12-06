import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Averaging all translated unit classes recovers the full one-row thinning
factor for an arbitrary finite set of integer sites, including repeated residues. -/

noncomputable section

namespace WheelResidueThinning

def unitResidues (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  (Finset.univ : Finset ((ZMod m)ˣ)).map
    (⟨fun u : (ZMod m)ˣ => u.val, Units.val_injective⟩ : (ZMod m)ˣ ↪ ZMod m)

theorem mem_unitResidues (m : ℕ) [NeZero m] (r : ZMod m) :
    r ∈ unitResidues m ↔ IsUnit r := by
  constructor
  · intro h
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp h
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    exact Finset.mem_map.mpr ⟨u, Finset.mem_univ _, hu⟩

theorem card_unitResidues (m : ℕ) [NeZero m] :
    (unitResidues m).card = Nat.totient m := by
  rw [unitResidues, Finset.card_map, Finset.card_univ, ZMod.card_units_eq_totient]

def survivors (m : ℕ) [NeZero m] (S : Finset ℕ) (t : ZMod m) : ℕ :=
  (S.filter fun (x : ℕ) => (x : ZMod m) - t ∈ unitResidues m).card

theorem single_site (m : ℕ) [NeZero m] (x : ℕ) :
    (∑ t : ZMod m, if (x : ZMod m) - t ∈ unitResidues m then 1 else 0 : ℕ) =
      Nat.totient m := by
  let e : ZMod m ≃ ZMod m :=
    { toFun := fun t => (x : ZMod m) - t
      invFun := fun t => (x : ZMod m) - t
      left_inv := fun t => sub_sub_cancel (x : ZMod m) t
      right_inv := fun t => sub_sub_cancel (x : ZMod m) t }
  calc
    _ = ∑ t : ZMod m, if t ∈ unitResidues m then 1 else 0 :=
      e.sum_comp (fun t => if t ∈ unitResidues m then (1 : ℕ) else 0)
    _ = (unitResidues m).card := by simp
    _ = _ := card_unitResidues _

theorem total_survivors (m : ℕ) [NeZero m] (S : Finset ℕ) :
    (∑ t : ZMod m, survivors m S t) = S.card * Nat.totient m := by
  calc
    _ = ∑ t : ZMod m, ∑ x ∈ S,
          if (x : ZMod m) - t ∈ unitResidues m then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [survivors, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ x ∈ S, ∑ t : ZMod m,
          if (x : ZMod m) - t ∈ unitResidues m then 1 else 0 := Finset.sum_comm
    _ = _ := Finset.sum_const_nat fun x _ => single_site m x

theorem lower_unthinned (m : ℕ) [NeZero m] (S : Finset ℕ) (k : ℕ)
    (all_shifts : ∀ t : ZMod m, k ≤ survivors m S t) :
    m * k ≤ S.card * Nat.totient m := by
  calc
    _ = ∑ _t : ZMod m, k := by simp [ZMod.card]
    _ ≤ ∑ t : ZMod m, survivors m S t := Finset.sum_le_sum fun t _ => all_shifts t
    _ = _ := total_survivors _ _

#print axioms mem_unitResidues
#print axioms card_unitResidues
#print axioms single_site
#print axioms total_survivors
#print axioms lower_unthinned

end WheelResidueThinning

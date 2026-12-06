import W390FourPartRepair

/-! A closed edit-distance formula for every four-color blowup, allowing empty classes. -/

namespace W390FourPart

open W390Clone W390Representatives W390WeightedTransversals

variable {V : Type*} [Fintype V]

def largestClass (c : V → Fin 4) : ℕ :=
  Finset.univ.sup (fun i => Fintype.card (Fiber c i))

/-- The formula uses natural division and therefore includes the empty ambient type. -/
def repairDistance (c : V → Fin 4) (A : Finset (Finset (Fin 4))) : ℕ :=
  if A.card = 1 ∨ A.card = 4 then weight c Finset.univ / largestClass c else 0

variable [DecidableEq V]

/-- The minimum over every uniform clean target in the registered unordered edit metric. -/
theorem total_isLeast (c : V → Fin 4) (A : Finset (Finset (Fin 4)))
    (hA : A ⊆ Finset.univ.powersetCard 3) :
    IsLeast {t : ℕ | ∃ H : Finset (Finset V), H ⊆ Finset.univ.powersetCard 3 ∧
      CleanOn H Finset.univ ∧ W390.editCost (pull c A) H = t} (repairDistance c A) := by
  classical
  by_cases occupied : ∀ i, 0 < Fintype.card (Fiber c i)
  · obtain ⟨m, hm, peak⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      (fun i => Fintype.card (Fiber c i)) Finset.univ_nonempty
    have largest (i : Fin 4) : Fintype.card (Fiber c i) ≤ Fintype.card (Fiber c m) :=
      peak i (Finset.mem_univ i)
    have maxeq : largestClass c = Fintype.card (Fiber c m) := by
      change (Finset.univ.sup (fun j : Fin 4 => Fintype.card (Fiber c j))) = _
      exact le_antisymm (Finset.sup_le peak)
        (Finset.le_sup (f := fun j : Fin 4 => Fintype.card (Fiber c j)) hm)
    obtain ⟨H, hH, clean, cost, lowerBound⟩ := exact_repair_cost c occupied m largest A hA
    have value :
        (if A.card = 1 ∨ A.card = 4 then weight c (face m) else 0) = repairDistance c A := by
      rw [repairDistance, maxeq, face_weight_eq_div c m (occupied m)]
    rw [← value]
    refine ⟨⟨H, hH, clean, cost⟩, ?_⟩
    rintro t ⟨B, hB, hc, rfl⟩
    exact lowerBound B hB hc
  · push Not at occupied
    obtain ⟨i, hi⟩ := occupied
    have zero : Fintype.card (Fiber c i) = 0 := by omega
    have missing (x : V) : c x ≠ i := by
      intro eq
      have positive : 0 < Fintype.card (Fiber c i) := Fintype.card_pos_iff.mpr ⟨⟨x, eq⟩⟩
      omega
    have emptyProduct : weight c Finset.univ = 0 := by
      rw [← face_weight_mul c i, zero, mul_zero]
    have value : repairDistance c A = 0 := by simp [repairDistance, emptyProduct]
    rw [value]
    exact ⟨⟨pull c A, pull_uniform c A, clean_of_missing_class c i missing A hA,
      W390.editCost_self _⟩, fun _ _ => Nat.zero_le _⟩

end W390FourPart

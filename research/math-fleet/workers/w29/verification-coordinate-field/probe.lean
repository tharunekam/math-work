import OMAStatements.S_mo_361229
/-!
Exact coordinate-field identity for the generic-line minimal-polynomial bridge.
New proof using only pinned Mathlib. This is an unverified candidate.
-/
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace ProfiniteDomain.GenericLine

/-- The generic line base field is exactly the original coordinate field with the
independent denominator and slope parameters adjoined. The intercepts contribute
no additional generators after the line variable is adjoined. -/
theorem coordinate_field_eq
    {k K E L : Type*} [Field k] [Field K] [Field E] [Field L]
    [Algebra k K] [Algebra k E] [Algebra k L] [Algebra K L] [Algebra E L]
    [IsScalarTower k K L] [IsScalarTower k E L]
    {n : ℕ} (t : Fin (n + 1) → K) (p : Fin n → Fin 3 → E)
    (hpind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hpgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (hrel : ∀ i, algebraMap K L (t i.succ) * algebraMap E L (p i 0) =
      algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap K L (t 0)) :
    (IntermediateField.adjoin E {algebraMap K L (t 0)}).restrictScalars k =
      IntermediateField.adjoin k
        (Set.range (algebraMap K L ∘ t) ∪
          Set.range (fun q : Fin n × Fin 2 =>
            algebraMap E L (p q.1 q.2.castSucc))) := by
  classical
  let τ := algebraMap K L (t 0)
  let N := IntermediateField.adjoin E {τ}
  let D := IntermediateField.adjoin k
    (Set.range (algebraMap K L ∘ t) ∪
      Set.range (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)))
  have htD (i : Fin (n + 1)) : algebraMap K L (t i) ∈ D :=
    IntermediateField.subset_adjoin k _ (Set.mem_union_left _ ⟨i, rfl⟩)
  have hrD (q : Fin n × Fin 2) : algebraMap E L (p q.1 q.2.castSucc) ∈ D :=
    IntermediateField.subset_adjoin k _ (Set.mem_union_right _ ⟨q, rfl⟩)
  have hp0 (i : Fin n) : p i 0 ≠ 0 := by
    intro h
    have hX : (MvPolynomial.X (i, (0 : Fin 3)) : MvPolynomial (Fin n × Fin 3) k) = 0 :=
      hpind (by simp [h])
    exact MvPolynomial.X_ne_zero (i, (0 : Fin 3)) hX
  have hpD (q : Fin n × Fin 3) : algebraMap E L (p q.1 q.2) ∈ D := by
    rcases q with ⟨i, j⟩
    fin_cases j
    · exact hrD (i, 0)
    · exact hrD (i, 1)
    · have heq : algebraMap E L (p i 2) =
          algebraMap K L (t i.succ) * algebraMap E L (p i 0) -
            algebraMap E L (p i 1) * τ := by
        rw [hrel]
        dsimp only [τ]
        ring
      change algebraMap E L (p i 2) ∈ D
      rw [heq]
      exact D.sub_mem (D.mul_mem (htD i.succ) (hrD (i, 0)))
        (D.mul_mem (hrD (i, 1)) (htD 0))
  have hE : ∀ e : E, algebraMap E L e ∈ D := by
    have hp_le : IntermediateField.adjoin k
        (Set.range (algebraMap E L ∘ (fun q : Fin n × Fin 3 => p q.1 q.2))) ≤ D :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hpD q)
    intro e
    have he : e ∈ IntermediateField.adjoin k
        (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) :=
      hpgen ▸ IntermediateField.mem_top
    have hmap : IsScalarTower.toAlgHom k E L e ∈
        (IntermediateField.adjoin k
          (Set.range fun q : Fin n × Fin 3 => p q.1 q.2)).map
            (IsScalarTower.toAlgHom k E L) := ⟨e, he, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at hmap
    exact hp_le hmap
  have hτN : τ ∈ N := IntermediateField.mem_adjoin_simple_self E τ
  have htN (i : Fin (n + 1)) : algebraMap K L (t i) ∈ N := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hτN
    · have h0 : algebraMap E L (p j 0) ≠ 0 := fun h =>
        hp0 j ((algebraMap E L).injective (h.trans (map_zero _).symm))
      have heq : algebraMap K L (t j.succ) =
          (algebraMap E L (p j 2) + algebraMap E L (p j 1) * τ) /
            algebraMap E L (p j 0) :=
        (eq_div_iff h0).mpr (hrel j)
      rw [heq]
      exact N.div_mem
        (N.add_mem (N.algebraMap_mem (p j 2))
          (N.mul_mem (N.algebraMap_mem (p j 1)) hτN))
        (N.algebraMap_mem (p j 0))
  change N.restrictScalars k = D
  refine le_antisymm ?_ ?_
  · have hND : N.toSubfield ≤ D.toSubfield :=
      IntermediateField.adjoin_le_subfield E {τ}
        (by rintro _ ⟨e, rfl⟩; exact hE e)
        (Set.singleton_subset_iff.mpr (htD 0))
    exact fun z hz => hND hz
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i, rfl⟩ | ⟨q, rfl⟩)
    · exact htN i
    · exact N.algebraMap_mem (p q.1 q.2.castSucc)

end ProfiniteDomain.GenericLine

#print axioms ProfiniteDomain.GenericLine.coordinate_field_eq

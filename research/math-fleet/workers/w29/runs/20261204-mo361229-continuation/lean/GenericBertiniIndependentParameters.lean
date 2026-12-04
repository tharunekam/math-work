import Mathlib
/-!
Append after CompactBertiniPort.lean. Based on AxiomMath/Stacks
012108f61d7f92a6ffc35ec3f263b6da5d438125, BertiniGenericLine.lean, Apache-2.0.
Modified theorem: preserves the full original conclusion and additionally proves that
the two slope/denominator parameters per cut form a transcendence basis over the
original function field. The new assertions are proved in the same induction.
Unverified Lean 4.33.1 candidate; no additional assumptions.
-/
namespace Algebra
universe u
open MvPolynomial

theorem exists_isGeometricallyIrreducible_genericLine_with_pureTranscendence (k K : Type u) [Field k] [Field K]
    [Algebra k K] [Algebra.IsGeometricallyIrreducible k K]
    (hfg : (⊤ : IntermediateField k K).FG) (n : ℕ) {ι : Type u} (s : K) (t : Fin n → K)
    (w : ι → K)
    (hind : AlgebraicIndependent k fun o : Option (Fin n ⊕ ι) => o.elim s (Sum.elim t w)) :
    ∃ (E L : Type u) (_ : Field E) (_ : Field L) (_ : Algebra k E) (_ : Algebra E L)
      (_ : Algebra k L) (_ : Algebra K L) (_ : IsScalarTower k E L) (_ : IsScalarTower k K L)
      (p : Fin n → Fin 3 → E),
      AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2) ∧
      IntermediateField.adjoin k (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤ ∧
      Algebra.IsGeometricallyIrreducible E L ∧
      IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤ ∧
      AlgebraicIndependent E (fun o : Option ι => algebraMap K L (o.elim s w)) ∧
      AlgebraicIndependent K
        (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)) ∧
      IntermediateField.adjoin K
        (Set.range fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)) = ⊤ ∧
      ∀ i, algebraMap K L (t i) * algebraMap E L (p i 0) =
        algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap K L s := by
  induction n generalizing ι with
  | zero =>
    refine ⟨k, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, Fin.elim0, ?_, ?_, inferInstance, ?_, ?_, ?_, ?_,
      fun i => i.elim0⟩
    · exact algebraicIndependent_empty_type
    · refine top_le_iff.mp fun z _ => ?_
      exact IntermediateField.algebraMap_mem _ z
    · simp
    · let f : Option ι → Option (Fin 0 ⊕ ι) := fun o => o.elim none fun j => some (Sum.inr j)
      have hf : Function.Injective f := by
        rintro (_ | _) (_ | _) <;> simp [f]
      convert hind.comp f hf using 1
      funext o
      rcases o with _ | _ <;> simp [f]
    · exact algebraicIndependent_empty_type
    · refine top_le_iff.mp fun z _ => ?_
      exact IntermediateField.algebraMap_mem _ z
  | succ n ih =>

    let w' : Option ι → K := fun o => o.elim (t (Fin.last n)) w
    let g : Option (Fin n ⊕ Option ι) → Option (Fin (n + 1) ⊕ ι) := fun o =>
      o.elim none (Sum.elim (fun i => some (Sum.inl i.castSucc))
        fun o' => o'.elim (some (Sum.inl (Fin.last n))) fun j => some (Sum.inr j))
    have hg : Function.Injective g := by
      rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp [g, Fin.castSucc_ne_last, Fin.castSucc_inj,
        (Fin.castSucc_ne_last _).symm]
    have hind' : AlgebraicIndependent k fun o : Option (Fin n ⊕ Option ι) =>
        o.elim s (Sum.elim (t ∘ Fin.castSucc) w') := by
      convert hind.comp g hg using 1
      funext o
      rcases o with _ | _ | _ | _ <;> simp [g, w']
    obtain ⟨E, L, _, _, _, _, _, _, _, _, p, hpind, hpgen, hL, hLgen, hsw, hparind, hpargen, hrel⟩ :=
      ih (t ∘ Fin.castSucc) w' hind'
    clear ih hind hind' hg

    let Ω := FractionRing (MvPolynomial (Fin 2) L)
    let x : Fin 2 → Ω := fun i => algebraMap (MvPolynomial (Fin 2) L) Ω (X i)
    have hxgen : IntermediateField.adjoin L (Set.range x) = ⊤ :=
      adjoin_range_algebraMap_X_eq_top L Ω
    have hx : AlgebraicIndependent L x := algebraicIndependent_algebraMap_X L Ω
    have hLfg : (⊤ : IntermediateField E L).FG := fg_top_of_adjoin_range_eq_top hfg hLgen
    have hcut : AlgebraicIndependent E fun o : Option (Option ι) =>
        o.elim (algebraMap K L s) fun o' => o'.elim (algebraMap K L (t (Fin.last n)))
          (algebraMap K L ∘ w) := by
      convert hsw using 1
      funext o
      rcases o with _ | _ | _ <;> simp [w']
    set ξ : Ω := algebraMap L Ω (algebraMap K L (t (Fin.last n))) * x 0 -
      algebraMap L Ω (algebraMap K L s) * x 1 with hξ
    let F := IntermediateField.adjoin E (Set.range x ∪ {ξ})
    have hFgi : Algebra.IsGeometricallyIrreducible F Ω :=
      isGeometricallyIrreducible_lineCut hLfg hxgen hx hcut
    have hFind := algebraicIndependent_adjoin_lineCut (Ω := Ω) hx hcut
    have hAI := algebraicIndependent_lineCut (Ω := Ω) hx hcut
    have hxF : ∀ i, x i ∈ F := fun i =>
      IntermediateField.subset_adjoin E _ (Set.mem_union_left _ ⟨i, rfl⟩)
    have hξF : ξ ∈ F := IntermediateField.subset_adjoin E _ (Set.mem_union_right _ rfl)
    have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq fun c => rfl
    let newp : Fin 3 → F := ![⟨x 0, hxF 0⟩, ⟨x 1, hxF 1⟩, ⟨ξ, hξF⟩]
    let p' : Fin (n + 1) → Fin 3 → F :=
      Fin.lastCases newp fun i j => algebraMap E F (p i j)
    have hcomp : algebraMap F Ω ∘ newp = ![x 0, x 1, ξ] := by
      funext j
      fin_cases j <;> rfl
    have hparfun :
        (fun q : Fin (n + 1) × Fin 2 => algebraMap F Ω (p' q.1 q.2.castSucc)) =
        (fun q : Fin (n + 1) × Fin 2 =>
          Fin.lastCases (motive := fun _ => Fin 2 → Ω) x
            (fun i j => algebraMap L Ω (algebraMap E L (p i j.castSucc))) q.1 q.2) := by
      funext ⟨i, j⟩
      induction i using Fin.lastCases with
      | last =>
        simp only [p', Fin.lastCases_last]
        fin_cases j <;> rfl
      | cast i =>
        simp only [p', Fin.lastCases_castSucc]
        change algebraMap F Ω (algebraMap E F (p i j.castSucc)) =
          algebraMap L Ω (algebraMap E L (p i j.castSucc))
        rw [← IsScalarTower.algebraMap_apply E F Ω,
          ← IsScalarTower.algebraMap_apply E L Ω]
    refine ⟨F, Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, this, inferInstance, p', ?_, ?_, hFgi, ?_, ?_, ?_, ?_, ?_⟩
    · have hold : AlgebraicIndependent k fun q : Fin n × Fin 3 => algebraMap E F (p q.1 q.2) :=
        hpind.map' (f := IsScalarTower.toAlgHom k E F) (algebraMap E F).injective
      have hnew : AlgebraicIndependent E newp := by
        refine AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom E F Ω) ?_
        rw [show (⇑(IsScalarTower.toAlgHom E F Ω) ∘ newp) = algebraMap F Ω ∘ newp from rfl, hcomp]
        exact algebraicIndependent_three_of_option hAI
      have hrange : Set.range (fun q : Fin n × Fin 3 => algebraMap E F (p q.1 q.2)) ⊆
          Set.range (algebraMap E F) := fun _ ⟨q, hq⟩ => ⟨p q.1 q.2, hq⟩
      have hkEF : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun c =>
        Subtype.ext (IsScalarTower.algebraMap_apply k E Ω c)
      have hsum := hold.sumElim_of_tower (S := E) hrange hnew
      have hfin := algebraicIndependent_lastCases hsum
      exact hfin
    · refine adjoin_range_eq_top_of_restrictScalars F _ ?_
      rw [← adjoin_range_comp_union_eq_restrictScalars hpgen, ← range_three x ξ, Set.range_comp]
      have hr := range_lastCases newp fun q : Fin n × Fin 3 => algebraMap E F (p q.1 q.2)
      rw [show (fun q : Fin (n + 1) × Fin 3 => p' q.1 q.2) = _ from rfl, hr, Set.image_union,
        ← Set.range_comp, ← Set.range_comp, hcomp]
      rfl
    · exact adjoin_range_algebraMap_eq_top_of_subset hxgen hLgen F
        (by rintro _ ⟨i, rfl⟩; exact hxF i)
    · convert hFind using 1
      funext o
      rcases o with _ | _ <;> simp [IsScalarTower.algebraMap_apply K L Ω]
    · rw [hparfun]
      exact algebraicIndependent_lastCases (hparind.sumElim_comp hx)
    · rw [hparfun, range_lastCases]
      change IntermediateField.adjoin K
        (Set.range (algebraMap L Ω ∘
          (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc))) ∪
          Set.range x) = ⊤
      rw [adjoin_range_comp_union_eq_restrictScalars hpargen,
        hxgen, IntermediateField.restrictScalars_top]
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [p', newp, Fin.lastCases_last]
        show _ * x 0 = ξ + x 1 * _
        rw [hξ, IsScalarTower.algebraMap_apply K L Ω, IsScalarTower.algebraMap_apply K L Ω s]
        ring
      | cast i =>
        have h := congrArg (algebraMap L Ω) (hrel i)
        simp only [p', Fin.lastCases_castSucc, map_mul, map_add, Function.comp_apply] at h ⊢
        rw [IsScalarTower.algebraMap_apply K L Ω, IsScalarTower.algebraMap_apply K L Ω s,
          ← IsScalarTower.algebraMap_apply E F Ω, ← IsScalarTower.algebraMap_apply E F Ω,
          ← IsScalarTower.algebraMap_apply E F Ω, IsScalarTower.algebraMap_apply E L Ω,
          IsScalarTower.algebraMap_apply E L Ω (p i 2),
          IsScalarTower.algebraMap_apply E L Ω (p i 1)]
        exact h

end Algebra

#print axioms Algebra.exists_isGeometricallyIrreducible_genericLine_with_pureTranscendence

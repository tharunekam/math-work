import W863AnalyticJetData

/-! Staged coordinate-permutation adapter for the countable graph atlas.
No native verdict yet. -/
namespace W863JetGraph

abbrev CoeffIndex (d m : ℕ) := Option (Fin d ⊕ Fin m)

def coeffEntry {d m : ℕ} (x : Coeff d m) : CoeffIndex d m → ℂ
  | none => x.1
  | some (Sum.inl i) => x.2.1 i
  | some (Sum.inr i) => x.2.2 i

def coeffTuple {d m : ℕ} (x : CoeffIndex d m → ℂ) : Coeff d m :=
  (x none, fun i => x (some (Sum.inl i)), fun i => x (some (Sum.inr i)))

theorem coeffEntry_tuple {d m : ℕ} (x : CoeffIndex d m → ℂ)
    (i : CoeffIndex d m) : coeffEntry (coeffTuple x) i = x i := by
  rcases i with _ | (i | i) <;> rfl

theorem coeffTuple_entry {d m : ℕ} (x : Coeff d m) :
    coeffTuple (coeffEntry x) = x := by
  rcases x with ⟨c, v, b⟩
  rfl

def permuteCoeff {d m : ℕ} (e : Equiv.Perm (CoeffIndex d m))
    (x : Coeff d m) : Coeff d m :=
  coeffTuple (fun i => coeffEntry x (e i))

theorem permuteCoeff_inverse {d m : ℕ} (e : Equiv.Perm (CoeffIndex d m))
    (x : Coeff d m) :
    permuteCoeff e.symm (permuteCoeff e x) = x := by
  unfold permuteCoeff
  have h : (fun i => coeffEntry (coeffTuple (fun j => coeffEntry x (e j)))
      (e.symm i)) = coeffEntry x := by
    funext i
    rw [coeffEntry_tuple, e.apply_symm_apply]
  rw [h, coeffTuple_entry]

theorem permuteCoeff_zero {d m : ℕ} (e : Equiv.Perm (CoeffIndex d m)) :
    permuteCoeff e (0 : Coeff d m) = 0 := by
  have h : ∀ i : CoeffIndex d m, coeffEntry (0 : Coeff d m) i = 0 := by
    intro i
    rcases i with _ | (i | i) <;> rfl
  unfold permuteCoeff coeffTuple
  simp only [h] <;> rfl

theorem differentiable_coeffEntry {d m : ℕ} (i : CoeffIndex d m) :
    Differentiable ℝ (fun x : Coeff d m => coeffEntry x i) := by
  rcases i with _ | (i | i)
  · exact differentiable_fst
  · exact (differentiable_apply i).comp (differentiable_fst.comp differentiable_snd)
  · exact (differentiable_apply i).comp (differentiable_snd.comp differentiable_snd)

theorem differentiable_permuteCoeff {d m : ℕ}
    (e : Equiv.Perm (CoeffIndex d m)) :
    Differentiable ℝ (permuteCoeff e) := by
  unfold permuteCoeff coeffTuple
  exact (differentiable_coeffEntry (e none)).prodMk
    ((differentiable_pi.mpr (fun i => differentiable_coeffEntry (e (some (Sum.inl i))))).prodMk
      (differentiable_pi.mpr (fun i => differentiable_coeffEntry (e (some (Sum.inr i))))))

/-- All chart-dependent permutations, including changes of the
homogeneous coordinate used to normalize the chart, are allowed.
There are no independently supplied coefficient transport hypotheses. -/
theorem exists_nonzero_permuted_analytic_jet_avoider {d m : ℕ}
    {ι : Type*} [Countable ι]
    (U : ι → Set (Fin d → ℂ))
    (f : ι → (Fin d → ℂ) → Fin m → ℂ)
    (p : ι → Equiv.Perm (CoeffIndex d m))
    (hU : ∀ a, IsOpen (U a))
    (ha : ∀ a z, z ∈ U a → ∀ i, AnalyticAt ℂ (fun x => f a x i) z)
    (hchart : ∃ a z, z ∈ U a) :
    ∃ y : Coeff d m, y ≠ 0 ∧ ∀ a z, z ∈ U a →
      ¬ SingularJet z (f a z)
        (fun l i => fderiv ℂ (fun x => f a x i) z (Pi.single l 1))
        (permuteCoeff (p a) y) := by
  exact exists_nonzero_analytic_jet_avoider U f
    (fun a => permuteCoeff (p a).symm) (fun a => permuteCoeff (p a))
    hU ha (fun a => differentiable_permuteCoeff (p a).symm)
    (fun a => permuteCoeff_inverse (p a))
    (fun a => permuteCoeff_zero (p a)) hchart

end W863JetGraph

import TrimHeavyFiber
import TrimCoordinateDensity
import SharedFrequencySections
import RegisteredDerivativeFamilies

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators
open Classical
variable {p n : ℕ} [Fact p.Prime]

/-- Pack a base point and an inserted shift into the selected orientation
of the same underlying tensor. -/
noncomputable def frequencyCoordinate (e : Equiv.Perm (Fin (n+1))) :
    ((Fin n → ZMod p) × ZMod p) ≃ (Fin (n+1) → ZMod p) :=
  (Equiv.prodComm _ _).trans ((Fin.consEquiv fun _ : Fin (n+1) => ZMod p).trans
    (Equiv.arrowCongr e.symm (Equiv.refl (ZMod p))))

theorem frequency_coordinate_apply (e : Equiv.Perm (Fin (n+1))) (t : Fin n → ZMod p) (h : ZMod p) :
    frequencyCoordinate e (t,h)=(Fin.cons h t) ∘ e := by
  funext j
  simp [frequencyCoordinate,Equiv.arrowCongr,Function.comp_def]

def FrequencyLines (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ)
    (e : Equiv.Perm (Fin (n+1))) (A : Finset (Fin (n+1) → ZMod p)) : Prop :=
  ∀ t : Fin n → ZMod p, IsAddFreimanHom 6
    (frequencyFiber (frequencyCoordinate e) A t : Set (ZMod p)) Set.univ
    (fun h => AddChar.zmodAddEquiv.symm (ξ (frequencyCoordinate e (t,h))))

theorem frequency_lines_subset {ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ}
    {e : Equiv.Perm (Fin (n+1))} {A B : Finset (Fin (n+1) → ZMod p)}
    (sub : B ⊆ A) (law : FrequencyLines ξ e A) : FrequencyLines ξ e B := by
  intro t
  exact IsAddFreimanHom.subset (frequencyFiber_subset _ sub t) (law t) (fun _ _ => Set.mem_univ _)

noncomputable def coordinateMass (α η : ℝ) : ℝ :=
  α/2 * ((min η (α/2))^1062/(3*2^290))

theorem coordinate_mass_pos {α η : ℝ} (ha : 0 < α) (he : 0 < η) : 0 < coordinateMass α η := by
  unfold coordinateMass
  have h : 0 < min η (α/2) := lt_min he (by positivity)
  positivity

/-- Starting from any retained dense domain of heavy frequencies, impose
the chosen directional Freiman-6 law on every fiber of a common subset. -/
theorem trim_tensor_coordinate (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ) (A : Finset (Fin (n+1) → ZMod p))
    (e : Equiv.Perm (Fin (n+1))) {α η : ℝ} (ha : 0 < α) (he : 0 < η)
    (mass : α*(Fintype.card (Fin (n+1) → ZMod p):ℝ) ≤ A.card)
    (heavy : ∀ w ∈ A, η ≤ Complex.normSq (fourierCoeff (fun x => (multiDerivative f w x:ℂ)) (ξ w))) :
    ∃ B ⊆ A, coordinateMass α η*(Fintype.card (Fin (n+1) → ZMod p):ℝ) ≤ B.card ∧
      FrequencyLines ξ e B := by
  classical
  let E := frequencyCoordinate (p:=p) e
  let b := min η (α/2)
  have bpos : 0 < b := lt_min he (by positivity)
  let β := b^1062/(3*(2:ℝ)^290)
  let P (t : Fin n → ZMod p) (D : Finset (ZMod p)) :=
    IsAddFreimanHom 6 (D : Set (ZMod p)) Set.univ (fun h => AddChar.zmodAddEquiv.symm (ξ (E (t,h))))
  apply trim_dense_coordinate E A P ha.le (show 0 ≤ β by dsimp [β]; positivity) mass
  · intro t
    simpa only [P,Finset.coe_empty] using
      (isAddFreimanHom_empty (n:=6) (B:=(Set.univ : Set (ZMod p)))
        (f:=fun h => AddChar.zmodAddEquiv.symm (ξ (E (t,h)))))
  · intro t occ
    let H := frequencyFiber E A t
    let g := multiDerivative f t
    have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hd : b ≤ density H := by
      rw [density_eq_card,ZMod.card]
      apply (le_div_iff₀ pp).mpr
      exact (mul_le_mul_of_nonneg_right (min_le_right η (α/2)) pp.le).trans
        (by simpa only [ZMod.card,H] using occ)
    have matchD (h : ZMod p) : multiDerivative f (E (t,h)) = derivative g h := by
      rw [show E (t,h)=(Fin.cons h t) ∘ e from frequency_coordinate_apply e t h,tensor_derivative_perm]
      exact funext (multiDerivative_cons_eq f t h)
    have coeff (h : ZMod p) (hh : h ∈ H) : b ≤ Complex.normSq
        (fourierCoeff (fun x => (derivative g h x:ℂ)) (ξ (E (t,h)))) := by
      have old := heavy (E (t,h)) (mem_filter.mp hh).2
      rw [matchD] at old
      exact (min_le_left η (α/2)).trans old
    obtain ⟨D,sub,law,size⟩ := trim_heavy_frequency_fiber g (derivative_bound f hf t) H
      (fun h => ξ (E (t,h))) b bpos hd coeff
    refine ⟨D,sub,law,?_⟩
    change β*(Fintype.card (ZMod p):ℝ) ≤ D.card
    rw [ZMod.card]
    have rewriteβ : β*(p:ℝ)=(b^1062*(p:ℝ))/(3*(2:ℝ)^290) := by dsimp [β]; ring
    rw [rewriteβ]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm (3*(2:ℝ)^290)] using size)

noncomputable def trimmedMass (η α : ℝ) : ℕ → ℝ
  | 0 => α
  | m+1 => coordinateMass (trimmedMass η α m) η

theorem trimmed_mass_pos {η α : ℝ} (he : 0 < η) (ha : 0 < α) (m : ℕ) :
    0 < trimmedMass η α m := by
  induction m with
  | zero => exact ha
  | succ m ih => exact coordinate_mass_pos ih he

/-- A single subset carries every directional law on the list, with no
loss in the coefficient threshold. The loss in density is iterated exactly
once for each requested orientation. -/
theorem trim_all_tensor_coordinates (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ) (A : Finset (Fin (n+1) → ZMod p))
    (axes : List (Equiv.Perm (Fin (n+1)))) {α η : ℝ} (ha : 0 < α) (he : 0 < η)
    (mass : α*(Fintype.card (Fin (n+1) → ZMod p):ℝ) ≤ A.card)
    (heavy : ∀ w ∈ A, η ≤ Complex.normSq (fourierCoeff (fun x => (multiDerivative f w x:ℂ)) (ξ w))) :
    ∃ B ⊆ A, trimmedMass η α axes.length*(Fintype.card (Fin (n+1) → ZMod p):ℝ) ≤ B.card ∧
      ∀ e ∈ axes, FrequencyLines ξ e B := by
  induction axes with
  | nil => exact ⟨A,Subset.rfl,mass,by simp⟩
  | cons e axes ih =>
    obtain ⟨C,inA,hC,laws⟩ := ih
    obtain ⟨B,inC,hB,last⟩ := trim_tensor_coordinate f hf ξ C e (trimmed_mass_pos he ha _) he
      hC (fun w hw => heavy w (inA hw))
    refine ⟨B,fun w hw => inA (inC hw),hB,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact last
    · exact frequency_lines_subset inC (laws i hi)

end E138Regularity.Higher

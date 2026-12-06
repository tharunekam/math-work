import DefectTransfer
import IsolatedCapacity

/-! A half of the Wagner core extends across an anticomplete apex.
The core selector is W160CoreCircle.core_half; the final rounding is W17's.
The graph and the crown orientation come from @AmfixXx's reduction of
@sanchan's Vega case. -/

namespace W160Apex

open W160CoreCircle W160DefectTransfer W160VegaRounding
open scoped BigOperators

private def extendedTriple (k i : C) : Finset V :=
  {R k, L i, L (i+1), L (i+2)}

set_option maxRecDepth 6000 in
private theorem independentTriple : ∀ k : C, k = 6 ∨ k = 7 → ∀ i : C,
    ∀ x ∈ extendedTriple k i, ∀ y ∈ extendedTriple k i, ¬adj x y := by
  decide +kernel

private theorem extendedTriple_sum (w : V → ℝ) (k i : C) :
    (∑ x ∈ extendedTriple k i, w x) =
      w (R k) + tripleMass (fun t => w (L t)) i := by
  have h : ∀ j : C, j ≠ j+1 ∧ j ≠ j+2 ∧ j+1 ≠ j+2 := by decide +kernel
  obtain ⟨h₁,h₂,h₃⟩ := h i
  simp [extendedTriple, tripleMass, L, R, h₁, h₂, h₃] <;> ring

private theorem neighborMass (f : C → ℝ) (i : C) :
    (∑ j : C, if coreRel i j then f j else 0) = tripleMass f (i+3) := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ, coreRel, adj, tripleMass, Fin.ext_iff] <;> ring <;> rfl

private theorem coreSymm : ∀ i j : C, coreRel i j → coreRel j i := by decide +kernel

private theorem scaledEnergy (λ₀ : ℝ) (f : C → ℝ) :
    W160RobustHalf.energy coreRel (fun i => λ₀ * f i) =
      λ₀^2 * W160RobustHalf.energy coreRel f := by
  simp only [W160RobustHalf.energy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

private theorem coreBase (w : C → ℝ) (b : ℝ) (hb : 0 < b)
    (mass : ∑ i, w i = b) (tr : ∀ i, tripleMass w i ≤ 2*b/5) :
    ∃ f : C → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ w i) ∧
      (∑ i, f i) = b/2 ∧ W160RobustHalf.energy coreRel f ≤ b^2/25 := by
  let v : C → ℝ := fun i => w i / b
  have hn : total v = 1 := by
    rw [← core_sum]
    change ∑ i, w i / b = 1
    rw [← Finset.sum_div, mass, div_self hb.ne']
  have ht (i : C) : tripleMass v i = tripleMass w i / b := by
    dsimp [tripleMass, v]; ring
  have hlow (i : C) : 0 ≤ bary v i := by
    unfold bary
    rw [ht]
    have hx : tripleMass w i / b ≤ 2/5 := (div_le_iff₀ hb).mpr (by linarith [tr i])
    linarith
  obtain ⟨t, lim, tm, te⟩ := core_half (bary v) 0 (le_refl _) hlow (total_bary v hn)
  let g : C → ℝ := fun i => t (L i)
  have hemb : embed g = t := by
    funext z
    cases z with
    | inl i => rfl
    | inr i => exact le_antisymm (lim (R i)).1 (lim (R i)).2
  have gm : (∑ i, g i) = 1/2 := by
    rw [← hemb] at tm
    simpa [Fintype.sum_sum_type, embed] using tm
  have ge : W160RobustHalf.energy coreRel g ≤ 1/25 := by
    rw [core_energy, hemb]
    simpa using te
  refine ⟨fun i => b * g i, ?_, ?_, ?_⟩
  · intro i
    have hi := (lim (L i)).2
    change g i ≤ cap (bary v) i / 10 at hi
    rw [cap_bary v hn] at hi
    change g i ≤ w i / b at hi
    exact ⟨mul_nonneg hb.le (lim _).1, by simpa [mul_comm] using (le_div_iff₀ hb).mp hi⟩
  · rw [← Finset.mul_sum, gm]; ring
  · rw [scaledEnergy]
    calc
      b^2 * W160RobustHalf.energy coreRel g ≤ b^2 * (1/25) := mul_le_mul_of_nonneg_left ge (sq_nonneg b)
      _ = _ := by ring

private def join (f : C → ℝ) (k : C) (a : ℝ) : V → ℝ
  | .inl i => f i
  | .inr i => if i = k then a else 0

private theorem joinEnergy (f : C → ℝ) (k : C) (hk : k = 6 ∨ k = 7) (a : ℝ) :
    energy (join f k a) = W160RobustHalf.energy coreRel f := by
  have noEdge : ∀ j : C, j = 6 ∨ j = 7 →
      (∀ i : C, ¬adj (L i) (R j) ∧ ¬adj (R j) (L i)) ∧ ¬adj (R j) (R j) := by
    decide +kernel
  obtain ⟨hn, hl⟩ := noEdge k hk
  have h₁ (i j : C) : (if adj (L i) (R j) then f i * (if j=k then a else 0) else 0) = 0 := by
    by_cases hj : j=k
    · subst j; simp [(hn i).1]
    · simp [hj]
  have h₂ (i j : C) : (if adj (R i) (L j) then (if i=k then a else 0) * f j else 0) = 0 := by
    by_cases hi : i=k
    · subst i; simp [(hn j).2]
    · simp [hi]
  have h₃ (i j : C) : (if adj (R i) (R j) then (if i=k then a else 0) *
      (if j=k then a else 0) else 0) = 0 := by
    by_cases hi : i=k <;> by_cases hj : j=k <;> simp [hi, hj, hl]
  simp only [energy, W160RobustHalf.energy, Fintype.sum_sum_type, join, h₁, h₂, h₃,
    Finset.sum_const_zero, add_zero, coreRel]

/-- The apex share is at least two fifths of the crown; the core has mass
greater than one half. The other crown coordinates can be arbitrary. -/
theorem sparse_of_apex (w : V → ℝ) (k : C) (hk : k=6 ∨ k=7)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2/5)
    (heavy : 1/2 < ∑ i : C, w (L i))
    (share : 2*(∑ i : C, w (R i)) ≤ 5*w (R k)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1 := by
  let a := w (R k)
  let b := ∑ i : C, w (L i)
  let d := (∑ i : C, w (R i)) - a
  have ha : 0 ≤ a := hw _
  have hb : 0 < b := by change 0 < ∑ i : C, w (L i); linarith
  have hd : 0 ≤ d := sub_nonneg.mpr (Finset.single_le_sum (f := fun i : C => w (R i))
    (fun i _ => hw _) (Finset.mem_univ k))
  have total : a+b+d=1 := by
    change w (R k) + (∑ i : C, w (L i)) + ((∑ i : C, w (R i)) - w (R k)) = 1
    rw [Fintype.sum_sum_type] at hn
    linarith only [hn]
  have bal : 2*d ≤ 3*a := by dsimp [a,d]; linarith only [share]
  have single : w (R k) < 2/5 := by
    have ind : ∀ x ∈ ({R k} : Finset V), ∀ y ∈ ({R k} : Finset V), ¬adj x y := by
      intro x hx y hy
      obtain rfl := Finset.mem_singleton.mp hx
      obtain rfl := Finset.mem_singleton.mp hy
      exact G.loopless.irrefl _
    simpa only [Finset.sum_singleton] using hind {R k} ind
  have htr (i : C) : tripleMass (fun j => w (L j)) i ≤ 2*b/5 := by
    have h := hind _ (independentTriple k hk i)
    rw [extendedTriple_sum] at h
    change a + _ < 2/5 at h
    linarith only [h,total,bal]
  obtain ⟨f, hf, fm, fe⟩ := coreBase (fun i => w (L i)) b hb rfl htr
  have rows (i : C) : (∑ j : C, if coreRel i j then w (L j) else 0) ≤ 2*b/5 := by
    rw [neighborMass]; exact htr _
  have room : 1/2 ≤ a+b := by change 1/2 < b at heavy; linarith
  have small : a ≤ 1/2 := by change a < 2/5 at single; linarith
  obtain ⟨g, hg, gm, ge⟩ := W160IsolatedCapacity.exists_prescribed_mass coreRel
    (fun {i j} h => coreSymm i j h) (fun i => w (L i)) f a b d ha hd total bal room small
    (fun i => hw _) rfl hf fm fe rows
  apply mask_of_half w (join g k a)
  · intro z
    cases z with
    | inl i => exact hg i
    | inr i =>
      by_cases h : i=k
      · subst i; exact ⟨by simpa [join] using ha, by simp [join, a]⟩
      · simpa [join, h] using hw (R i)
  · rw [Fintype.sum_sum_type]
    change (∑ i : C, g i) + (∑ i : C, if i=k then a else 0) = 1/2
    simp [gm] <;> ring
  · rw [joinEnergy g k hk a]
    linarith only [ge]

/-- The crown orientation in the registered H2 implies the apex share on
the complete support 54783, and hence also on its submask 22015. -/
theorem sparse_on_oriented_support (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2/5)
    (heavy : 1/2 < ∑ i : C, w (L i))
    (orient : w (R 0)+w (R 2)+w (R 4)+w (R 7) ≤ w (R 1)+w (R 3)+w (R 5)+w (R 6))
    (zero₁ : w (R 1)=0) (zero₃ : w (R 3)=0) (zero₅ : w (R 5)=0) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1 := by
  apply sparse_of_apex w 6 (Or.inl rfl) hw hn hind heavy
  rw [core_sum]
  unfold total
  simp only [zero₁, zero₃, zero₅] at orient ⊢
  linarith only [orient, hw (R 6)]

end W160Apex

#print axioms W160Apex.sparse_of_apex
#print axioms W160Apex.sparse_on_oriented_support

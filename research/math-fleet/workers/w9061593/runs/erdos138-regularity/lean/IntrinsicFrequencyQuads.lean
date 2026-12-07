import RegisteredMultifreiman

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open Classical
variable {p n : ℕ} [Fact p.Prime]

/-- The Freiman line in coordinate i holds the other n entries fixed in
their original positions, even when i=0. -/
theorem frequency_swap_coordinate_update (w : Fin (n+1) → ZMod p) (i : Fin (n+1)) (h : ZMod p) :
    let e := Equiv.swap 0 i
    frequencyCoordinate e (Fin.tail (w ∘ e.symm),h) = Function.update w i h := by
  classical
  intro e
  rw [frequency_coordinate_apply]
  funext j
  change Fin.cons h (Fin.tail (w ∘ e.symm)) (e j) = Function.update w i h j
  have val : Fin.cons h (Fin.tail (w ∘ e.symm)) (e j) = if e j=0 then h else w j := by
    generalize hj : e j = a
    cases a using Fin.cases with
    | zero => simp
    | succ a =>
      simp only [Fin.cons_succ,Fin.succ_ne_zero,if_false,Fin.tail,Function.comp_apply]
      rw [← hj,e.symm_apply_apply]
  rw [val]
  have pivot : e i=0 := by simp [e]
  by_cases hj : j=i
  · subst j
    simp [pivot]
  · have ne : e j ≠ 0 := fun he => hj (e.injective (he.trans pivot.symm))
    simp [ne,hj]

/-- A geometric version of all coordinate Freiman laws for the scalar
frequency map. Each input varies in exactly one coordinate of the same
tensor point. -/
def IntrinsicFrequencyQuads {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {m : ℕ} (A : (Fin m → G) → Prop) (φ : (Fin m → G) → H) : Prop :=
  ∀ (i : Fin m) (t : Fin m → G) (a b c d : G), a+b=c+d →
    A (Function.update t i a) → A (Function.update t i b) →
    A (Function.update t i c) → A (Function.update t i d) →
    φ (Function.update t i a)+φ (Function.update t i b) =
      φ (Function.update t i c)+φ (Function.update t i d)

theorem frequency_lines_intrinsic (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ)
    (B : Finset (Fin (n+1) → ZMod p)) (laws : ∀ i, FrequencyLines ξ (Equiv.swap 0 i) B) :
    IntrinsicFrequencyQuads (fun w => w∈B) (fun w => AddChar.zmodAddEquiv.symm (ξ w)) := by
  classical
  intro i t a b c d balance ha hb hc hd
  let e := Equiv.swap (0:Fin (n+1)) i
  let u := Fin.tail (t ∘ e.symm)
  have pos (h : ZMod p) : frequencyCoordinate e (u,h)=Function.update t i h :=
    frequency_swap_coordinate_update t i h
  have present (h : ZMod p) (mem : Function.update t i h∈B) :
      h ∈ frequencyFiber (frequencyCoordinate e) B u :=
    mem_filter.mpr ⟨mem_univ _,by rw [pos]; exact mem⟩
  have freiman := ((laws i) u).mono (by decide : 2≤6)
  have q := freiman.add_eq_add (present a ha) (present b hb) (present c hc) (present d hd) balance
  simpa only [pos] using q

end E138Regularity.Higher

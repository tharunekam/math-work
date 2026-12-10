import Mathlib

/-!
# First-appearance normalization for finite strip traces

Each side can rename its unused vertices independently. Once a color has
seen k labels, the next label on that side is an old label or precisely k.
The statement allows the same vertex to reappear anywhere in the trace.
Session sess-20261210-0059-a615.
-/
namespace Cage70.Strip
open Finset

variable {n m : ℕ}

def FirstUse (keep : Fin n → Prop) (w : Fin n → Fin m) : Prop :=
  ∀ i, keep i → ∀ y, y < w i → ∃ j, j < i ∧ keep j ∧ w j = y

theorem rank_exists (keep : Fin n → Prop) (w : Fin n → Fin m) :
    ∃ p : Equiv.Perm (Fin m), FirstUse keep (fun i => p (w i)) := by
  classical
  suffices ∀ k : ℕ, ∃ p : Equiv.Perm (Fin m), ∀ i : Fin n, i.val < k → keep i →
      ∀ y, y < p (w i) → ∃ j, j < i ∧ keep j ∧ p (w j) = y by
    obtain ⟨p,hp⟩ := this n
    exact ⟨p,fun i => hp i i.isLt⟩
  intro k
  induction k with
  | zero => exact ⟨Equiv.refl _,fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih
    by_cases hk : k < n
    · let i : Fin n := ⟨k,hk⟩
      by_cases usable : keep i
      · by_cases seen : ∃ j, j < i ∧ keep j ∧ p (w j) = p (w i)
        · obtain ⟨j,ltj,kj,ej⟩ := seen
          refine ⟨p,?_⟩
          intro x hx kx y hy
          by_cases lt : x.val < k
          · exact hp x lt kx y hy
          · have xi : x = i := Fin.ext (by dsimp [i]; omega)
            subst x
            rw [← ej] at hy
            obtain ⟨t,lt',kt,et⟩ := hp j (show j.val < k from ltj) kj y hy
            exact ⟨t,lt_trans lt' ltj,kt,et⟩
        · let U := univ.filter fun z : Fin m => ¬ ∃ j, j < i ∧ keep j ∧ p (w j) = z
          have mem : p (w i) ∈ U := mem_filter.mpr ⟨mem_univ _,seen⟩
          let z := U.min' ⟨_,mem⟩
          have mz : z ∈ U := min'_mem _ _
          let q := p.trans (Equiv.swap (p (w i)) z)
          have fix (j : Fin n) (ltj : j < i) (kj : keep j) : q (w j) = p (w j) := by
            have a : p (w j) ≠ p (w i) := fun e => seen ⟨j,ltj,kj,e⟩
            have b : p (w j) ≠ z := fun e => (mem_filter.mp mz).2 ⟨j,ltj,kj,e⟩
            exact Equiv.swap_apply_of_ne_of_ne a b
          refine ⟨q,?_⟩
          intro x hx kx y hy
          by_cases lt : x.val < k
          · have xi : x < i := lt
            rw [fix x xi kx] at hy
            obtain ⟨j,lj,kj,ej⟩ := hp x lt kx y hy
            exact ⟨j,lj,kj,(fix j (lt_trans lj xi) kj).trans ej⟩
          · have xi : x = i := Fin.ext (by dsimp [i]; omega)
            subst x
            have qi : q (w i) = z := Equiv.swap_apply_left _ _
            rw [qi] at hy
            have exists_y : ∃ j, j < i ∧ keep j ∧ p (w j) = y := by
              by_contra miss
              have my : y ∈ U := mem_filter.mpr ⟨mem_univ _,miss⟩
              exact (not_le.mpr hy) (min'_le _ _ my)
            obtain ⟨j,lj,kj,ej⟩ := exists_y
            exact ⟨j,lj,kj,(fix j lj kj).trans ej⟩
      · refine ⟨p,?_⟩
        intro x hx kx
        have ne : x ≠ i := fun e => usable (e ▸ kx)
        have lt : x.val < k := by
          by_contra bad
          exact ne (Fin.ext (by dsimp [i]; omega))
        exact hp x lt kx
    · exact ⟨p,fun x _ => hp x (by omega)⟩

theorem color_normalization (color : Fin n → Bool) (w : Fin n → Fin m) :
    ∃ p : Bool → Equiv.Perm (Fin m), ∀ i y, y < p (color i) (w i) →
      ∃ j, j < i ∧ color j = color i ∧ p (color j) (w j) = y := by
  choose p hp using fun c : Bool => rank_exists (fun i => color i = c) w
  refine ⟨p,?_⟩
  intro i y hy
  obtain ⟨j,lj,eq,e⟩ := hp (color i) i rfl y hy
  exact ⟨j,lj,eq,by rw [eq]; exact e⟩

theorem fresh_eq {keep : Fin n → Prop} {w : Fin n → Fin m} (h : FirstUse keep w)
    {i : Fin n} (hi : keep i) (fresh : ∀ j, j < i → keep j → w j ≠ w i)
    (S : Finset (Fin m)) (seen : ∀ y, y ∈ S ↔ ∃ j, j < i ∧ keep j ∧ w j = y) :
    (w i).val = S.card := by
  have e : S = Iio (w i) := by
    ext y
    rw [mem_Iio, seen]
    refine ⟨?_,h i hi y⟩
    rintro ⟨j,lj,kj,rfl⟩
    by_contra bad
    have lt : w i < w j := lt_of_le_of_ne (le_of_not_gt bad) (fresh j lj kj).symm
    obtain ⟨t,lt',kt,et⟩ := h j kj _ lt
    exact fresh t (lt_trans lt' lj) kt et
  rw [e, Fin.card_Iio]

end Cage70.Strip
#print axioms Cage70.Strip.color_normalization
#print axioms Cage70.Strip.fresh_eq

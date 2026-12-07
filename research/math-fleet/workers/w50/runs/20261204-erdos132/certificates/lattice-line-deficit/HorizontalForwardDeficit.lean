import Mathlib

namespace Erdos132.HorizontalForwardDeficit

open scoped BigOperators Classical

def capacity (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => capacity P h + min P h

theorem small (P h : ℕ) (le : h≤P) : 2*capacity P h+h=h*h := by
  induction h with
  | zero => simp [capacity]
  | succ h ih =>
    have old := ih (by omega)
    rw [capacity,Nat.min_eq_right (by omega : h≤P)]
    nlinarith

theorem large (P h : ℕ) (le : P≤h) :
    2*capacity P h+P*(P+1)=2*P*h := by
  induction h with
  | zero =>
    have z : P=0 := by omega
    simp [z,capacity]
  | succ h ih =>
    by_cases previous : P≤h
    · have prev := ih previous
      rw [capacity,Nat.min_eq_left previous]
      nlinarith
    · have eq : P=h+1 := by omega
      subst P
      have diag := small (h+1) (h+1) (Nat.le_refl _)
      nlinarith

theorem deficit (P h : ℕ) :
    2*capacity P h+P*min P h≤2*(P*h) := by
  by_cases few : h≤P
  · rw [Nat.min_eq_right few]
    have left := small P h few
    have times := Nat.mul_le_mul_right h few
    nlinarith
  · have hP : P≤h := by omega
    rw [Nat.min_eq_left hP]
    have right := large P h hP
    nlinarith

theorem series (P h : ℕ) : (∑ i : Fin h, min P i.val) = capacity P h := by
  induction h with
  | zero => simp [capacity]
  | succ h ih =>
    rw [Fin.sum_univ_castSucc]
    simpa only [Fin.val_castSucc,Fin.val_last,capacity,ih]

/-- The upper bound only uses ordering and distinctness of the actual sites.
No bound on their separation or the size of the allowed gaps is needed here. -/
theorem finite_row (h : ℕ) (x : Fin h → ℝ) (separated : Function.Injective x)
    (P : Finset ℝ) :
    ((Finset.univ : Finset (Fin h × Fin h)).filter fun e =>
      e.1<e.2 ∧ x e.2-x e.1∈P).card ≤ capacity P.card h := by
  classical
  let E := (Finset.univ : Finset (Fin h × Fin h)).filter fun e =>
    e.1<e.2 ∧ x e.2-x e.1∈P
  have maps : Set.MapsTo Prod.snd (↑E : Set (Fin h × Fin h)) (↑(Finset.univ : Finset (Fin h)) : Set (Fin h)) :=
    fun _ _ => Finset.mem_univ _
  calc
    E.card = ∑ b : Fin h, (E.filter fun e => e.2=b).card :=
      Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ b : Fin h, min P.card b.val := by
      apply Finset.sum_le_sum
      intro b _
      let B := E.filter fun e => e.2=b
      have facts (e : Fin h × Fin h) (he : e∈B) :
          e.2=b ∧ e.1<b ∧ x b-x e.1∈P := by
        obtain ⟨ee,hb⟩ := Finset.mem_filter.mp he
        have hit := (Finset.mem_filter.mp ee).2
        exact ⟨hb,hb ▸ hit⟩
      apply le_min
      · apply Finset.card_le_card_of_injOn (fun e : Fin h × Fin h => x b-x e.1)
        · intro e he
          exact (facts e he).2.2
        · intro e he f hf eq
          have realEq : x e.1=x f.1 := by dsimp at eq;linarith
          exact Prod.ext (separated realEq) ((facts e he).1.trans (facts f hf).1.symm)
      · calc
          B.card ≤ (Finset.range b.val).card := by
            apply Finset.card_le_card_of_injOn (fun e : Fin h × Fin h => e.1.val)
            · intro e he
              exact Finset.mem_range.mpr (facts e he).2.1
            · intro e he f hf eq
              exact Prod.ext (Fin.ext eq) ((facts e he).1.trans (facts f hf).1.symm)
          _ = b.val := Finset.card_range _
    _ = _ := series P.card h

theorem physical_deficit (h : ℕ) (x : Fin h → ℝ) (separated : Function.Injective x)
    (P : Finset ℝ) :
    2*((Finset.univ : Finset (Fin h × Fin h)).filter fun e =>
      e.1<e.2 ∧ x e.2-x e.1∈P).card + P.card*min P.card h ≤ 2*(P.card*h) := by
  have count := finite_row h x separated P
  have bound := deficit P.card h
  omega

#print axioms small
#print axioms large
#print axioms deficit
#print axioms series
#print axioms finite_row
#print axioms physical_deficit

end Erdos132.HorizontalForwardDeficit
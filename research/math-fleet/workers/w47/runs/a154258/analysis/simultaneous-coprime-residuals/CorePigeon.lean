module

prelude
public import Init.Data.Fin.Basic
public import Init.Omega
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

private def squash (p x : Nat) : Nat := if x<p then x else x-1

private theorem squash_bound {p x m : Nat} (hp : p<m+1) (hx : x<m+1) (ne : x≠p) :
    squash p x < m := by
  rcases Classical.em (x<p) with h|h
  · rw [squash, if_pos h]
    omega
  · rw [squash, if_neg h]
    omega

private theorem squash_injective {p x y : Nat} (nx : x≠p) (ny : y≠p)
    (eq : squash p x = squash p y) : x = y := by
  unfold squash at eq
  rcases Classical.em (x<p) with hx|hx <;> rcases Classical.em (y<p) with hy|hy <;>
    simp [hx,hy] at eq <;> omega

private theorem width (k m : Nat) (f : Nat → Nat) (inRange : ∀ i, i<k → f i<m)
    (inj : ∀ i, i<k → ∀ j, j<k → f i = f j → i=j) : k≤m := by
  induction k generalizing m f with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have bound := inRange k (Nat.lt_succ_self _)
    cases m with
    | zero => omega
    | succ m =>
      have apart (i : Nat) (hi : i<k) : f i≠f k := by
        intro e
        have same := inj i (by omega) k (by omega) e
        omega
      let g (i : Nat) := squash (f k) (f i)
      have small (i : Nat) (hi : i<k) : g i<m :=
        squash_bound bound (inRange i (by omega)) (apart i hi)
      have different (i : Nat) (hi : i<k) (j : Nat) (hj : j<k) (eq : g i = g j) : i=j :=
        inj i (by omega) j (by omega) (squash_injective (apart i hi) (apart j hj) eq)
      exact Nat.succ_le_succ (ih m g small different)

theorem fin_width {k m : Nat} (f : Fin k → Fin m)
    (inj : ∀ i j, f i = f j → i=j) : k ≤ m := by
  let g (i : Nat) := if h : i<k then (f ⟨i,h⟩).val else 0
  apply width k m g
  · intro i hi
    simpa only [g, dif_pos hi] using (f ⟨i,hi⟩).isLt
  · intro i hi j hj e
    simp only [g, dif_pos hi, dif_pos hj] at e
    exact congrArg Fin.val (inj ⟨i,hi⟩ ⟨j,hj⟩ (Fin.eq_of_val_eq e))

#print axioms fin_width
end A154258.ResidueCertificate.Core

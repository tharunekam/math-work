import W854IntervalBudget
import Mathlib.Logic.Function.Iterate

namespace W854.OriginalCover

private theorem gain {x y : ℕ} (hx : 0 < x) (xy : x ≤ y) (twice : y ≤ x+x) :
    Nat.primeCounting y ≤ Nat.primeCounting x + y/(x+1).log2 := by
  let e := (x+1).log2
  have he : 0 < e := by
    change 1 ≤ (x+1).log2
    exact (Nat.le_log2 (by omega : x+1 ≠ 0)).mpr (by omega)
  have exp : 2^e ≤ x+1 := Nat.log2_self_le (by omega)
  have budget := interval_rank_budget (e := e) xy twice exp
  have bound : Nat.primeCounting y - Nat.primeCounting x ≤ y/e :=
    (Nat.le_div_iff_mul_le he).mpr (by rwa [Nat.mul_comm])
  dsimp [e] at bound
  omega

def amplify (p : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => p
  | i+1 => let a := amplify p i
           (a.1+a.1,a.2+(a.1+a.1)/(a.1+1).log2)

private theorem amplify_sound (p : ℕ × ℕ) (positive : 0 < p.1)
    (initial : Nat.primeCounting p.1 ≤ p.2) (i : ℕ) :
    0 < (amplify p i).1 ∧ Nat.primeCounting (amplify p i).1 ≤ (amplify p i).2 := by
  induction i with
  | zero => exact ⟨positive,initial⟩
  | succ i ih =>
    let a := amplify p i
    change 0 < a.1+a.1 ∧ Nat.primeCounting (a.1+a.1) ≤ a.2+(a.1+a.1)/(a.1+1).log2
    change 0 < a.1 ∧ Nat.primeCounting a.1 ≤ a.2 at ih
    refine ⟨by omega, ?_⟩
    exact (gain ih.1 (Nat.le_add_right _ _) (le_refl _)).trans (Nat.add_le_add_right ih.2 _)

def capFrom (p : ℕ × ℕ) (steps y : ℕ) : ℕ :=
  let a := amplify p steps
  if y ≤ a.1 then a.2 else a.2+y/(a.1+1).log2

theorem capFrom_sound (seed : ℕ × ℕ) (steps y : ℕ) (positive : 0 < seed.1)
    (stored : Nat.primeCounting seed.1 ≤ seed.2)
    (within : y ≤ (amplify seed steps).1 + (amplify seed steps).1) :
    Nat.primeCounting y ≤ capFrom seed steps y := by
  obtain ⟨pos,upper⟩ := amplify_sound seed positive stored steps
  unfold capFrom
  dsimp only
  split
  · rename_i before
    exact (Nat.monotone_primeCounting before).trans upper
  · rename_i after
    exact (gain pos (by omega) within).trans (Nat.add_le_add_right upper _)

def backward15 (m : ℕ) : ℕ := min m (Nat.primeCounting (15*(m+1322164)-20868473))

private theorem backward15_mono : Monotone backward15 := by
  intro a b h
  exact min_le_min h (Nat.monotone_primeCounting
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left 15 (Nat.add_le_add_right h 1322164)) 20868473))

theorem move_from_cap {a b x rank steps : ℕ} (source : Nat.primeCounting x = rank) (hx : 0 < x)
    (within : 15*(a+1322164)-20868473 ≤ (amplify (x,rank) steps).1+(amplify (x,rank) steps).1)
    (checked : capFrom (x,rank) steps (15*(a+1322164)-20868473) ≤ b) :
    backward15 a ≤ b :=
  (min_le_right _ _).trans ((capFrom_sound (x,rank) steps _ hx source.le within).trans checked)

theorem add_move {n a b : ℕ} (previous : (backward15^[n]) 1748116320731 ≤ a)
    (single : backward15 a ≤ b) : (backward15^[n+1]) 1748116320731 ≤ b := by
  rw [Function.iterate_succ_apply']
  exact (backward15_mono previous).trans single

theorem pad_zero {n : ℕ} (near : (backward15^[n]) 1748116320731 ≤ 0) (len : n ≤ 850) :
    (backward15^[850]) 1748116320731 ≤ 0 := by
  have fixed : ∀ j : ℕ, (backward15^[j]) 0 = 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih]; rfl
  rw [show 850 = (850-n)+n by omega,Function.iterate_add_apply,show (backward15^[n]) 1748116320731 = 0 by omega, fixed]

end W854.OriginalCover

#print axioms W854.OriginalCover.capFrom_sound
#print axioms W854.OriginalCover.pad_zero

prelude
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Range
import Init.Data.Nat.Lemmas
import Init.Omega
import Init.Tactics

/-! Reconstruct short paths from their initial and terminal vertices.
Only the lower bound on the multipliers is needed for the four endpoints. -/
namespace PrimePathEndpointWords

def terminal (p : Nat) : List Nat → Nat
  | [] => p
  | m :: ms => terminal (m*p-1) ms

def admissible (ms : List Nat) : Prop := ∀ m ∈ ms, 2 ≤ m

private theorem strict_growth {p m : Nat} (hp : 1 < p) (hm : 2 ≤ m) : p < m*p-1 := by
  have scaled := Nat.mul_le_mul_right p hm
  omega

private theorem tail_admissible {m : Nat} {w : List Nat} (a : admissible (m::w)) :
    admissible w := fun x hx => a x (List.Mem.tail _ hx)

private theorem lower (w : List Nat) {p : Nat} (hp : 1 < p) (a : admissible w) :
    p + w.length ≤ terminal p w := by
  induction w generalizing p with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    have step := strict_growth hp (a m (List.Mem.head _))
    have bound := ih (Nat.lt_trans hp step) (tail_admissible a)
    change p + (ms.length + 1) ≤ terminal (m*p-1) ms
    omega

private def words : Nat → Nat → Nat → List (List Nat)
  | 0, p, v => if p = v then [[]] else []
  | f+1, p, v =>
    if p = v then [[]] else
      ((List.range (v+2)).filter (fun m => decide (2 ≤ m ∧ m*p-1 ≤ v))).flatMap
        (fun m => (words f (m*p-1) v).map (fun tail => m :: tail))

private theorem in_words (fuel : Nat) (w : List Nat) {p : Nat} (hp : 1 < p)
    (a : admissible w) (room : w.length ≤ fuel) : w ∈ words fuel p (terminal p w) := by
  induction fuel generalizing w p with
  | zero =>
    have z : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    simp [terminal, words]
  | succ f ih =>
    cases w with
    | nil => simp [terminal, words]
    | cons m ms =>
      let v := terminal (m*p-1) ms
      have hm := a m (List.Mem.head _)
      have step := strict_growth hp hm
      have hs := Nat.lt_trans hp step
      have tail := tail_admissible a
      have bound := lower ms hs tail
      have next_le : m*p-1 ≤ v := by dsimp [v]; omega
      have ne : p ≠ v := by omega
      have small := Nat.le_mul_of_pos_right m (Nat.lt_trans (by decide) hp)
      have permitted : 2 ≤ m ∧ m*p-1 ≤ v := ⟨hm, next_le⟩
      have member : m ∈ (List.range (v+2)).filter
          (fun x => decide (2 ≤ x ∧ x*p-1 ≤ v)) := by
        exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true permitted⟩
      change m :: ms ∈ words (f+1) p v
      rw [words, if_neg ne]
      exact List.mem_flatMap.mpr ⟨m, member,
        List.mem_map.mpr ⟨ms, ih ms hs tail (by simpa using room), rfl⟩⟩

private theorem unique_word (w : List Nat) {p v : Nat} {unique : List Nat}
    (hp : 1 < p) (a : admissible w) (hv : terminal p w = v)
    (table : words (v-p) p v = [unique]) : w = unique := by
  have len := lower w hp a
  have hit := in_words (v-p) w hp a (by omega)
  rw [hv, table] at hit
  simpa using hit

theorem to_three {w : List Nat} (a : admissible w) (h : terminal 3 w = 3) : w = [] :=
  unique_word w (by decide) a h (by decide +kernel)

theorem to_eleven {w : List Nat} (a : admissible w) (h : terminal 3 w = 11) : w = [4] :=
  unique_word w (by decide) a h (by decide +kernel)

theorem to_fortythree {w : List Nat} (a : admissible w) (h : terminal 3 w = 43) : w = [4,4] :=
  unique_word w (by decide) a h (by decide +kernel)

theorem to_thirteen {w : List Nat} (a : admissible w) (h : terminal 7 w = 13) : w = [2] :=
  unique_word w (by decide) a h (by decide +kernel)

end PrimePathEndpointWords

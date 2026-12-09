import OddClosedWalk

namespace Erdos132.OddClosedWalk
open Erdos132.CircleChordProgressions renaming sq → chordNormSq, sq_pos → chordNormSq_pos
open Erdos132.PuncturedWalk (displacement)

/-- A finite closed odd cycle can be supplied by its sites and its first
three squared chord lengths, without any assumption about its center. -/
theorem from_positions (P : Nat → ℂ) {t : Nat} (ht : 1≤t) {L H J : ℝ}
    (different : P 1≠P 0) (closed : P (2*t+1)=P 0)
    (first : ∀ i, i≤2*t → chordNormSq (P (i+1)-P i)=L)
    (second : ∀ i, i+1≤2*t → chordNormSq (P (i+2)-P i)=H)
    (third : ∀ i, i+2≤2*t → chordNormSq (P (i+3)-P i)=J) :
    ∃ C W q : ℂ, W≠0 ∧ q^(2*t+1)=1 ∧ q≠1 ∧
      ∀ i, i≤2*t+1 → P i=C+W*q^i := by
  let u (i : Nat) := P (i+1)-P i
  have displacement_eq (i : Nat) : displacement u i=P i-P 0 := by
    induction i with
    | zero => simp [displacement]
    | succ i ih => rw [displacement,ih]; dsimp [u]; ring
  have closed' : displacement u (2*t+1)=0 := by rw [displacement_eq,closed,sub_self]
  have pos : 0<L := by
    rw [← first 0 (by omega)]
    exact chordNormSq_pos (sub_ne_zero.mpr different)
  have second' (i : Nat) (bound : i+1≤2*t) : chordNormSq (u i+u (i+1))=H := by
    have cancel : u i+u (i+1)=P (i+2)-P i := by dsimp [u]; ring
    rw [cancel]
    exact second i bound
  have third' (i : Nat) (bound : i+2≤2*t) : chordNormSq (u i+u (i+1)+u (i+2))=J := by
    have cancel : u i+u (i+1)+u (i+2)=P (i+3)-P i := by dsimp [u]; ring
    rw [cancel]
    exact third i bound
  obtain ⟨W,q,hW,hq,ne,shape⟩ := orbit ht pos first second' third' closed'
  refine ⟨P 0-W,W,q,hW,hq,ne,?_⟩
  intro i hi
  have e := shape i hi
  rw [displacement_eq] at e
  linear_combination e

end Erdos132.OddClosedWalk
#print axioms Erdos132.OddClosedWalk.from_positions

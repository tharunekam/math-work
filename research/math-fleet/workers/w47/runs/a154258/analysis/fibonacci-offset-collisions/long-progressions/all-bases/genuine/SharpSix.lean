import GenuineProgression
import Mathlib.Data.Fintype.Card

set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace A154258.GenuineProgression
open A154258.SeparatedProgressions A154258.ShiftDifference

def Cover (s t : ℕ) : Prop := s=5 ∨ s=14 ∨ s=23 ∨ t=5 ∨ t=10 ∨ t=8
instance (s t : ℕ) : Decidable (Cover s t) := by unfold Cover; infer_instance

theorem six_vertices {p s t : ℕ} (pr : p.Prime) (odd : Odd p) (el : Eligible s t)
    (eq : p+shift s t=2294165) : Cover s t := by
  have bounds := edge_bounds (by decide : 2294165≤11545774) eq
  have table : ∀ i : Fin 36, ∀ j : Fin 19, let q:=2294165-value i.val j.val
      Good 2294165 q i.val j.val → Cover i.val j.val := by decide +kernel
  obtain ⟨si,ti,par⟩ := el
  have e : p+value s t=2294165 := by simpa only [value,shift,Nat.fastFib_eq] using eq
  have g : Good 2294165 p s t := ⟨(prime_test (by omega)).mpr pr,Nat.odd_iff.mp odd,
      by omega,by omega,by simpa only [Nat.fastFib_eq] using par.imp Nat.odd_iff.mp Nat.odd_iff.mp,e⟩
  have tt := table ⟨s,bounds.1⟩ ⟨t,bounds.2⟩
  change Good 2294165 (2294165-value s t) s t → Cover s t at tt
  rw [show 2294165-value s t=p by omega] at tt
  exact tt g

private def color (s t : ℕ) : Fin 6 :=
  if s=5 then 0 else if s=14 then 1 else if s=23 then 2 else
  if t=5 then 3 else if t=10 then 4 else 5

private theorem same_coordinate {s t v w : ℕ} (a : Cover s t) (b : Cover v w)
    (eq : color s t=color v w) : s=v ∨ t=w := by
  have val := congrArg Fin.val eq
  unfold color at val
  unfold Cover at a b
  split_ifs at val <;> simp_all <;> omega

theorem no_seven (p s t : Fin 7 → ℕ) (si : Function.Injective s) (ti : Function.Injective t)
    (pr : ∀ k, (p k).Prime) (odd : ∀ k, Odd (p k)) (elig : ∀ k, Eligible (s k) (t k))
    (eq : ∀ k, p k+shift (s k) (t k)=2294165) : False := by
  let f : Fin 7 → Fin 6 := fun k => color (s k) (t k)
  have ok (k) := six_vertices (pr k) (odd k) (elig k) (eq k)
  have inj : Function.Injective f := by
    intro i j e
    rcases same_coordinate (ok i) (ok j) e with h|h
    · exact si h
    · exact ti h
  have impossible := Fintype.card_le_of_injective f inj
  simpa using impossible

#print axioms six_vertices
#print axioms no_seven
end A154258.GenuineProgression

import FiveSeparation

set_option autoImplicit false

namespace A154258.Five

open Nat

def Offset (n : ℕ) : Prop := n=0 ∨ ∃ i : ℕ, n=fib i

private theorem excluded_offsets {n : ℕ} (hn : n≤13) (offset : Offset n) :
    n≠4 ∧ n≠6 ∧ n≠7 ∧ n≠9 := by
  rcases offset with rfl | ⟨i,rfl⟩
  · decide
  · have hi : i≤7 := by
      by_contra! bad
      have hm := Nat.fib_mono (show 8≤i by omega)
      change 21≤fib i at hm
      omega
    interval_cases i <;> decide

theorem no_five_offsets (y : ℕ) (h : ∀ i, i<5 → Offset (y+i)) : False := by
  obtain ⟨s,hs⟩ : ∃ s, y+3=fib s := by
    rcases h 3 (by decide) with z | p
    · omega
    · exact p
  obtain ⟨t,ht⟩ : ∃ t, y+4=fib t := by
    rcases h 4 (by decide) with z | p
    · omega
    · exact p
  have cap := near_ordinary_upper (i:=s) (j:=t) (by omega) (by omega)
  obtain ⟨i,hi,missing⟩ : ∃ i : ℕ, i<5 ∧
      (y+i=4 ∨ y+i=6 ∨ y+i=7 ∨ y+i=9) := by
    by_cases h4 : y≤4
    · exact ⟨4-y,by omega,Or.inl (by omega)⟩
    by_cases h6 : y≤6
    · exact ⟨6-y,by omega,Or.inr (Or.inl (by omega))⟩
    by_cases h7 : y=7
    · exact ⟨0,by decide,Or.inr (Or.inr (Or.inl (by omega)))⟩
    · exact ⟨9-y,by omega,Or.inr (Or.inr (Or.inr (by omega)))⟩
  have not_hit := excluded_offsets (show y+i≤13 by omega) (h i hi)
  omega

theorem no_five_near_square (x j H : ℕ) (hH : H=fib (j+9)^2)
    (hi : x≤H+13) (lo : H≤x+4) (all : ∀ i, i<5 → Shift (x+i)) : False := by
  have local_shape (i : ℕ) (h : i<5) :
      x+i=H ∨ ∃ s : ℕ, x+i=H+fib s :=
    around_square j hH (by omega) (by omega) (all i h)
  have hx : H≤x := by
    rcases local_shape 0 (by decide) with e | ⟨s,e⟩ <;> omega
  apply no_five_offsets (x-H)
  intro i h
  rcases local_shape i h with e | ⟨s,e⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨s,by omega⟩

#print axioms no_five_offsets
#print axioms no_five_near_square

end A154258.Five

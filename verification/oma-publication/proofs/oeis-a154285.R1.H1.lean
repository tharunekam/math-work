import OMAReductions.R_oeis_a154285_R1

namespace A154285Finite

open OMA.S_oeis_a154285 (lucas)

private abbrev Represents (n : ℕ) (s t : Fin 6) : Prop :=
  let u := lucas s.val
  let v := lucas t.val
  let p := n - u - v
  (Odd u ∨ Odd v) ∧ Odd p ∧ p.Prime ∧ p + u + v = n

set_option maxRecDepth 8192 in
/-- Two of the first six Lucas numbers suffice throughout this interval. -/
private theorem covers : ∀ j : Fin 296, ∃ s t : Fin 6, Represents (j.val + 5) s t := by
  decide +kernel

end A154285Finite

theorem OMA.solution : OMA.R_oeis_a154285_R1.H1 := by
  intro n hn300 hn5
  let j : Fin 296 := ⟨n - 5, by omega⟩
  have hj : j.val + 5 = n := by dsimp [j]; omega
  have h := A154285Finite.covers j
  rw [hj] at h
  obtain ⟨s, t, hLucas, hOdd, hPrime, hSum⟩ := h
  exact ⟨n - OMA.S_oeis_a154285.lucas s.val - OMA.S_oeis_a154285.lucas t.val,
    s.val, t.val, hPrime, hOdd, hLucas, hSum⟩

import FormalConjectures.ErdosProblems.«687»

namespace Fleet687.Exact59

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private def witnessResidue : ℕ → ℕ
  | 2 => 1
  | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 => 2
  | 29 => 18
  | 31 => 4
  | 37 => 34
  | 41 => 6
  | 43 => 10
  | 47 => 17
  | 53 => 7
  | 59 => 25
  | _ => 0

theorem cover_117 : Green46.IsCoveredByResidues 59 117 := by
  have table : ∀ m : Fin 118, 1 ≤ m.val → ∃ p : Fin 60,
      p.val.Prime ∧ m.val % p.val = witnessResidue p.val % p.val := by decide +kernel
  refine ⟨witnessResidue, fun m hm => ?_⟩
  obtain ⟨hm1, hm117⟩ := Finset.mem_Icc.mp hm
  obtain ⟨p, hp, hit⟩ := table ⟨m, by omega⟩ hm1
  exact ⟨p.val, by have := p.isLt; omega, hp, hit⟩

end Fleet687.Exact59

#print axioms Fleet687.Exact59.cover_117

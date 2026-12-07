import FleetHelpers.BoseCoverSharp
import FleetHelpers.CoveringDuality

namespace FleetHelpers.BoseSimplexExtremal

open Finset FleetHelpers.BoseCoverFamily FleetHelpers.CoveringDuality

theorem pair_coverage {n : ℕ} (B : Family n) : Covers 2 B ↔
    ∀ x y : Fin n,x≠y → ∃ b∈B,x∈b ∧ y∈b := by
  constructor
  · intro cover x y ne
    obtain ⟨b,h,sub⟩ := cover {x,y} (by simp [ne])
    exact ⟨b,h,sub (by simp),sub (by simp)⟩
  · intro cover T sz
    obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp sz
    obtain ⟨b,h,hx,hy⟩ := cover x y ne
    exact ⟨b,h,by simp [hx,hy]⟩

/-- Exact registered simplex extremum at order r+3, for r=6t+1. -/
theorem exact_count (t : ℕ) : Hypergraph.cliqueExtremalNumber (6*t+4) (6*t+1) (6*t+2) =
    (6*t+4).choose 3-(6*t^2+8*t+3) := by
  let n := 6*t+4
  let r := 6*t+1
  let k := 6*t+2
  have rk : r≤k := by dsimp [r,k]; omega
  have kn : k≤n := by dsimp [k,n]; omega
  have three : n-r=3 := by dsimp [n,r]; omega
  have two : n-k=2 := by dsimp [n,k]; omega
  have sym : n.choose r=n.choose 3 := by
    have h := Nat.choose_symm (rk.trans kn)
    simpa only [three] using h.symm
  have minimum := least_cover_size rk kn
  rw [three,two,sym] at minimum
  obtain ⟨D,du,dc,de⟩ := minimum.1
  have low := cover_lower t D du ((pair_coverage D).mp dc)
  obtain ⟨B,bu,bc,be⟩ := sharp_cover t
  have high := minimum.2 (show B.card∈{a : ℕ | ∃ D : Family n,
      D.IsUniform 3 ∧ Covers 2 D ∧ D.card=a} from
    ⟨B,bu,(pair_coverage B).mpr bc,rfl⟩)
  have poly : (6*t+4)^2+2=6*(6*t^2+8*t+3) := by ring
  change Hypergraph.cliqueExtremalNumber n r k=n.choose 3-(6*t^2+8*t+3)
  omega

end FleetHelpers.BoseSimplexExtremal

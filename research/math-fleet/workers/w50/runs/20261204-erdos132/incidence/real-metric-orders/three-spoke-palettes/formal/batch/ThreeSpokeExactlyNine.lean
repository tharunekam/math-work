import ThreeSpokeCellCap
import ThreeSpokeEndpoint
import ThreeSpokeDensity

namespace Erdos132.ThreeSpokeBatch
open Finset Erdos132.PlanarGram Erdos132.ThreeSpokeSixSlots OMA.S_erdos_132

/-- No size-ten four-child solution in an unknown three-level palette.
Only the original two-gap certificate is needed; the six-slot argument
adds no second large exhaustive search. -/
theorem exact_nine (S : Finset Plane) (g : Plane→Fin 4) {c l m u : ℝ}
    (pc : 0<c) (lm : l<m) (mu : m<u)
    (many : 9≤S.card) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (occ : ∀k,∃x∈S,g x=k)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3)
    (outside : ∀x∈S,∀y∈S,g x≠g y→c^2*sqDist x y∈([l,m,u]:List ℝ))
    (short : ∀(v : Fin 3→Plane), Function.Injective v→(∀i,v i∈S)→
      (∀i,g (v i)=g (v 0))→∃i j,i≠j ∧ c^2*sqDist (v i) (v j)=1) : S.card=9 := by
  obtain ⟨h,o,b,e,X,child,xi,sur,sh,sp,intern,extern⟩ :=
    ThreeSpokeCells.sample S g pc many small occ [l,m,u] inside outside short
  let B := m-l
  let t := (u-l)/B
  have bp : 0<B := sub_pos.mpr lm
  have middle : l+B=m := by dsimp [B]; ring
  have high : l+B*t=u := by dsimp [t]; field_simp [bp.ne'] <;> ring
  have tp : 1<t := (lt_div_iff₀ bp).mpr (by dsimp [B]; linarith)
  have palette := two_gap_classification h o b e X xi child sur bp tp sh
    (by simpa only [middle,high] using sp) intern (by simpa only [middle,high] using extern)
  rw [middle,high] at palette
  refine Nat.le_antisymm ?_ many
  rcases palette with ⟨low,mid,top⟩|⟨low,mid,top⟩
  · apply cell_cap S g pc false small occ inside _ short
    intro x hx y hy ne
    simpa [levels,unitLevel,low,mid,top] using outside x hx y hy ne
  · apply cell_cap S g pc true small occ inside _ short
    intro x hx y hy ne
    simpa [levels,unitLevel,low,mid,top] using outside x hx y hy ne

theorem rich_exact_nine (S : Finset Plane) (g : Plane→Fin 4) {c l m u : ℝ}
    (pc : 0<c) (lm : l<m) (mu : m<u)
    (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (P : Finset ℝ) (separates : ∀x∈S,∀y∈S,x≠y→dist x y∈P→g x≠g y)
    (rich : 3*S.card<∑z∈P,pairMultiplicity S z)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3)
    (outside : ∀x∈S,∀y∈S,g x≠g y→c^2*sqDist x y∈([l,m,u]:List ℝ))
    (short : ∀(v : Fin 3→Plane), Function.Injective v→(∀i,v i∈S)→
      (∀i,g (v i)=g (v 0))→∃i j,i≠j ∧ c^2*sqDist (v i) (v j)=1) : S.card=9 := by
  obtain ⟨many,occ⟩ := ThreeSpokeDensity.rich_multiplicities S g P small separates rich
  exact exact_nine S g pc lm mu many small occ inside outside short

#print axioms exact_nine
#print axioms rich_exact_nine
end Erdos132.ThreeSpokeBatch

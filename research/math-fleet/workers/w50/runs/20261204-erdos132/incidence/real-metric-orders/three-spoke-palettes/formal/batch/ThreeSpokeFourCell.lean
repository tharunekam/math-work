import ThreeSpokeRareBank
import ThreeSpokeCells

namespace Erdos132.ThreeSpokeBatch
open Erdos132.PlanarGram Finset OMA.S_erdos_132

private theorem realized_rare {A : Finset Plane} {x y : Plane} {r : ℝ}
    (hx : x∈A) (hy : y∈A) (ne : x≠y) (eq : dist x y=r)
    (bound : pairMultiplicity A r≤A.card) : r∈rareDistances A := by
  classical
  let T := A.offDiag.filter (fun p=>dist p.1 p.2=r)
  have hxy : (x,y)∈A.offDiag := mem_offDiag.mpr ⟨hx,hy,ne⟩
  have hyx : (y,x)∈A.offDiag := mem_offDiag.mpr ⟨hy,hx,ne.symm⟩
  have two : 1<T.card := one_lt_card.mpr
    ⟨(x,y),mem_filter.mpr ⟨hxy,eq⟩,(y,x),mem_filter.mpr ⟨hyx,(dist_comm y x).trans eq⟩,
      fun h=>ne (congrArg Prod.fst h)⟩
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(x,y),hxy,eq⟩,?_,bound⟩
  change 1≤T.card/2
  omega

/-- A realized three-colour bank with a nine-site subcell cannot have all
colours frequent. Distances and multiplicities use the original ambient
configuration; only the witness frame is rescaled. -/
theorem actual_four_cell {ι : Type*} (A S : Finset Plane) (region : Plane→ι) (g : Plane→Fin 4)
    (c : ℝ) (pc : 0<c) (many : 9≤S.card) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (occ : ∀k,∃x∈S,g x=k) {l m u : ℝ} (lm : l<m) (mu : m<u)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3)
    (outside : ∀x∈S,∀y∈S,g x≠g y→c^2*sqDist x y∈([l,m,u]:List ℝ))
    (short : ∀(v : Fin 3→Plane), Function.Injective v→(∀i,v i∈S)→
      (∀i,g (v i)=g (v 0))→∃i j,i≠j ∧ c^2*sqDist (v i) (v j)=1)
    (same : ∀x∈A,∀y∈A,c^2*sqDist x y∈([l,m,u]:List ℝ)→region x=region y)
    (within : ∀x∈A,∀y∈A,x≠y→region x=region y→c^2*sqDist x y∈([1,3,l,m,u]:List ℝ))
    (attained : ∀z∈([l,m,u]:List ℝ),∃x∈A,∃y∈A,x≠y ∧ c^2*sqDist x y=z) :
    ∃z∈([l,m,u]:List ℝ),z<1 ∧ Real.sqrt z/c∈rareDistances A := by
  classical
  obtain ⟨shape,o,b,e,X,child,xi,sur,sh,sp,intern,extern⟩ :=
    ThreeSpokeCells.sample S g pc many small occ [l,m,u] inside outside short
  let B := m-l
  let t := (u-l)/B
  have bp : 0<B := sub_pos.mpr lm
  have middle : l+B=m := by dsimp [B]; ring
  have high : l+B*t=u := by
    dsimp [t]
    field_simp [bp.ne']
    <;> ring
  have tp : 1<t := (lt_div_iff₀ bp).mpr (by dsimp [B]; linarith)
  obtain ⟨z,hz,hz1,bound⟩ := subunit_cross_colour A region c pc shape o b e X xi child sur
    bp tp sh (by simpa only [middle,high] using sp) intern (by simpa only [middle,high] using extern)
    (by simpa only [middle,high] using same) (by simpa only [middle,high] using within)
  rw [middle,high] at hz
  obtain ⟨x,hx,y,hy,ne,eq⟩ := attained z hz
  have physical : dist x y=Real.sqrt z/c := by
    rw [←eq,show c^2*sqDist x y=(c*dist x y)^2 by rw [sqDist,mul_pow],
      Real.sqrt_sq (mul_nonneg pc.le dist_nonneg)]
    field_simp [pc.ne']
  exact ⟨z,hz,hz1,realized_rare hx hy ne physical bound⟩

#print axioms actual_four_cell
end Erdos132.ThreeSpokeBatch

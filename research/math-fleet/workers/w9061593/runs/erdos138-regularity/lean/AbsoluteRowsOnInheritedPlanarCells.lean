import AbsoluteOriginalPlanarRows
import OriginalAnchorHeightMass

open Finset Classical E138Regularity.Higher E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- The inherited geometric cell has an actual affine row for the
original output whenever its genuine frequencies have been frozen.
The two parts of the output use the identical physical ordinate: the
anchored mixed difference uses the cell step and the anchor uses the
larger parent index of that same site. -/
theorem absolute_rows_on_inherited_planar_cells {I : Type*} {p m H W pOut : ℕ} [Fact p.Prime]
    (A : Finset ((Fin 1 → ZMod p) × ZMod p))
    (F : (Fin 1 → ZMod p) → ZMod p → I → ZMod pOut) (axes : List (Equiv.Perm (Fin 1)))
    (v : ℕ) (r : ℝ) (c : TruePhysicalChartPackage 0 p I pOut) (g : c.genuine A F axes v r)
    (P : OrdinaryAPPartition H) (b : P.Label) (j : Fin (P.length b))
    (V : OrdinaryAPPartition W) (t : V.Label) (same : V.stride t=P.stride b)
    (a slope : Fin m → ZMod p) (q y₀ : ZMod p) (L : ℕ) (kp : 2≤V.length t)
    (cap : V.length t≤2*L) (x : Fin 1 → ZMod p)
    (listed : ∀ z, (x,z) ∈ c.sites → ∀ χ ∈ c.generators (x-c.origin), ∃ i,
      AddChar.zmodAddEquiv.symm χ=a i+(P.index ⟨b,j⟩).val • slope i)
    (flat : ∀ i (k : Fin (2*L)), ‖AddChar.zmodAddEquiv (a i+(P.index ⟨b,j⟩).val • slope i)
      (k.val • ((P.stride b:ZMod p)*q))-1‖≤1)
    (C U : I → ZMod pOut) (anchor : ∀ k : Fin W, y₀+k.val • q ∈ originalAnchorHeights A c.origin →
      F c.origin (y₀+k.val • q)=C+k.val • U) :
    ∃ c₀ c₁ : I → ZMod pOut, ∀ k : Fin (V.length t),
      (x,y₀+(V.index ⟨t,k⟩).val • q) ∈ c.sites →
      F x (y₀+(V.index ⟨t,k⟩).val • q)=c₀+k.val • c₁ := by
  classical
  let y := y₀+(V.start t) • q
  let d := (P.stride b:ZMod p)*q
  have position (k : Fin (V.length t)) : y₀+(V.index ⟨t,k⟩).val • q=y+k.val • d := by
    rw [V.value t k,same]
    dsimp only [y,d]
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_mul]
    ring
  obtain ⟨B,delta⟩ := frozen_original_planar_box_law A F axes v r c g P b j a slope q y
    (V.length t) L kp cap x listed flat
  let J := univ.filter (fun k : Fin (V.length t) => (x,y+k.val • d) ∈ c.sites)
  have base (k : Fin (V.length t)) (hk : k ∈ J) :
      F c.origin (y+k.val • d)=C+(V.start t+k.val*V.stride t) • U := by
    have hit : (x,y₀+(V.index ⟨t,k⟩).val • q) ∈ c.sites := (position k).symm ▸ (mem_filter.mp hk).2
    have hz := (original_anchor_height_mass A F axes v r c g).1 _ _ hit
    have eq := anchor (V.index ⟨t,k⟩) hz
    rw [position k,V.value t k] at eq
    exact eq
  have final := absolute_original_planar_row F c.origin x y d (V.length t) (V.start t)
    (V.stride t) J B (c.vertical (x-c.origin) d) C U
    (fun k hk => delta k (mem_filter.mp hk).2) base
  refine ⟨B+C+V.start t • U,c.vertical (x-c.origin) d+V.stride t • U,?_⟩
  intro k hit
  rw [position k] at hit ⊢
  exact final k (mem_filter.mpr ⟨mem_univ _,hit⟩)

end E138Regularity.PhysicalProbeSampling

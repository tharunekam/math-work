import CentralSaturation
import RareIsometry
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Tactic.Abel

namespace Erdos132.CentralSaturation

open Erdos132.PlanarGram Erdos132.AntipodalGeometry Finset
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Reflection through o preserves A. -/
def SymmetricAbout (A : Finset Plane) (o : Plane) : Prop :=
  ∀ x ∈ A, o+o-x ∈ A

noncomputable def recenter (o : Plane) : Plane ≃ᵢ Plane :=
  IsometryEquiv.vaddConst (-o)

theorem recenter_apply (o x : Plane) : recenter o x = x-o := rfl

theorem recentered_closed (A : Finset Plane) (o : Plane) (symm : SymmetricAbout A o) :
    ClosedUnderNeg (A.map (recenter o).toEquiv.toEmbedding) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
  refine mem_map.mpr ⟨o+o-x,symm x hx,?_⟩
  change (o+o-x)-o = -(x-o)
  abel

theorem recentered_absent (A : Finset Plane) (o : Plane) (absent : o ∉ A) :
    (0 : Plane) ∉ A.map (recenter o).toEquiv.toEmbedding := by
  intro h
  obtain ⟨x,hx,eq⟩ := mem_map.mp h
  change x-o = 0 at eq
  exact absent (sub_eq_zero.mp eq ▸ hx)

theorem realized_map (A : Finset Plane) (f : Plane ≃ᵢ Plane) :
    (A.map f.toEquiv.toEmbedding).offDiag.image (fun p => dist p.1 p.2) =
      A.offDiag.image (fun p => dist p.1 p.2) := by
  classical
  ext d
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,he,len⟩ := mem_image.mp h
    obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,fun e => ne (congrArg f e)⟩,
      (f.dist_eq x y).symm.trans len⟩
  · intro h
    obtain ⟨⟨x,y⟩,he,len⟩ := mem_image.mp h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp he
    exact mem_image.mpr ⟨(f x,f y),mem_offDiag.mpr
      ⟨mem_map.mpr ⟨x,hx,rfl⟩,mem_map.mpr ⟨y,hy,rfl⟩,f.injective.ne ne⟩,
      (f.dist_eq x y).trans len⟩

theorem two_rare_about (A : Finset Plane) (o : Plane) (symm : SymmetricAbout A o) (m : ℕ)
    (num : A.card = 2*m) (large : 3 ≤ m)
    (many : m ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card) :
    2 ≤ (rareDistances A).card := by
  let f := recenter o
  have bound := two_rare (A.map f.toEquiv.toEmbedding) (recentered_closed A o symm) m
    (by simpa only [card_map] using num) large (by simpa only [realized_map] using many)
  simpa only [Erdos132.RareIsometry.rareDistances_map] using bound

end Erdos132.CentralSaturation

#print axioms Erdos132.CentralSaturation.realized_map
#print axioms Erdos132.CentralSaturation.two_rare_about

import CappedElevenBasics

noncomputable section
namespace Erdos132.CappedEleven
open Finset Erdos132.FieldTables
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open OMA.S_erdos_132 (pairMultiplicity)

private def hexUnitEdges : Finset (Fin 7 × Fin 7) :=
  Finset.univ.filter fun e =>
    (e.1 < e.2 ∧ (colour (k:=4) 0x2201490002440000 e.1 e.2).val = 0) ∨
    (e.2 < e.1 ∧ (colour (k:=4) 0x2201490002440000 e.2 e.1).val = 0)

private theorem hexUnitEdges_card : hexUnitEdges.card = 24 := by decide +kernel

private theorem hexUnitAtCenter :
    ∀ i : Fin 7, i ≠ 0 → (colour (k:=4) 0x2201490002440000 (0 : Fin 7) i).val = 0 := by
  decide +kernel

/-- With the registered numbering, the first site is the physical center of
the other six. The conclusion also applies to a reordered boundary vertex. -/
theorem hex_center_radius {x : Nat → Plane} {R : Nat → ℝ}
    (core : ∀ i j : Fin 7, i < j →
      sqDist (x i.val) (x j.val) = (R (colour (k:=4) 0x2201490002440000 i j).val)^2)
    (i : Fin 7) (hi : i ≠ 0) : sqDist (x 0) (x i.val) = (R 0)^2 := by
  have nv : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have lt : (0 : Fin 7) < i := Nat.pos_of_ne_zero nv
  have distEq := core 0 i lt
  simpa only [Fin.val_zero,hexUnitAtCenter i hi] using distEq

theorem hex_exterior_ne_center {A : Finset Plane} {x : Nat → Plane} {p : Plane}
    (hp : p ∈ A \ physicalCore 7 x) : p ≠ x 0 := by
  intro eq
  apply (mem_sdiff.mp hp).2
  rw [eq]
  exact mem_physicalCore.mpr ⟨0,by decide,rfl⟩

/-- The centred hexagon supplies twenty-four directed unit edges internally.
Each exterior site with a unit spoke supplies one more directed edge with a
new first coordinate. Twenty-eight such edges exceed the cap of thirteen pairs. -/
theorem hex_excludes_of_unit_spoke {A : Finset Plane} {x : Nat → Plane} {R : Nat → ℝ}
    (ctx : Context A 7 x R)
    (core : ∀ i j : Fin 7, i < j →
      sqDist (x i.val) (x j.val) = (R (colour (k:=4) 0x2201490002440000 i j).val)^2)
    (spoke : ∀ p ∈ A \ physicalCore 7 x, ∃ i : Fin 7, dist p (x i.val) = R 0) : False := by
  classical
  let site (i : Fin 7) := x i.val
  let old := physicalCore 7 x
  let outside := A \ old
  let endpoints (e : Fin 7 × Fin 7) := (site e.1, site e.2)
  let internal := hexUnitEdges.image endpoints
  let edges := A.offDiag.filter (fun e => dist e.1 e.2 = R 0)
  have memSite (i : Fin 7) : site i ∈ old :=
    mem_physicalCore.mpr ⟨i.val,i.isLt,rfl⟩
  have injSite : Function.Injective site := by
    intro i j h
    apply Fin.ext
    by_contra ne
    exact ctx.distinct i.val i.isLt j.val j.isLt ne h
  have injEndpoints : Function.Injective endpoints := by
    intro e q h
    exact Prod.ext (injSite (congrArg Prod.fst h)) (injSite (congrArg Prod.snd h))
  have coreHit {i j : Fin 7} (ij : i < j)
      (lab : (colour (k:=4) 0x2201490002440000 i j).val = 0) :
      dist (site i) (site j) = R 0 := by
    have sq := core i j ij
    rw [lab] at sq
    exact (sq_eq_sq₀ dist_nonneg (ctx.nonneg 0 (by decide))).mp sq
  have inEdges : internal ⊆ edges := by
    intro pair h
    obtain ⟨⟨i,j⟩,numbers,rfl⟩ := mem_image.mp h
    have hx := ctx.inSet (memSite i)
    have hy := ctx.inSet (memSite j)
    rcases (mem_filter.mp numbers).2 with ⟨lt,lab⟩ | ⟨gt,lab⟩
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,fun eq => lt.ne (injSite eq)⟩,
        coreHit lt lab⟩
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,fun eq => gt.ne' (injSite eq)⟩,
        (dist_comm _ _).trans (coreHit gt lab)⟩
  let mate (p : Plane) : Fin 7 :=
    if hp : p ∈ outside then (spoke p hp).choose else 0
  let arm (p : Plane) := (p,site (mate p))
  let arms := outside.image arm
  have armIn : arms ⊆ edges := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    have inside := (mem_sdiff.mp hp).1
    have away := (mem_sdiff.mp hp).2
    have hit : dist p (site (mate p)) = R 0 := by
      simpa only [site,mate,dif_pos hp] using (spoke p hp).choose_spec
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨inside,ctx.inSet (memSite (mate p)),
      by
        change p ≠ site (mate p)
        intro eq
        apply away
        rw [eq]
        exact memSite (mate p)⟩,hit⟩
  have disj : Disjoint internal arms := by
    apply Finset.disjoint_left.mpr
    intro e he ha
    obtain ⟨⟨i,j⟩,_,hin⟩ := mem_image.mp he
    obtain ⟨p,hp,hout⟩ := mem_image.mp ha
    have eq : site i = p := congrArg Prod.fst (hin.trans hout.symm)
    exact (mem_sdiff.mp hp).2 (eq ▸ memSite i)
  have internalSize : internal.card = 24 := by
    change (hexUnitEdges.image endpoints).card = 24
    rw [Finset.card_image_of_injOn injEndpoints.injOn,hexUnitEdges_card]
  have outsideSize : outside.card = 4 := by
    change (A \ physicalCore 7 x).card = 4
    rw [card_sdiff_of_subset ctx.inSet,ctx.size,core_card ctx]
  have armInj : Function.Injective arm := fun _ _ eq => congrArg Prod.fst eq
  have armSize : arms.card = 4 := by
    change (outside.image arm).card = 4
    rw [Finset.card_image_of_injOn armInj.injOn,outsideSize]
  have bound := Finset.card_le_card (Finset.union_subset inEdges armIn)
  rw [Finset.card_union_of_disjoint disj,internalSize,armSize] at bound
  have cap := ctx.capped (R 0)
  change edges.card / 2 ≤ 13 at cap
  omega

#print axioms Erdos132.CappedEleven.hex_center_radius
#print axioms Erdos132.CappedEleven.hex_exterior_ne_center
#print axioms Erdos132.CappedEleven.hex_excludes_of_unit_spoke
end Erdos132.CappedEleven

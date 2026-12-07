import CollinearNormalizedSize

namespace Erdos132.TwelveSingleton.NormalizedAnchors
open Finset

/-- The four pins are at 0, 2s, t, s; the sixth anchor edge uses last = 3 or 4. -/
structure AxialModel (s t : ℝ) (last : Fin 5) where
  sites : Finset XY
  hue : Fin 5 ↪ ℝ
  positive : ∀ i, 0<hue i
  origin : axis 0∈sites
  far : axis (2*s)∈sites
  moving : axis t∈sites
  middle : axis s∈sites
  palette : ∀p∈sites, ∀z∈sites, p≠z → ∃i : Fin 5, sq p z=hue i
  edge01 : (2*s)^2=hue 0
  edge02 : t^2=hue 1
  edge03 : s^2=hue 2
  edge12 : (2*s-t)^2=hue 3
  edge23 : (t-s)^2=hue last

private def fivePerm : Fin 5 → Fin 5 := ![2,0,1,4,3]
private def fourPerm : Fin 5 → Fin 5 := ![3,2,1,0,4]
private theorem fivePerm_bijective : Function.Bijective fivePerm := by decide +kernel
private theorem fourPerm_bijective : Function.Bijective fourPerm := by decide +kernel

/-- The normalized bounds are independent of the names of the five physical hues. -/
theorem AxialModel.five_size {t : ℝ} (M : AxialModel 1 t 4) : M.sites.card≤6 := by
  have aligned (j : Fin 5) : CollinearFiveAnchor.value t j=M.hue (fivePerm j) := by
    fin_cases j
    · change 1=M.hue 2
      simpa using M.edge03
    · change 4=M.hue 0
      nlinarith [M.edge01]
    · exact M.edge02
    · exact M.edge23
    · change (t-2)^2=M.hue 3
      nlinarith [M.edge12]
  have guarded : CollinearFiveAnchor.Separate t := by
    refine ⟨fun i => (aligned i).symm ▸ M.positive (fivePerm i),?_⟩
    intro i j eq
    apply fivePerm_bijective.1
    apply M.hue.injective
    exact (aligned i).symm.trans (eq.trans (aligned j))
  apply five_hue_size M.sites t guarded M.origin M.middle (by simpa using M.far) M.moving
  intro p hp z hz ne
  obtain ⟨i,eq⟩ := M.palette p hp z hz ne
  obtain ⟨j,rfl⟩ := fivePerm_bijective.2 i
  exact ⟨j,eq.trans (aligned j).symm⟩

theorem AxialModel.four_size {t : ℝ} (M : AxialModel 2 t 3) : M.sites.card≤6 := by
  have t3 : t=3 := by nlinarith [M.edge12,M.edge23]
  subst t
  let q := M.hue 4
  have aligned (j : Fin 5) : CollinearFourAnchor.value q j=M.hue (fourPerm j) := by
    fin_cases j
    · change 1=M.hue 3
      nlinarith [M.edge12]
    · change 4=M.hue 2
      nlinarith [M.edge03]
    · change 9=M.hue 1
      nlinarith [M.edge02]
    · change 16=M.hue 0
      nlinarith [M.edge01]
    · rfl
  have guarded : CollinearFourAnchor.admissible q := by
    refine ⟨M.positive 4,?_,?_,?_,?_⟩
    · intro eq
      exact M.hue.injective.ne (by decide : (4:Fin 5)≠3) (eq.trans (aligned 0))
    · intro eq
      exact M.hue.injective.ne (by decide : (4:Fin 5)≠2) (eq.trans (aligned 1))
    · intro eq
      exact M.hue.injective.ne (by decide : (4:Fin 5)≠1) (eq.trans (aligned 2))
    · intro eq
      exact M.hue.injective.ne (by decide : (4:Fin 5)≠0) (eq.trans (aligned 3))
  apply four_hue_size M.sites q guarded M.origin M.middle M.moving (by have h := M.far; norm_num at h; exact h)
  intro p hp z hz ne
  obtain ⟨i,eq⟩ := M.palette p hp z hz ne
  obtain ⟨j,rfl⟩ := fourPerm_bijective.2 i
  exact ⟨j,eq.trans (aligned j).symm⟩

end Erdos132.TwelveSingleton.NormalizedAnchors
#print axioms Erdos132.TwelveSingleton.NormalizedAnchors.AxialModel.five_size
#print axioms Erdos132.TwelveSingleton.NormalizedAnchors.AxialModel.four_size

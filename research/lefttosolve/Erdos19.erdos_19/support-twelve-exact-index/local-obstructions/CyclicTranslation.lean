module
public import CyclicShadowSearch
import all CyclicShadowSearch

public section
namespace E19CyclicShadow

private theorem subtract_add : ∀ a t : Fin 13, (a - t) + t = a := by decide +kernel
private theorem add_subtract : ∀ a t : Fin 13, (a + t) - t = a := by decide +kernel
private theorem complement_add : ∀ a t : Fin 13, a + (t - a) = t := by decide +kernel
private theorem translated_zero :
    ∀ a b t : Fin 13, (a - t) + (b - t) = 0 → a + b = t + t := by decide +kernel

/-- At a point on no large line, the unique color absent from the ordinary pair
sums is twice its label. Translating every label sends that color to zero. -/
theorem shift_to_hole {X : Type} (edge : X → X → Bool) (hole : X)
    (isolated : ∀ x, edge hole x = false)
    (label : X → Fin 13) (decode : Fin 13 → X) (omitted : Fin 13)
    (linv : ∀ x, decode (label x) = x) (rinv : ∀ c, label (decode c) = c)
    (ordinary : ∀ x y, x ≠ y → edge x y = false → label x + label y ≠ omitted) :
    omitted = label hole + label hole ∧
    ∃ read : X → Fin 13, ∃ inverse : Fin 13 → X,
      (∀ x, inverse (read x) = x) ∧ (∀ c, read (inverse c) = c) ∧
      read hole = 0 ∧ ∀ x y, x ≠ y → edge x y = false → read x + read y ≠ 0 := by
  let partner := decode (omitted - label hole)
  have lp : label partner = omitted - label hole := rinv _
  have collision : label hole + label partner = omitted := by rw [lp,complement_add]
  have equal : hole = partner := by
    apply Classical.byContradiction
    intro ne
    exact ordinary hole partner ne (isolated _) collision
  have missed : omitted = label hole + label hole := (by simpa only [← equal] using collision.symm)
  refine ⟨missed,fun x => label x - label hole,fun c => decode (c + label hole),?_,?_,?_,?_⟩
  · intro x
    change decode ((label x - label hole) + label hole) = x
    rw [subtract_add,linv]
  · intro c
    change label (decode (c + label hole)) - label hole = c
    rw [rinv,add_subtract]
  · exact Fin.sub_self
  · intro x y ne free sumZero
    exact ordinary x y ne free ((translated_zero _ _ _ sumZero).trans missed.symm)

/-- The matching search excludes every pair-sum coloring omitting a residue,
including charts with an arbitrary labeling of the unsupported point. -/
theorem no_chart_of_search (masks : List Nat)
    (isolated : ∀ x, coOccurs masks (Fin.last 12) x = false)
    (failed : canMatch (coOccurs masks) 12 supported = false) :
    ¬ ∃ (label decode : Fin 13 → Fin 13) (omitted : Fin 13),
      (∀ x, decode (label x) = x) ∧ (∀ c, label (decode c) = c) ∧
      ∀ x y, x ≠ y → coOccurs masks x y = false → label x + label y ≠ omitted := by
  rintro ⟨label,decode,omitted,linv,rinv,ordinary⟩
  exact no_cyclic_of_search masks failed
    (shift_to_hole (coOccurs masks) _ isolated label decode omitted linv rinv ordinary).2

#print axioms shift_to_hole
#print axioms no_chart_of_search
end E19CyclicShadow

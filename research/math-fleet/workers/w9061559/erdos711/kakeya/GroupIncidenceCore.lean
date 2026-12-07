prelude
import Init.Data.List.Pairwise

namespace Kakeya711

/-- The multipliers taking some listed direction to r have a duplicate-free
enumeration of the same length as the original list. The displayed laws are
those of any group, including the nonzero residues of a prime field. -/
theorem groupMultiplierList {G : Type} (mul : G → G → G) (inv : G → G) (one : G)
    (assoc : ∀ x y z, mul (mul x y) z=mul x (mul y z))
    (unitL : ∀ x, mul one x=x) (unitR : ∀ x, mul x one=x)
    (invL : ∀ x, mul (inv x) x=one) (invR : ∀ x, mul x (inv x)=one)
    (D : List G) (distinct : D.Nodup) (r : G) :
    ∃ M : List G, M.Nodup ∧ M.length=D.length ∧
      ∀ l, l∈M ↔ ∃ d ∈ D, mul l d=r := by
  let pick (d : G) := mul r (inv d)
  have works (d : G) : mul (pick d) d=r := by
    unfold pick
    rw [assoc,invL,unitR]
  have forces (l d : G) (h : mul l d=r) : pick d=l := by
    unfold pick
    rw [←h,assoc,invR,unitR]
  have unique {d e : G} (h : pick d=pick e) : d=e := by
    have same : mul (pick d) d=mul (pick d) e :=
      (works d).trans (by rw [h,works])
    have cancel (v x : G) : mul (inv v) (mul v x)=x := by
      rw [←assoc,invL,unitL]
    exact (cancel (pick d) d).symm.trans
      ((congrArg (mul (inv (pick d))) same).trans (cancel (pick d) e))
  have noDuplicates (data : List G) (hd : data.Nodup) : (data.map pick).Nodup := by
    induction data with
    | nil => exact List.Pairwise.nil
    | cons d data ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp hd
      apply List.nodup_cons.mpr
      refine ⟨?_, ih rest⟩
      intro member
      obtain ⟨e,he,eq⟩ := List.mem_map.mp member
      exact fresh (unique eq ▸ he)
  refine ⟨D.map pick,noDuplicates D distinct,List.length_map pick,?_⟩
  intro l
  constructor
  · intro hl
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp hl
    exact ⟨d,hd,eq ▸ works d⟩
  · intro hl
    obtain ⟨d,hd,h⟩ := hl
    exact List.mem_map.mpr ⟨d,hd,forces l d h⟩

end Kakeya711

#print axioms Kakeya711.groupMultiplierList

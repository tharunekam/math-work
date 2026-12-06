import RootMoments
import Transport

namespace Cage70.Geometry
open Erdos64Cage35

theorem colliding_pair_gives_root {R : Rel35} (h : ValidInc 35 R) {x z u v : Label35}
    (hne : u ≠ v) (hu : distant R x u) (hv : distant R x v)
    (huz : R u z = true) (hvz : R v z = true) :
    ∃ p q : Equiv.Perm Label35,
      let S := fun a b => R (p a) (q b)
      HasTree 35 S ∧ ∃ i j k : Fin 4, i ≠ j ∧ tailBlock S i k = true ∧ tailBlock S j k = true :=
  branch_after_reroot h (normalized_at h) hne hu hv huz hvz

/-- After the nonmatching rooted cases are covered, a shared neighbor
of two known excess points resolves the current case by changing the root. -/
theorem supports_if_extras_share {R : Rel35} {b c : Fin 3 → Vector (Fin 35) 35}
    (h : ValidInc 35 R) (ht : HasTree 35 R)
    (resolved : ∀ S : Rel35, ValidInc 35 S → HasTree 35 S →
      (∃ i j k : Fin 4, i ≠ j ∧ tailBlock S i k = true ∧ tailBlock S j k = true) →
      Supports b c S)
    {i j : Fin 4} (hne : i ≠ j) {z : Fin 35}
    (hi : R (excessIndex i) z = true) (hj : R (excessIndex j) z = true) : Supports b c R := by
  have hd (q : Fin 4) : distant R 20 (excessIndex q) :=
    (Cage70.RootExcess.point_distant_iff h ht _).mpr (by change 31 ≤ 31 + q.val; omega)
  have hne' : excessIndex i ≠ excessIndex j := fun eq => hne (excessIndex_injective eq)
  obtain ⟨p,q,ht',br⟩ := colliding_pair_gives_root h hne' (hd i) (hd j) hi hj
  exact supports_of_relabel p q (resolved _ (h.perm p q) ht' br)

end Cage70.Geometry
#print axioms Cage70.Geometry.colliding_pair_gives_root
#print axioms Cage70.Geometry.supports_if_extras_share

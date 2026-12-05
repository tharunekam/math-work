import Flat85Part0
import Flat85Part1
import Flat85Part2
import Flat85Part3
import Flat85Part4
import Flat85Part5
import Flat85Part6
import Flat85Part7
import Flat85Part8
import Flat85Part9
import Flat85Part10
import Flat85Part11
import Flat85Part12
import Flat85Part13
import Flat85Part14
import Flat85Part15
import Flat85Part16

namespace Green17TwoRows
open Green17Packed

private theorem lookup (x : Fin 17) : all17 (fun b => all17 (eqAt x.val b)) = true :=
  enumerate (p := fun k => all17 (fun b => all17 (eqAt k b)) = true)
    coords0 coords1 coords2 coords3 coords4 coords5 coords6 coords7 coords8 coords9 coords10 coords11 coords12 coords13 coords14 coords15 coords16 x

private theorem imp {p q : Bool} (h : ((!p) || q) = true) (hp : p = true) : q = true := by
  subst p; exact h

theorem certified (x y z w : Fin 17) :
    ((x.val + (34+z.val) = 2*(17+y.val)) ∨
     (x.val + (51+w.val) = 2*(17+y.val)) ∨
     (x.val + (51+w.val) = 2*(34+z.val)) ∨
     ((17+y.val) + (51+w.val) = 2*(34+z.val))) ∨
    ∃ p : Pair, geom p ∧ clearBoth p x.val = true ∧ clearBoth p (17+y.val) = true ∧
      clearBoth p (34+z.val) = true ∧ clearBoth p (51+w.val) = true := by
  have cert := all17_spec _ (all17_spec _ (lookup x) y) z
  rcases alternatives boxes x y z w (of_decide_eq_true cert) with tri | row
  · exact Or.inl (triple_sound x y z w tri)
  · right
    obtain ⟨t, ht, hx, hy, hz, hw⟩ := row
    change t ∈ entries.map Prod.fst at ht
    obtain ⟨v,hv,eqn⟩ := List.mem_map.mp ht
    subst t
    obtain ⟨geometry, ok⟩ := entries_checked v hv
    have goodAt (j : Fin 17) := all17_spec _ ok j
    simp only [Bool.and_eq_true] at goodAt
    exact ⟨v.2, geometry, imp (goodAt x).1.1.1 hx,
      imp (goodAt y).1.1.2 hy, imp (goodAt z).1.2 hz, imp (goodAt w).2 hw⟩

#print axioms certified
end Green17TwoRows

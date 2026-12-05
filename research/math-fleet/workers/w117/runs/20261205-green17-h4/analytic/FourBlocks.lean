import Flat73Part0
import Flat73Part1
import Flat73Part2
import Flat73Part3
import Flat73Part4
import Flat73Part5
import Flat73Part6
import Flat73Part7
import Flat73Part8
import Flat73Part9
import Flat73Part10
import Flat73Part11
import Flat73Part12
import Flat73Part13
import Flat73Part14
import Flat73Part15
import Flat73Part16

namespace Green17FourBlocks
open Green17Packed

private theorem lookup (x : Fin 17) : all17 (fun b => all17 (eqAt x.val b)) = true :=
  enumerate (p := fun k => all17 (fun b => all17 (eqAt k b)) = true)
    coords0 coords1 coords2 coords3 coords4 coords5 coords6 coords7 coords8 coords9 coords10 coords11 coords12 coords13 coords14 coords15 coords16 x

private theorem imp {p q : Bool} (h : ((!p) || q) = true) (hp : p = true) : q = true := by
  subst p; exact h

theorem certified (x y z w : Fin 17) : good x.val y.val z.val w.val = true := by
  have cert := all17_spec _ (all17_spec _ (lookup x) y) z
  unfold good
  rw [Bool.or_eq_true]
  rcases alternatives boxes x y z w (of_decide_eq_true cert) with tri | row
  · exact Or.inl (decide_eq_true (triple_sound x y z w tri))
  · right
    obtain ⟨t, ht, hx, hy, hz, hw⟩ := row
    change t ∈ entries.map Prod.fst at ht
    obtain ⟨v,hv,eqn⟩ := List.mem_map.mp ht
    subst t
    obtain ⟨member, ok⟩ := entries_checked v hv
    have goodAt (j : Fin 17) := all17_spec _ ok j
    simp only [Bool.and_eq_true] at goodAt
    apply List.any_eq_true.mpr
    refine ⟨v.2, member, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨imp (goodAt x).1.1.1 hx, imp (goodAt y).1.1.2 hy⟩,
      imp (goodAt z).1.2 hz⟩, imp (goodAt w).2 hw⟩

theorem rows_valid : ∀ q ∈ rows, 0 < q.2 ∧ q.1 + 16*q.2 < 73 := by decide +kernel
#print axioms certified
end Green17FourBlocks

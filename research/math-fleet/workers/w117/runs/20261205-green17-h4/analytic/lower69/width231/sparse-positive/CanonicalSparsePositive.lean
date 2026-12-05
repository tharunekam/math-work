import Positive69Numbers
import Canonical231To84

/-! All 44 sparse positive clauses hold at every legal parity-window start on the registered 278-cell board. -/
namespace Green17Positive69
open Green17Prefix204 Green17Tight139 Green17Four69

theorem original_all (f : Nat → Bool) (m : Original278 f) (s k : Nat) (fit : s+136<278) (hk : k<44) :
    ∃ j : Nat, j<69 ∧ j∉support k ∧ f (s+2*j)=true := by
  let g := fun j => f (s+2*j)
  have free : Free g := by
    intro a d dp lim x y z
    apply m.free (s+2*a) (2*d) (by omega) (by omega) x
    · simpa only [g,Nat.mul_add,Nat.add_assoc] using y
    · simpa only [g,Nat.mul_add,Nat.add_assoc] using z
  have hit : Hit g := by
    intro a d dp lim
    obtain ⟨j,hj,red⟩ := m.hit (s+2*a) (2*d) (by omega) (by omega)
    refine ⟨j,hj,?_⟩
    simpa only [g,Nat.mul_add,Nat.mul_left_comm j 2 d,Nat.add_assoc] using red
  by_contra no
  have cover (j : Nat) (hj : j<69) (red : g j=true) : j∈support k := by
    by_contra outside
    exact no ⟨j,hj,outside,red⟩
  have cap := cap_of_check (support k) (tape k) (verified_all k hk) g free hit cover
  have floor := Green17Long69.original_five f m s fit
  change 5≤count g 0 69 at floor
  omega

theorem original_sparse_positive (r : Fin 278 → Bool) (hr : Green17Dyadic.RedFree r)
    (hb : Green17Dyadic.BlueFree r) (s k : Nat) (fit : s+136<278) (index : k<44) :
    ∃ j : Nat, j<69 ∧ j∉support k ∧ Green17Dyadic.extend139 r (s+2*j)=true :=
  original_all _ (Green17Dyadic.original139 r hr hb) s k fit index

#print axioms original_all
#print axioms original_sparse_positive
end Green17Positive69

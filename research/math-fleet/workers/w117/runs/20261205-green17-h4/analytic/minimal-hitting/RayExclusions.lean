import BoundaryRows

/-! Three entire first-red cases close using a one-step translation of their private arithmetic progression. -/
namespace Green17Private

theorem next_red (r : Nat → Bool) (hits : Hits r) {p d : Nat} (ray : HasBoundaryRow r p d)
    (first : p<d) (room : p+17*d<278) : r (p+17*d)=true := by
  obtain ⟨_,pos,_,_,_,_,_,blue⟩ := ray
  obtain ⟨j,lim,red⟩ := hits (p+d) d pos (by omega)
  by_cases endj : j=16
  · rw [endj] at red
    have coord : p+d+16*d = p+17*d := by omega
    rwa [coord] at red
  · have fit : j+1<17 := by omega
    have nonzero := Nat.mul_pos (show 0<j+1 by omega) pos
    have ne : p%d+(j+1)*d≠p := by rw [Nat.mod_eq_of_lt first]; omega
    have clash := blue (j+1) fit ne
    have coord : p+d+j*d = p%d+(j+1)*d := by rw [Nat.mod_eq_of_lt first,Nat.add_mul,Nat.one_mul]; omega
    rw [coord,clash] at red
    contradiction

theorem excludes_4_16 (r : Nat → Bool) (hits : Hits r) (ending : r 276=false) :
    ¬HasBoundaryRow r 4 16 := by
  intro ray
  have red : r 276=true := next_red r hits ray (by decide) (by decide)
  rw [ending] at red
  contradiction

theorem excludes_5_16 (r : Nat → Bool) (hits : Hits r) (ending : r 277=false) :
    ¬HasBoundaryRow r 5 16 := by
  intro ray
  have red : r 277=true := next_red r hits ray (by decide) (by decide)
  rw [ending] at red
  contradiction

theorem blocks_6_8 (r : Nat → Bool) (hits : Hits r) (ray : HasBoundaryRow r 6 8) :
    r 6=true ∧ r 142=true :=
  ⟨ray.2.2.2.2.1,next_red r hits ray (by decide) (by decide)⟩
end Green17Private

namespace Green17ThinCanonical
open Green17Private Green17Dyadic

theorem geometric_ray_exclusions (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (last : r (Fin.ofNat 278 277)=false) (penult : r (Fin.ofNat 278 276)=false) :
    (¬HasBoundaryRow (extend139 r) 4 16) ∧ (¬HasBoundaryRow (extend139 r) 5 16) ∧
    (HasBoundaryRow (extend139 r) 6 8 → Conclusion r) := by
  have hits : Hits (extend139 r) := (original139 r hr hb).hit
  refine ⟨excludes_4_16 _ hits penult,excludes_5_16 _ hits last,?_⟩
  intro ray
  obtain ⟨first,second⟩ := blocks_6_8 _ hits ray
  refine ⟨⟨136,by decide⟩,by decide,?_⟩
  intro t
  have opt : t.val=0 ∨ t.val=1 := by omega
  rcases opt with y|y
  · change r (Fin.ofNat 278 (278-(2-t.val)*136))=true
    rw [y]
    exact first
  · change r (Fin.ofNat 278 (278-(2-t.val)*136))=true
    rw [y]
    exact second

#print axioms Green17Private.next_red
#print axioms geometric_ray_exclusions
end Green17ThinCanonical

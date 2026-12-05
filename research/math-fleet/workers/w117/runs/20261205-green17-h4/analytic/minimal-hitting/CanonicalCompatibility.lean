import RayCompatibility
import BoundaryRows

/-! Registered Green14 H4 reduced to the arithmetic-compatible pairs of boundary progressions. -/
namespace Green17ThinCanonical
open Green17Private Green17Dyadic

def H4CompatibleBoundaryRows : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    16≤(redPoints r).card → (redPoints r).card≤140 →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) →
    (∃ p d q e : Nat, 2≤q ∧ HasBoundaryRow (extend139 r) p d ∧
      HasBoundaryRow (reverse278 (extend139 r)) q e ∧ Compatible p d q e) → Conclusion r

theorem h4_iff_compatible_boundary_rows :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4CompatibleBoundaryRows := by
  constructor
  · intro h r hr hb lo hi last penult tail _
    exact h r hr hb lo hi last penult tail
  · intro h
    apply h4_iff_boundary_rows.mpr
    intro r hr hb lo hi last penult tail rays
    apply Classical.byContradiction
    intro missing
    obtain ⟨p,d,q,e,qpos,lc,rc⟩ := rays
    have blocked (k : Nat) (pos : 0<k) (room : k≤139)
        (a : extend139 r (278-2*k)=true) (b : extend139 r (278-k)=true) : False := by
      apply missing
      refine ⟨⟨k,by omega⟩,pos,?_⟩
      intro t
      change extend139 r (278-(2-t.val)*k)=true
      have opt : t.val=0 ∨ t.val=1 := by omega
      rcases opt with z|z
      · simpa only [z,Nat.sub_zero] using a
      · simpa only [z,Nat.reduceSub,Nat.one_mul] using b
    have necessary := compatible_of_geometry (extend139 r) (original139 r hr hb) lc rc blocked
    exact missing (h r hr hb lo hi last penult tail ⟨p,d,q,e,qpos,lc,rc,necessary⟩)

#print axioms h4_iff_compatible_boundary_rows
end Green17ThinCanonical

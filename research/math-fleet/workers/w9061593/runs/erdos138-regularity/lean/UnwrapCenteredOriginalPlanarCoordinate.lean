import EntireRebasedRectangleLift
import NestedOriginalPhysicalStep

namespace E138Regularity.PhysicalProbeSampling
open E138Regularity.Higher

/-- Center the original interval after the offset 2J in an auxiliary
prime between 24J and 48J. Every positive chart step fits the omitted
coordinate. A single genuine central mark guarantees that the entire
child coordinate unwraps without crossing the auxiliary field boundary. -/
theorem unwrap_centered_original_planar_coordinate {P J K W : ℕ} [NeZero P]
    (jp : 0<J) (hostLo : 24*J≤P) (hostHi : P≤48*J) (kp : 0<K) (width : W≤2*K)
    (a q : ZMod P) (nz : q≠0) (drift : 48*(q.val*K)≤P)
    (seed : Fin W) (lo : 2*J≤(a+q*(seed.val:ZMod P)).val)
    (hi : (a+q*(seed.val:ZMod P)).val<4*J) :
    0<q.val ∧ q.val*K≤J ∧ ∃ b : ℕ, (b:ZMod P)=a ∧ ∀ k : Fin W,
      b+k.val*q.val<P ∧ (a+q*(k.val:ZMod P)).val=b+k.val*q.val := by
  have present : 0<q.val := Nat.pos_of_ne_zero (fun e => nz (by
    rw [←ZMod.natCast_zmod_val q,e,Nat.cast_zero]))
  have fits : q.val*K≤J := by omega
  have span (k : Fin W) : k.val*q.val≤2*J := calc
    _ ≤ (2*K)*q.val := Nat.mul_le_mul_right _ (k.isLt.le.trans width)
    _ = 2*(q.val*K) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ fits
  have room : (a+(q.val:ZMod P)*(seed.val:ZMod P)).val+2*J<P := by
    rw [ZMod.natCast_zmod_val]; omega
  obtain ⟨b,base,all⟩ := lift_entire_child_from_interior a seed (le_rfl : P≤P) span
    (by simpa only [ZMod.natCast_zmod_val] using lo) room
  exact ⟨present,fits,b,base,fun k => by simpa only [ZMod.natCast_zmod_val] using all k⟩

/-- Transport the unwrapped child index directly back into the original
prime. The intercept may lie outside the old index interval, while the
identity at each retained genuine parent index is exact. -/
theorem centered_original_physical_coordinate {p J b r i n : ℕ}
    (a q : ZMod p) (lift : b+i*r=2*J+n) :
    a+q*(n:ZMod p)=(a+q*((b:ZMod p)-(2*J:ℕ)))+(q*(r:ZMod p))*(i:ZMod p) := by
  have eq := congrArg (fun t : ℕ => (t:ZMod p)) lift
  push_cast at eq ⊢
  linear_combination -q*eq

end E138Regularity.PhysicalProbeSampling

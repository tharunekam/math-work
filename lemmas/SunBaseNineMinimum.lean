import lemmas.SunBaseNineMovingCover
import lemmas.Channel3125Represented

/-! From a simultaneous CRT witness to its exact minimum second root. -/
namespace SunBaseNine.Minimum

open CoverBudget
open SunChannel3125

/-- A bounded CRT witness realizes the minimum exactly. The only
possible smaller channel from the earlier finite obstruction is eliminated
by the entire base-nine exponent cover. -/
theorem of_coordinates (E x y : Nat) (small : T+x^2+y^2 < 9^E)
    (progression : (T+x^2+y^2)%M=C%M)
    (stationary : (T+x^2+y^2)%121=(62500+9^4+11)%121)
    (stops : ∀ r : ActiveRow, Budget.Stops (rowChain r) E (Budget.cutoff (rowChain r) E))
    (targets : ∀ (r : ActiveRow) i, i<Budget.cutoff (rowChain r) E+2 →
      (T+x^2+y^2)%MovingCover.modulus r i=MovingCover.target r i%MovingCover.modulus r i) :
    (T+x^2+y^2)%8=7 ∧ IsLeastSecond (T+x^2+y^2) 3125 := by
  let n := T+x^2+y^2
  have remn : n%M=C := progression.trans (Nat.mod_eq_of_lt (by decide : C<M))
  have indexed : value (n/M) = n := by
    unfold value
    rw [← remn, Nat.mod_add_div]
  have h7 := value_mod8 (n/M)
  rw [indexed] at h7
  refine ⟨h7, ⟨0,0,0,5,x,y,rfl,rfl⟩, ?_⟩
  rintro u ⟨a,b,c,d,i,j,eqn,rfl⟩
  apply Nat.le_of_not_lt
  intro hlt
  have hrepr : value (n/M) = (2^a*3^b)^2+(2^c*5^d)^2+i^2+j^2 := indexed.trans eqn
  obtain ⟨e,z,w,exceptional⟩ := (below_3125_iff (n/M)).mp ⟨a,b,c,d,i,j,hrepr,hlt⟩
  rw [indexed] at exceptional
  exact MovingCover.cover_excludes E n small stops stationary targets
    ⟨e,z,w,by simpa only [Nat.add_comm (9^e) 62500] using exceptional⟩

#print axioms of_coordinates
end SunBaseNine.Minimum

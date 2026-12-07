prelude
import RaySpacing
import ActualSingletonStrips

namespace Rule30PinnedFrontier
open Rule30FirstDifference (cell)
open Rule30UniformRays (ray anti spec)
open Rule30LeftSeed (physical physical_rule)

theorem singleton : Rule30DyadicAnd.Seed (physical 1) := by
  intro i
  change Rule30Packed.read 1 (i+(0:Int))=decide (i=0)
  simpa only [Int.add_zero] using Rule30Packed.read_singleton i

noncomputable def actual (r : Nat) := ray (physical 1) singleton (physical_rule 1) r

private theorem least (r j : Nat)
    (agree : ∀i,i<j → cell (physical 1) i (2^r)=cell (physical 1) i 0)
    (diff : cell (physical 1) j (2^r)≠cell (physical 1) j 0) :
    actual r=j := by
  by_cases small : actual r<j
  · have a:=anti (physical 1) singleton (physical_rule 1) r 0
    change cell (physical 1) (actual r) (0+2^r)= !cell (physical 1) (actual r) 0 at a
    rw [Nat.zero_add,agree _ small] at a
    have no (w : Bool) : w≠ !w := by cases w <;> decide
    exact False.elim (no _ a)
  · by_cases eq : actual r=j
    · exact eq
    · have gt:j<actual r:=by omega
      have z:=(spec (physical 1) singleton (physical_rule 1) r).2.2.2 j gt 0
      rw [Nat.zero_add] at z
      exact False.elim (diff z)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem pin8 :
    (∀ i:Fin 24,cell (physical 1) i.val 256=cell (physical 1) i.val 0) ∧
    cell (physical 1) 24 256≠cell (physical 1) 24 0 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem pin9 :
    (∀ i:Fin 25,cell (physical 1) i.val 512=cell (physical 1) i.val 0) ∧
    cell (physical 1) 25 512≠cell (physical 1) 25 0 := by decide +kernel

theorem at_eight : actual 8=24 :=
  least 8 24 (fun i hi=>pin8.1 ⟨i,hi⟩) pin8.2

theorem at_nine : actual 9=25 :=
  least 9 25 (fun i hi=>pin9.1 ⟨i,hi⟩) pin9.2

/-- From two checked singleton rows and the dyadic Newton restart, the first coordinate
flipping after 2^s ticks is at least 2s+7 on every scale from 9 through 264. -/
theorem through_264 (s : Nat) (lo : 9≤s) (hi : s≤264) : 2*s+7≤actual s := by
  have a:=at_eight
  have b:=at_nine
  have unit : actual 9=actual 8+1:=by omega
  have h:=Rule30RaySpacing.after_unit (physical 1) singleton (physical_rule 1) 8 unit (s-9)
    (show s-9<256 by omega)
  change actual 9+2*(s-9)≤actual (9+(s-9)) at h
  rw [show 9+(s-9)=s by omega] at h
  omega

end Rule30PinnedFrontier
#print axioms Rule30PinnedFrontier.at_eight
#print axioms Rule30PinnedFrontier.at_nine
#print axioms Rule30PinnedFrontier.through_264

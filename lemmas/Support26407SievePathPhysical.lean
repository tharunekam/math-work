prelude
import Support26407SievePath
import Support26407FactorForms
import Support26407SieveBox
import Support26407SieveComposite

namespace Support26407SievePath
open Support26407DirectMasks Support26407PackingRows Support26407PackingPhysical
open Support26407FactorSupport Support26407PackingLedger Support26407SieveBox
open Support26407ChainStep Support26407ChainGeometry Support26407PackingCosts
open Force8191Euler Repeated41TailRows

abbrev known (arm : Arm) (V : List Nat) := core arm (actual arm V)
abbrev outside (arm : Arm) (V : List Nat) := remainder V (known arm V)

def cutoff (K : List Nat) := min (minPrime K) 250000

/-- Inputs of the recursive search for the actual membership mask. -/
def search (arm : Arm) (V : List Nat) : Search :=
  let K := known arm V
  let A := unusedAnchors K
  let M := cutoff K
  ⟨A,Support26407ChainMultipliers.enumerate A 52 10 M,M,
    forbidden arm V,Support26407SieveComposite.certifiedComposite⟩

/-- Any actual outside supplier path is covered at every depth by the
26407 continuation search. Both prime survival and the finite multiplier
table follow from the physical support and the exact integer cutoff. -/
theorem covered (arm : Arm) {V : List Nat} (laws : Laws V (known arm V) (outside arm V))
    (base : anchors arm ⊆ V) (lower : ∀ p ∈ outside arm V, minPrime (known arm V) < p)
    (ordinary : ∀ t ∈ V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (simple : ∀ p ∈ V, ∀ t ∈ V, ¬ t*t ∣ p+1)
    {u v : Nat} (hu : 0 < u) (hv : 0 < v)
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod)
    (d : Nat) {q : Nat} {tail : List Nat} (inside : q::tail ⊆ outside arm V)
    (steps : SupplierSteps q tail) :
    Covered (search arm V) d (root (search arm V) (known arm V) q) tail := by
  have pos : ∀ p ∈ V, 0 < p := fun p hp =>
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (ordinary p hp).1.1
  have big : ∀ p ∈ outside arm V, 5 < p := fun p hp =>
    Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 5 < 18128) (Nat.le_max_left ..)) (lower p hp)
  have floor : ∀ p ∈ outside arm V, cutoff (known arm V) < p := fun p hp =>
    Nat.lt_of_le_of_lt (Nat.min_le_left ..) (lower p hp)
  apply covered_of_local (search arm V) d laws hu hv pos balance _ _ _ _ _ inside steps
  · exact fun p hp => Nat.lt_trans (by decide : 1 < 5) (big p hp)
  · exact fun _ h => core_mem laws (mem_unused.mp h).1
  · exact fun p hp => ((outside_fields arm V laws.nodup base).2 p hp).2
  · exact fun p hp => Support26407SieveComposite.prime_survives
      (ordinary p (outside_mem laws hp)).1 (big p hp)
  · intro q hq p hp k hk cut edge
    have qp := pos q (outside_mem laws hq)
    have kp : 0 < k := by omega
    have qp := Nat.mul_pos kp qp
    exact Support26407FactorForms.multiplier_listed laws ordinary simple hq hp
      (by omega) kp cut (Nat.min_le_right ..) floor

/-- All outside vertices on the physical path are charged to its computed
price, including the unrestricted tail at a cutoff or depth boundary. -/
theorem path_price (arm : Arm) {V : List Nat} (laws : Laws V (known arm V) (outside arm V))
    (base : anchors arm ⊆ V) (lower : ∀ p ∈ outside arm V, minPrime (known arm V) < p)
    (ordinary : ∀ t ∈ V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (simple : ∀ p ∈ V, ∀ t ∈ V, ¬ t*t ∣ p+1)
    {u v : Nat} (hu : 0 < u) (hv : 0 < v)
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod)
    (d : Nat) {q : Nat} {tail : List Nat} (inside : q::tail ⊆ outside arm V)
    (steps : SupplierSteps q tail) :
    mass (cost (outside arm V)) (q::tail) ≤ price (search arm V) d
      (root (search arm V) (known arm V) q) * denominator (outside arm V) := by
  have big := (ordinary q (outside_mem laws (inside (List.mem_cons_self ..)))).1.1
  exact price_sound (search arm V) d (outside arm V) (s:=root (search arm V) (known arm V) q) big inside (covered arm laws base lower ordinary simple hu hv balance d inside steps)

#print axioms covered
#print axioms path_price
end Support26407SievePath

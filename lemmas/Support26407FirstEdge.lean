prelude
import Support26407FactorForms
import Support26407ChainRectangle
import Support26407PackingRemainder

namespace Support26407FirstEdge
open Force8191Euler Support26407FactorSupport Support26407PackingPhysical
open Support26407ChainGeometry Support26407PackingMass Support26407PackingCosts Repeated41TailRows

/-- Arithmetic checks on the first supplier, with the given (possibly reduced)
Euler numerator and denominator of the core. -/
def Pass (rn rd floor : Nat) (banned : List Nat) (q k : Nat) : Prop :=
  let p := k*q-1
  2 ≤ k ∧ k%2=0 ∧ floor < p ∧ p ∉ banned ∧ PrimeDivisors p ∧
    (p+1)*(rn*(q+1)) < 2*(rd*q)*p

/-- Excluding all earlier multipliers reduces the geometric charge on every
vertex after the root. The actual tail can have arbitrary length. -/
theorem cap_of_bounds {out : List Nat} {q n : Nat} {later : List Nat} (hq : 1 < q)
    (hn : 2 ≤ n) (inside : q::later ⊆ out) (steps : SupplierSteps q later)
    (lower : ∀ p ∈ out, ∀ k, 2 ≤ k → p=k*q-1 → n ≤ k) :
    mass (cost out) (q::later) ≤
      (ceilUnits L (q-1) + ceilUnits (2*L) (n*q-2))*denominator out := by
  have base := root_charge hq (inside (List.mem_cons_self ..))
  rw [Nat.add_mul]
  cases later with
  | nil =>
    change cost out q + 0 ≤ _
    exact Nat.add_le_add base (Nat.zero_le _)
  | cons p later =>
    obtain ⟨⟨k,hk,edge⟩,rest⟩ := steps
    have inner : p::later ⊆ out := fun _ h => inside (List.mem_cons_of_mem _ h)
    have bound := lower p (inner (List.mem_cons_self ..)) k hk edge
    have first := Nat.mul_le_mul_right q bound
    have positive : 2*2 ≤ n*q := Nat.mul_le_mul hn hq
    have hp : 1 < p := by omega
    have geo := unrestricted hp inner rest
    have mono : ceilUnits (2*L) (p-1) ≤ ceilUnits (2*L) (n*q-2) := by
      apply Support26407ChainRectangle.ceil_le_of_cover (Nat.sub_pos_of_lt hp)
      exact Nat.le_trans (ceil_cover (2*L) (by omega : 0<n*q-2))
        (Nat.mul_le_mul_right _ (by omega))
    change cost out q + mass (cost out) (p::later) ≤ _
    exact Nat.add_le_add base (Nat.le_trans geo (Nat.mul_le_mul_right _ mono))

/-- The actual first supplier passes the arithmetic checks. The strict Euler
inequality comes from the exact prefix consisting of the core and both vertices. -/
theorem actual_pass {V K out banned : List Nat} (laws : Laws V K out)
    (ordinary : ∀ p ∈ V, PrimeDivisors p ∧ p≠2 ∧ p≠41)
    {floor u v rn rd g : Nat} (below : ∀ p ∈ out, floor < p)
    (allowed : ∀ p ∈ out, p ∉ banned)
    (hu : 0<u) (hv : 0<v) (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod)
    (hg : 0<g) (num : eulerNum K=rn*g) (den : K.prod=rd*g)
    {q p k : Nat} (hq : q∈out) (hp : p∈out) (hk : 2≤k) (edge : p=k*q-1) :
    Pass rn rd floor banned q k := by
  obtain ⟨pq,q2,_⟩ := ordinary q (outside_mem laws hq)
  obtain ⟨pp,p2,_⟩ := ordinary p (outside_mem laws hp)
  have big := pq.1
  have size := Nat.mul_le_mul_right q hk
  have lt : q < p := by omega
  have eq : p+1=k*q := by omega
  have op := Support26407FactorForms.odd_prime pp p2
  have oq := Support26407FactorForms.odd_prime pq q2
  have even : (p+1)%2=0 := by omega
  rw [eq,Nat.mul_mod,oq,Nat.mul_one,Nat.mod_mod] at even
  have inV : [q,p] ⊆ out := by simpa using And.intro hq hp
  have nd : [q,p].Nodup := by simp [Nat.ne_of_lt lt]
  let remaining := remainder out [q,p]
  have parts : V.Perm ((K++[q,p])++remaining) := by
    simpa only [List.append_assoc] using laws.parts.trans (List.Perm.append_left K (split out [q,p] nd inV))
  have pos : ∀ t∈V, 0<t := fun t ht => Nat.lt_of_lt_of_le (by decide : 0<2) (ordinary t ht).1.1
  have strict := Support26407PackingFloor.strict_core hu hv V (K++[q,p]) remaining pos parts balance
  have nums : eulerNum (K++[q,p]) = eulerNum K*((q+1)*(p+1)) := by simp [eulerNum,List.prod_append]
  have dens : (K++[q,p]).prod = K.prod*(q*p) := by simp [List.prod_append]
  rw [nums,dens,num,den] at strict
  have cross : (p+1)*(rn*(q+1)) < 2*(rd*q)*p := (Nat.mul_lt_mul_right hg).mp (by
    calc
      (p+1)*(rn*(q+1))*g = rn*g*((q+1)*(p+1)) := by ac_rfl
      _ < 2*(rd*g*(q*p)) := strict
      _ = 2*(rd*q)*p*g := by ac_rfl)
  unfold Pass
  rw [← edge]
  exact ⟨hk,even,below p hp,allowed p hp,pp,cross⟩

/-- Arithmetic certificates for a lower bound on the first supplier multiplier
give an upper bound on the entire chain, in the common denominator. -/
theorem cap {V K out banned : List Nat} (laws : Laws V K out)
    (ordinary : ∀ p ∈ V, PrimeDivisors p ∧ p≠2 ∧ p≠41)
    {floor u v rn rd g : Nat} (below : ∀ p ∈ out, floor < p) (allowed : ∀ p ∈ out, p ∉ banned)
    (hu : 0<u) (hv : 0<v) (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod)
    (hg : 0<g) (num : eulerNum K=rn*g) (den : K.prod=rd*g)
    {q n : Nat} {later : List Nat} (hn : 2≤n) (inside : q::later ⊆ out) (steps : SupplierSteps q later)
    (lower : ∀ k, Pass rn rd floor banned q k → n≤k) :
    mass (cost out) (q::later) ≤
      (ceilUnits L (q-1) + ceilUnits (2*L) (n*q-2))*denominator out := by
  have hq := inside (List.mem_cons_self ..)
  apply cap_of_bounds (ordinary q (outside_mem laws hq)).1.1 hn inside steps
  exact fun _ hp k hk edge => lower k (actual_pass laws ordinary below allowed hu hv balance hg num den hq hp hk edge)

#print axioms cap_of_bounds
#print axioms actual_pass
#print axioms cap
end Support26407FirstEdge

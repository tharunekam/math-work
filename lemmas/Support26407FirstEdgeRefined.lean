prelude
import Support26407FirstEdge

namespace Support26407FirstEdge
open Force8191Euler Support26407FactorSupport Support26407PackingLedger
open Support26407ChainGeometry Support26407PackingMass Support26407PackingCosts Repeated41TailRows

/-- In addition to the arithmetic checks, no ordinary anchor charged to the
root can divide the first multiplier. A small multiplier also lies in the
finite enumeration of squarefree anchor products and exceptional powers. -/
def RefinedPass (rn rd floor : Nat) (banned A : List Nat) (q k : Nat) : Prop :=
  Pass rn rd floor banned q k ∧
    (∀ t ∈ A, t ∣ q+1 → ¬ t ∣ k) ∧
    (k ≤ min floor 250000 →
      k ∈ Support26407ChainMultipliers.enumerate A 52 10 (min floor 250000))

theorem actual_refined {V K out banned : List Nat} (laws : Laws V K out)
    (ordinary : ∀ p ∈ V, PrimeDivisors p ∧ p≠2 ∧ p≠41)
    (simple : ∀ p ∈ V, ∀ t ∈ V, ¬ t*t ∣ p+1)
    {floor u v rn rd g : Nat} (below : ∀ p ∈ out, floor < p) (allowed : ∀ p ∈ out, p ∉ banned)
    (hu : 0<u) (hv : 0<v) (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod)
    (hg : 0<g) (num : eulerNum K=rn*g) (den : K.prod=rd*g)
    {q p k : Nat} (hq : q∈out) (hp : p∈out) (hk : 2≤k) (edge : p=k*q-1) :
    RefinedPass rn rd floor banned (unusedAnchors K) q k := by
  have qv := outside_mem laws hq
  have pv := outside_mem laws hp
  have qbig := (ordinary q qv).1.1
  have size := Nat.mul_le_mul_right q hk
  have lt : q<p := by omega
  have eq : p+1=k*q := by omega
  have dv : k∣p+1 := ⟨q,eq⟩
  refine ⟨actual_pass laws ordinary below allowed hu hv balance hg num den hq hp hk edge,?_,?_⟩
  · intro t ht dq dk
    exact (Nat.ne_of_lt lt) (laws.unique t (core_mem laws (mem_unused.mp ht).1) q qv p pv dq (Nat.dvd_trans dk dv))
  · intro cut
    exact Support26407FactorForms.multiplier_listed laws ordinary simple hq hp eq (by omega) cut
      (Nat.min_le_right ..) (fun t ht => Nat.lt_of_le_of_lt (Nat.min_le_left ..) (below t ht))

theorem cap_refined {V K out banned : List Nat} (laws : Laws V K out)
    (ordinary : ∀ p ∈ V, PrimeDivisors p ∧ p≠2 ∧ p≠41)
    (simple : ∀ p ∈ V, ∀ t ∈ V, ¬ t*t ∣ p+1)
    {floor u v rn rd g : Nat} (below : ∀ p ∈ out, floor < p) (allowed : ∀ p ∈ out, p ∉ banned)
    (hu : 0<u) (hv : 0<v) (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod)
    (hg : 0<g) (num : eulerNum K=rn*g) (den : K.prod=rd*g)
    {q n : Nat} {later : List Nat} (hn : 2≤n) (inside : q::later ⊆ out) (steps : SupplierSteps q later)
    (lower : ∀ k, RefinedPass rn rd floor banned (unusedAnchors K) q k → n≤k) :
    mass (cost out) (q::later) ≤
      (ceilUnits L (q-1) + ceilUnits (2*L) (n*q-2))*denominator out := by
  have hq := inside (List.mem_cons_self ..)
  apply cap_of_bounds (ordinary q (outside_mem laws hq)).1.1 hn inside steps
  exact fun _ hp k hk e => lower k (actual_refined laws ordinary simple below allowed hu hv balance hg num den hq hp hk e)

/-- If each unused anchor is used at the root or larger than the first
multiplier, a below-floor physical multiplier has only the two exceptional
prime factors. Its binary exponent is positive. -/
theorem pure_small {V K out : List Nat} (laws : Laws V K out)
    (ordinary : ∀ p ∈ V, PrimeDivisors p ∧ p≠2 ∧ p≠41)
    {q p k floor : Nat} (hq : q∈out) (hp : p∈out) (hk : 2≤k) (edge : p=k*q-1)
    (below : ∀ p ∈ out, floor < p) (cut : k ≤ floor)
    (unavailable : ∀ t ∈ unusedAnchors K, t ∣ q+1 ∨ k<t) :
    ∃ a b : Nat, 0<a ∧ k=2^a*41^b := by
  have qv := outside_mem laws hq
  have pv := outside_mem laws hp
  obtain ⟨pq,q2,_⟩ := ordinary q qv
  obtain ⟨pp,p2,_⟩ := ordinary p pv
  have qbig := pq.1
  have size := Nat.mul_le_mul_right q hk
  have lt : q<p := by omega
  have eq : p+1=k*q := by omega
  have dv : k∣p+1 := ⟨q,eq⟩
  have kp : 0<k := by omega
  obtain ⟨a,b,form⟩ := Support26407FactorArithmetic.pure k kp (by
    intro t prime divides
    by_cases t2 : t=2
    · exact Or.inl t2
    by_cases t41 : t=41
    · exact Or.inr t41
    have anchor := small_multiplier_anchor laws hp dv kp cut below t prime divides t2 t41
    rcases unavailable t anchor with used | large
    · exact False.elim ((Nat.ne_of_lt lt) (laws.unique t (core_mem laws (mem_unused.mp anchor).1)
        q qv p pv used (Nat.dvd_trans divides dv)))
    · exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_dvd kp divides)) large))
  have op := Support26407FactorForms.odd_prime pp p2
  have oq := Support26407FactorForms.odd_prime pq q2
  have even : (p+1)%2=0 := by omega
  rw [eq,Nat.mul_mod,oq,Nat.mul_one,Nat.mod_mod] at even
  exact ⟨a,b,Support26407FactorForms.binary_positive (t:=1) even (by decide) (by simpa using form),form⟩

#print axioms actual_refined
#print axioms cap_refined
#print axioms pure_small
end Support26407FirstEdge

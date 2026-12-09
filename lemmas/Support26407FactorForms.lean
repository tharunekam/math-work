prelude
import Support26407FactorSupportRows
import Support26407FactorArithmetic
import Support26407FreeApplication
import Support26407ChainMultipliers

namespace Support26407FactorForms
open Force8191Euler Support26407PackingMass Support26407PackingCosts
open Support26407FactorSupport Support26407PackingLedger Support26407ForestPhysical
open Repeated41TailRows

def selected (A : List Nat) (n : Nat) := A.filter (fun t => n%t == 0)

theorem odd_prime {p : Nat} (prime : PrimeDivisors p) (different : p≠2) : p%2=1 := by
  by_cases even : p%2=0
  · rcases prime.2 _ (Nat.dvd_of_mod_eq_zero even) with h | h <;> omega
  · omega

theorem odd_product (A : List Nat) (odd : ∀ t∈A, t%2=1) : A.prod%2=1 := by
  induction A with
  | nil => decide
  | cons p qs ih =>
    have head := odd p (List.mem_cons_self ..)
    have tail := ih (fun t ht => odd t (List.mem_cons_of_mem _ ht))
    rw [List.prod_cons,Nat.mul_mod,head,tail]

theorem binary_positive {n a b t : Nat} (even : n%2=0) (odd : t%2=1)
    (form : n=2^a*41^b*t) : 0<a := by
  by_cases z : a=0
  · have h : 41^b%2=1 := by rw [Nat.pow_mod]; simp
    rw [z,Nat.pow_zero,Nat.one_mul] at form
    rw [form,Nat.mul_mod,h,odd] at even
    omega
  · omega

/-- Remove the former free-leaf factorization premise from the 1217-unit exterior bound. -/
theorem free_tail {V K out : List Nat} (laws : Laws V K out)
    {free : List (List Nat)} {paid : List (Nat × List Nat)}
    (physical : PhysicalChains out (unusedAnchors K) free paid)
    (ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41) :
    ∃ coords : Nat → Nat × Nat, (∀ q ∈ heads free, q+1 = 2^(coords q).1*41^(coords q).2) ∧
      mass (cost out) free.flatten ≤ mass (cost out)
        (free.filter (Support26407FreeApplication.inBox coords)).flatten + 1217*denominator out := by
  apply Support26407FreeApplication.from_leaf_factorizations physical
    (List.nodup_append.mp (laws.parts.nodup_iff.mp laws.nodup)).2.1
  · intro p hp
    obtain ⟨prime,h2,_⟩ := ordinary p (outside_mem laws hp)
    have lower := prime.1
    omega
  · intro p hp
    obtain ⟨prime,h2,_⟩ := ordinary p (outside_mem laws hp)
    exact odd_prime prime h2
  · intro q hq
    exact Support26407FactorArithmetic.pure (q+1) (Nat.succ_pos q)
      (free_head_primes laws physical hq)

/-- An even divisor of an actual successor has its unique squarefree ordinary
part given by filtering the unused core anchors themselves. -/
theorem even_form {V K out : List Nat} (laws : Laws V K out)
    (ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (simple : ∀ p∈V, ∀ t∈V, ¬ t*t ∣ p+1) {p n : Nat} (hp : p∈out)
    (pos : 0<n) (even : n%2=0) (edge : n∣p+1)
    (support : ∀ t, PrimeDivisors t → t∣n → t≠2 → t≠41 → t∈unusedAnchors K) :
    ∃ a b : Nat, 0<a ∧ n=2^a*41^b*(selected (unusedAnchors K) n).prod := by
  obtain ⟨nd,pr⟩ := unused_fields laws ordinary
  obtain ⟨a,b,form⟩ := Support26407FactorArithmetic.factor n (unusedAnchors K) pos nd
    (fun t ht => (pr t ht).1) support (fun t ht sq => simple p (outside_mem laws hp) t
      (core_mem laws (mem_unused.mp ht).1) (Nat.dvd_trans sq edge))
  refine ⟨a,b,binary_positive even (odd_product _ (fun t ht => ?_)) form,form⟩
  obtain ⟨prime,ne,_⟩ := pr t (List.mem_filter.mp ht).1
  exact odd_prime prime ne

theorem leaf_form {V K out : List Nat} (laws : Laws V K out)
    (ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (simple : ∀ p∈V, ∀ t∈V, ¬ t*t ∣ p+1) {p : Nat} (hp : p∈out)
    (leaf : ∀ t∈out, ¬ t∣p+1) :
    ∃ a b : Nat, 0<a ∧ p+1=2^a*41^b*(selected (unusedAnchors K) (p+1)).prod := by
  obtain ⟨prime,h2,_⟩ := ordinary p (outside_mem laws hp)
  have odd := odd_prime prime h2
  exact even_form laws ordinary simple hp (Nat.succ_pos _) (by omega) (Nat.dvd_refl _)
    (leaf_anchor laws hp leaf)

/-- The bounded multiplier of every physical edge belongs to the published
52-by-10 finite list without assuming a factorization or a list-membership oracle. -/
theorem multiplier_listed {V K out : List Nat} (laws : Laws V K out)
    (ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (simple : ∀ p∈V, ∀ t∈V, ¬ t*t ∣ p+1) {q p k M : Nat} (hq : q∈out) (hp : p∈out)
    (edge : p+1=k*q) (positive : 0<k) (cut : k≤M) (bound : M≤250000)
    (floor : ∀ t∈out, M<t) :
    k ∈ Support26407ChainMultipliers.enumerate (unusedAnchors K) 52 10 M := by
  obtain ⟨pp,p2,_⟩ := ordinary p (outside_mem laws hp)
  obtain ⟨pq,q2,_⟩ := ordinary q (outside_mem laws hq)
  have op := odd_prime pp p2
  have oq := odd_prime pq q2
  have even : (p+1)%2=0 := by omega
  rw [edge,Nat.mul_mod,oq,Nat.mul_one,Nat.mod_mod] at even
  have divides : k∣p+1 := ⟨q,edge⟩
  obtain ⟨a,b,nz,form⟩ := even_form laws ordinary simple hp positive even divides
    (small_multiplier_anchor laws hp divides positive cut floor)
  apply Support26407ChainMultipliers.listed_26407 (xs:=selected (unusedAnchors K) k)
    List.filter_sublist _ nz form cut bound
  intro t ht
  have v := ordinary t (core_mem laws (mem_unused.mp (List.mem_filter.mp ht).1).1)
  exact Nat.lt_of_lt_of_le (by decide : 0<2) v.1.1

#print axioms free_tail
#print axioms leaf_form
#print axioms multiplier_listed
end Support26407FactorForms

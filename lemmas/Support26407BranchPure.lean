prelude
import Support26407FirstEdgeRefined

namespace Support26407BranchPure
open Support26407FactorSupport Support26407PackingLedger Repeated41TailRows

private theorem powers {k a b : Nat} (hk : k<128) (ha : 0<a) (form : k=2^a*41^b) :
    k ∈ [2,4,8,16,32,64,82] := by
  have twoPos : 0 < 2^a := Nat.pow_pos_iff.mpr (Or.inl (by decide))
  have fortyPos : 0 < 41^b := Nat.pow_pos_iff.mpr (Or.inl (by decide))
  have ta : 2^a ≤ k := form ▸ Nat.le_mul_of_pos_right _ fortyPos
  have tb : 41^b ≤ k := form ▸ Nat.le_mul_of_pos_left _ twoPos
  have a7 : a<7 := by
    apply Nat.lt_of_not_ge
    intro h
    have v := Nat.pow_le_pow_right (n:=2) (by decide) h
    omega
  have b2 : b<2 := by
    apply Nat.lt_of_not_ge
    intro h
    have v := Nat.pow_le_pow_right (n:=41) (by decide) h
    omega
  have grid : ∀ i ∈ List.range 7, ∀ j ∈ List.range 2, 0<i → 2^i*41^j<128 →
      2^i*41^j ∈ ([2,4,8,16,32,64,82] : List Nat) := by decide +kernel
  rw [form] at hk ⊢
  exact grid a (List.mem_range.mpr a7) b (List.mem_range.mpr b2) ha hk

/-- A below-floor first multiplier below 128 can only use exceptional
primes when all unused ordinary core anchors are at least 128. -/
theorem whitelist {V K out : List Nat} (laws : Laws V K out)
    (ordinary : ∀ p ∈ V, PrimeDivisors p ∧ p≠2 ∧ p≠41)
    {q p k floor : Nat} (hq : q∈out) (hp : p∈out) (hk : 2≤k) (edge : p=k*q-1)
    (below : ∀ t ∈ out, floor<t) (small : k<128) (kfloor : k≤floor)
    (anchors : ∀ t ∈ unusedAnchors K, 128≤t) :
    k ∈ [2,4,8,16,32,64,82] := by
  obtain ⟨a,b,ha,form⟩ := Support26407FirstEdge.pure_small laws ordinary hq hp hk edge below kfloor
    (fun t ht => Or.inr (Nat.lt_of_lt_of_le small (anchors t ht)))
  exact powers small ha form

#print axioms whitelist
end Support26407BranchPure

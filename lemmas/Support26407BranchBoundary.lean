prelude
import Support26407BranchRows

namespace Support26407BranchConclusion
open Force8191Euler Support26407DirectMasks Support26407PackingMass Support26407PackingPhysical
open Support26407BranchPartition Repeated41TailRows
open Support26407BranchRows

/-- Splitting on the actual membership of 440532991 closes the two boundary
rows. In the present case the known core contains that prime exactly once. -/
theorem boundary (m : Nat) (hm : m=23 ∨ m=27) {V : List Nat} {u v seed : Nat}
    (key : m = actual .y V) (nd : V.Nodup) (base : anchors .y ⊆ V)
    (hu : exceptionalFloor ≤ u) (hv : exceptionalFloor ≤ v)
    (ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (child : ∀ p∈V, ∀ t, PrimeDivisors t → t≠2 → t≠41 → t∣p+1 → t∈V)
    (unique : ∀ t∈V, ∀ p∈V, ∀ w∈V, t∣p+1 → t∣w+1 → p=w)
    (seedExclusive : ∀ t∈V, t∣2^seed+1 → ∀ p∈V, ¬t∣p+1) (ha : seed%4=2)
    (simple : ∀ p∈V, ∀ t∈V, ¬t*t∣p+1)
    (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod) : False := by
  let seen := V.contains pivot
  have yes : present seen ⊆ V := by
    intro p hp
    cases h : V.contains pivot with
    | false => simp only [seen,h,present,List.not_mem_nil] at hp
    | true =>
      have eq : p=pivot := by simpa only [seen,h,present,List.mem_singleton] using hp
      exact eq ▸ List.contains_iff_mem.mp h
  have no (p : Nat) (hp : p∈absent seen) : p∉V := by
    cases h : V.contains pivot with
    | true => simp only [seen,h,absent,List.not_mem_nil] at hp
    | false =>
      have eq : p=pivot := by simpa only [seen,h,absent,List.mem_singleton] using hp
      intro hv
      have hpiv : V.contains pivot = true := List.contains_iff_mem.mpr (eq ▸ hv)
      rw [h] at hpiv
      contradiction
  have h := checked m hm seen
  have hF : 0<exceptionalFloor := by decide +kernel
  obtain ⟨laws,outside⟩ := partition .y m (present seen) (absent seen) nd base key yes no
    (core_nodup m hm seen) h.floor (Nat.lt_of_lt_of_le hF hu) (Nat.lt_of_lt_of_le hF hv)
    (fun p hp => Nat.lt_trans Nat.zero_lt_one (ordinary p hp).1.1)
    child unique seedExclusive ha balance
  exact Support26407BranchValues.exclude h laws ordinary simple outside hu hv balance

#print axioms boundary
end Support26407BranchConclusion

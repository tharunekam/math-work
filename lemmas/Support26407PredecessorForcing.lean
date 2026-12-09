prelude
import Support26407PredecessorPhysical

namespace Support26407PredecessorForcing
open Force8191Euler Repeated41TailRows Support26407PackingMass

/-- The ordinary support and exceptional factors in the repeated-41 balance. -/
structure Support (V : List Nat) (u v seed : Nat) : Prop where
  distinct : V.Nodup
  binaryFloor : exceptionalFloor≤u
  otherFloor : exceptionalFloor≤v
  ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41
  child : ∀ p∈V, ∀ t, PrimeDivisors t → t≠2 → t≠41 → t∣p+1 → t∈V
  unique : ∀ t∈V, ∀ p∈V, ∀ w∈V, t∣p+1 → t∣w+1 → p=w
  seedExclusive : ∀ t∈V, t∣2^seed+1 → ∀ p∈V, ¬t∣p+1
  binaryCongruence : seed%4=2
  squareFree : ∀ p∈V, ∀ t∈V, ¬t*t∣p+1
  balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod

theorem add_known {V K : List Nat} {q : Nat} (h : K⊆V) (hq : q∈V) : K++[q]⊆V := by
  intro t ht
  rcases List.mem_append.mp ht with old|one
  · exact h old
  · have eq := List.mem_singleton.mp one
    exact eq ▸ hq

theorem force {V K : List Nat} {u v seed t : Nat} (h : Support V u v seed)
    {r : Support26407FirstCheck.Row} {pure : Bool} (kn : K.Nodup) (known : K⊆V)
    (checked : Support26407BranchValues.Checked K (K++[t]) r pure) : t∈V := by
  by_cases member : t∈V
  · exact member
  · apply False.elim
    apply Support26407PredecessorPhysical.contradict checked h.distinct kn known _ h.binaryFloor h.otherFloor
      h.ordinary h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
    intro x hx
    simpa only [List.mem_singleton.mp hx] using member

/-- One supplementary membership test is sufficient when both arms of that
test contradict the absence of the target prime. -/
theorem force_split {V K : List Nat} {u v seed t p : Nat} (h : Support V u v seed)
    {r₀ r₁ : Support26407FirstCheck.Row} {b₀ b₁ : Bool} (kn : K.Nodup)
    (kp : (K++[p]).Nodup) (known : K⊆V)
    (absent : Support26407BranchValues.Checked K (K++[t,p]) r₀ b₀)
    (present : Support26407BranchValues.Checked (K++[p]) ((K++[p])++[t]) r₁ b₁) : t∈V := by
  by_cases split : p∈V
  · exact force h kp (add_known known split) present
  · by_cases target : t∈V
    · exact target
    · apply False.elim
      apply Support26407PredecessorPhysical.contradict absent h.distinct kn known _ h.binaryFloor h.otherFloor
        h.ordinary h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
      intro x hx
      rcases List.mem_cons.mp hx with eq|tail
      · exact eq ▸ target
      · exact (List.mem_singleton.mp tail) ▸ split

#print axioms force
#print axioms force_split
end Support26407PredecessorForcing

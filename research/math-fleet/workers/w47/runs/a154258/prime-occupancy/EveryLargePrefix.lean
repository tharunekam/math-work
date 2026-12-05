module

prelude
public import PrefixDensityCore
import Init.RCases

@[expose] public section
namespace A154258.Multiplicity.Core

/-- Quantitative witness multiplicity throughout every sufficiently large
initial segment, with a fixed absolute constant and explicit logarithmic
lower bounds on multiplicity and on both indices of every displayed witness. -/
theorem every_large_prefix (f : Nat → Nat) (hf : FibonacciLaws f) (P : Nat → Prop)
    (supply : ∀ m : Nat, 2≤m → ∃ ps : List Nat, ps.Nodup ∧ 0<ps.length ∧
      (∀ p ∈ ps, P p ∧ p≤2^m) ∧ 2^m ≤ 5*m*ps.length)
    (X : Nat) (large : 13000≤X.log2) :
    ∃ ns : List Nat, ns.Nodup ∧ X≤(2^43*20)*X.log2*ns.length ∧
      ∀ n ∈ ns, 300<n ∧ n≤X ∧ ∃ pp : List Nat, pp.Nodup ∧
        X.log2<258000*pp.length ∧ ∀ p ∈ pp, P p ∧ ∃ s t : Nat,
          X.log2<43*s ∧ X.log2<43*t ∧ 1<s ∧ 1<t ∧ f s%2=1 ∧ p+f s+f t^2=n := by
  let L := X.log2
  let N := (L-45)/42
  let m := 42*N+44
  have nlarge : 301≤N := by dsimp [N,L]; omega
  have lo : m+1≤L := by dsimp [m,N,L]; omega
  have hi : L<m+43 := by dsimp [m,N,L]; omega
  have nonzero : X≠0 := by intro h; subst X; simp at large
  have ub := (Nat.le_log2 nonzero).mp lo
  rw [Nat.pow_succ,Nat.mul_comm] at ub
  have lb := (Nat.log2_lt nonzero).mp hi
  rw [Nat.pow_add,Nat.mul_comm] at lb
  obtain ⟨ps,hpu,hpp,props,hcount⟩ := supply m (by dsimp [m]; omega)
  obtain ⟨ns,hns,hout,good⟩ := prefix_density_of_prime_supply f hf N nlarge ps hpu hpp
    (fun p hp => (props p hp).2) hcount
  refine ⟨ns,hns,?_,?_⟩
  · calc
      X ≤ 2^43*2^m := Nat.le_of_lt lb
      _ ≤ 2^43*(20*m*ns.length) := Nat.mul_le_mul_left _ hout
      _ = (2^43*20)*m*ns.length := by simp only [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2^43*20) (show m≤L by omega))
  · intro n hn
    obtain ⟨hn0,hnX,pp,hpp,hdeg,hpr⟩ := good n hn
    have hm : m<129000*pp.length := hdeg
    refine ⟨hn0,Nat.le_trans hnX ub,pp,hpp,by change L<_; dsimp [m] at *; omega,?_⟩
    intro p hp
    obtain ⟨hh,s,t,hs,ht,hs1,ht1,odd,he⟩ := hpr p hp
    refine ⟨(props p hh).1,s,t,?_,?_,hs1,ht1,odd,he⟩
    · change L<43*s
      dsimp [m] at hi
      omega
    · change L<43*t
      dsimp [m] at hi
      omega

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.every_large_prefix

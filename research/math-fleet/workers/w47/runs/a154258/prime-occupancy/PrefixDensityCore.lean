module

prelude
public import PrefixDensityBudget
import Init.RCases

@[expose] public section
namespace A154258.Multiplicity.Core

/-- At each large exponential scale a positive number times 2^m/m different
inputs have more than m/129000 different prime summands. The only argument
concerning primes is the established elementary lower count through 2^m. -/
theorem prefix_density_of_prime_supply (f : Nat → Nat) (hf : FibonacciLaws f)
    (N : Nat) (hN : 301≤N) (ps : List Nat) (hp : ps.Nodup) (hp' : 0<ps.length)
    (upper : ∀ p ∈ ps, p ≤ 2^(42*N+44))
    (supply : 2^(42*N+44) ≤ 5*(42*N+44)*ps.length) :
    ∃ ns : List Nat, ns.Nodup ∧ 2^(42*N+44) ≤ 20*(42*N+44)*ns.length ∧
      ∀ n ∈ ns, 300<n ∧ n ≤ 2*2^(42*N+44) ∧ ∃ pp : List Nat, pp.Nodup ∧
        42*N+44 < 129000*pp.length ∧ ∀ p ∈ pp, p ∈ ps ∧ ∃ s t : Nat,
          N<s ∧ N<t ∧ 1<s ∧ 1<t ∧ f s%2=1 ∧ p+f s+f t^2=n := by
  let m := 42*N+44
  let X := 2^m
  have bound : ∀ p ∈ ps, 2^(rowLimit 3 1 0 N+1)+p < 2*X+1 := by
    intro p hp
    rw [third_period_exponent]
    have hmax : p≤X := upper p hp
    change X+p<2*X+1
    omega
  have budget := prefix_incidence_budget N m X ps.length (by omega) rfl (Nat.two_pow_pos m) hp' supply
  obtain ⟨ns,hns,hcard,good⟩ := periodic_heavy_inputs f hf 3 1 0 N (2*X+1) (N/3000)
    (ps.length/4) (by decide) ps hp bound budget
  have pcount : ps.length ≤ 4*ns.length := by omega
  have count := Nat.mul_le_mul_left (5*m) pcount
  have mult : 5*m*(4*ns.length)=20*m*ns.length := by
    rw [←Nat.mul_assoc, Nat.mul_right_comm 5 m 4]
    rfl
  rw [mult] at count
  refine ⟨ns,hns,Nat.le_trans supply count,?_⟩
  intro n hn
  obtain ⟨hnr,ws,hk,hp',_,hall⟩ := good n hn
  let pp := ws.map Prod.snd
  have pts (w : Nat × Nat) (hw : w ∈ ws) : 300<n ∧ w.2 ∈ ps ∧ ∃ s t : Nat,
      N<s ∧ N<t ∧ 1<s ∧ 1<t ∧ f s%2=1 ∧ w.2+f s+f t^2=n := by
    obtain ⟨hps,i,j,hi,hj,hsi,htj,_,he⟩ := hall w hw
    have hbig := hf.lower (show 5≤1+3*i by omega)
    have hodd : f (1+3*i)%2=1 := by
      rw [Nat.add_comm 1]
      exact odd_at_three_mul_add_one f hf.one hf.recurrence _
    exact ⟨by omega,hps,_,_,hi,hj,hsi,htj,hodd,he⟩
  obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hk)
  have plen : pp.length=ws.length := List.length_map
  refine ⟨(pts w hw).1,by change n≤2*X; omega,pp,hp',by omega,?_⟩
  intro p hp
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
  exact (pts w hw).2

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.prefix_density_of_prime_supply

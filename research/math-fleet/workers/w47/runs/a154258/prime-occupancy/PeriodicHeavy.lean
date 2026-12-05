module

prelude
public import AdditiveIncidence
public import PeriodicShiftGrid
import Init.RCases

@[expose] public section
namespace A154258.Multiplicity.Core

/-- Finite incidence with explicit periodic Fibonacci index families. Each
selected input has more than k distinct prime summands and distinct shifts;
both indices in every witness exceed N and remain in their seed classes. -/
theorem periodic_heavy_inputs (f : Nat → Nat) (hf : FibonacciLaws f)
    (T s₀ t₀ N r k b : Nat) (hT : 0<T) (ps : List Nat) (hp : ps.Nodup)
    (upper : ∀ p ∈ ps, 2^(rowLimit T s₀ t₀ N+1)+p<r)
    (supply : r*k + b*(N*N) < (N*N)*ps.length) :
    ∃ ns : List Nat, ns.Nodup ∧ b<ns.length ∧ ∀ n ∈ ns, n<r ∧
      ∃ ws : List (Nat × Nat), k<ws.length ∧ (ws.map Prod.snd).Nodup ∧
      (ws.map Prod.fst).Nodup ∧ ∀ w ∈ ws, w.2 ∈ ps ∧ ∃ i j : Nat,
        N<s₀+T*i ∧ N<t₀+T*j ∧ 1<s₀+T*i ∧ 1<t₀+T*j ∧
        w.1=f (s₀+T*i)+f (t₀+T*j)^2 ∧ w.2+f (s₀+T*i)+f (t₀+T*j)^2=n := by
  obtain ⟨shifts,huniq,hlen,ht⟩ := periodic_shift_grid f hf T s₀ t₀ N hT
  have bound : ∀ v ∈ shifts, ∀ p ∈ ps, v+p<r := by
    intro v hv p hp'
    obtain ⟨i,j,_,_,_,_,_,hub⟩ := ht v hv
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hub _) (upper p hp')
  obtain ⟨ns,hn,hnl,all⟩ := many_additive_inputs shifts ps huniq hp r k b bound (by
    rw [hlen]; exact supply)
  refine ⟨ns,hn,hnl,?_⟩
  intro n hn
  obtain ⟨hnr,ws,hk,hp',hs',hw⟩ := all n hn
  refine ⟨hnr,ws,hk,hp',hs',?_⟩
  intro w hb
  obtain ⟨hs,hp'',he⟩ := hw w hb
  obtain ⟨i,j,hi,hj,hi',hj',hsum,_⟩ := ht w.1 hs
  refine ⟨hp'',i,j,hi,hj,hi',hj',hsum,?_⟩
  rw [Nat.add_assoc,←hsum,Nat.add_comm]
  exact he

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.periodic_heavy_inputs

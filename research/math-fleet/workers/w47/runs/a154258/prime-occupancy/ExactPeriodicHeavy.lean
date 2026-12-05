module

public import PeriodicHeavy
public import Positive

public section
namespace A154258.Occupancy
open A154258.Multiplicity.Core

/-- A supported residue class and any sufficiently numerous inner prime list
give many genuine, different Sun inputs, each with many different prime
witnesses and both Fibonacci indices beyond N. The period depends only on q. -/
theorem exact_periodic_heavy {q : ℕ} (hq : 0<q) :
    ∃ T>0, ∀ (a R s₀ t₀ N r k b : ℕ) (ps : List ℕ),
      (Odd (Nat.fib s₀) ∨ Odd (Nat.fib t₀)) →
      (a+Nat.fib s₀+Nat.fib t₀^2 ≡ R [MOD q]) → ps.Nodup →
      (∀ p ∈ ps, p.Prime ∧ Odd p ∧ 300<p ∧ p ≡ a [MOD q]) →
      (∀ p ∈ ps, 2^(rowLimit T s₀ t₀ N+1)+p<r) →
      r*k+b*(N*N)<(N*N)*ps.length →
      ∃ ns : List ℕ, ns.Nodup ∧ b<ns.length ∧ ∀ n ∈ ns,
        300<n ∧ n<r ∧ n ≡ R [MOD q] ∧ ∃ pp : List ℕ, pp.Nodup ∧ k<pp.length ∧
          ∀ p ∈ pp, p.Prime ∧ Odd p ∧ ∃ s t : ℕ, N<s ∧ N<t ∧ 1<s ∧ 1<t ∧
            (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p+Nat.fib s+Nat.fib t^2=n := by
  obtain ⟨T,hT,period⟩ := A154258.fib_period_multiple (2*q) (Nat.mul_ne_zero (by decide) hq.ne')
  have two : 2 ∣ 2*q := dvd_mul_right 2 q
  have qq : q ∣ 2*q := dvd_mul_left q 2
  have laws : FibonacciLaws Nat.fib := {
    zero := Nat.fib_zero
    one := Nat.fib_one
    recurrence := fun _ => Nat.fib_add_two
    mono := fun h => Nat.fib_mono h
    strict := fun ha hab => (Nat.fib_lt_fib ha).mpr hab
    pos := fun n => Nat.fib_pos.mpr (Nat.succ_pos _)
    lower := fun h => Nat.le_fib_self h
    double := Nat.fib_two_mul_add_one }
  refine ⟨T,hT,?_⟩
  intro a R s₀ t₀ N r k b ps hpar hres huniq prime upper supply
  obtain ⟨ns,hns,hb,good⟩ := periodic_heavy_inputs Nat.fib laws T s₀ t₀ N r k b hT ps huniq upper supply
  refine ⟨ns,hns,hb,?_⟩
  intro n hn
  obtain ⟨hl,ws,hk,hd,_,all⟩ := good n hn
  have points (w : ℕ × ℕ) (hw : w ∈ ws) : 300<n ∧ n ≡ R [MOD q] ∧
      w.2.Prime ∧ Odd w.2 ∧ ∃ s t : ℕ, N<s ∧ N<t ∧ 1<s ∧ 1<t ∧
        (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ w.2+Nat.fib s+Nat.fib t^2=n := by
    obtain ⟨hp,i,j,hi,hj,hsi,htj,_,he⟩ := all w hw
    obtain ⟨hprime,hodd,h301,hclass⟩ := prime w.2 hp
    have ei := period s₀ i
    have ej := period t₀ j
    have hmod := ((hclass.add (ei.of_dvd qq)).add ((ej.of_dvd qq).pow 2)).trans hres
    have par : Odd (Nat.fib (s₀+T*i)) ∨ Odd (Nat.fib (t₀+T*j)) := by
      rcases hpar with h|h
      · exact Or.inl (Nat.odd_iff.mpr (Eq.trans (ei.of_dvd two) (Nat.odd_iff.mp h)))
      · exact Or.inr (Nat.odd_iff.mpr (Eq.trans (ej.of_dvd two) (Nat.odd_iff.mp h)))
    exact ⟨by omega,he ▸ hmod,hprime,hodd,_,_,hi,hj,hsi,htj,par,he⟩
  obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hk)
  refine ⟨(points w hw).1,hl,(points w hw).2.1,ws.map Prod.snd,hd,by simpa using hk,?_⟩
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  exact (points z hz).2.2

end A154258.Occupancy

#print axioms A154258.Occupancy.exact_periodic_heavy

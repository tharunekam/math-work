import W51QuantitativeGate

namespace W51.FiniteGateGraph

/-- An n-vertex representation carrying an aperiodic trace contains a
Boolean full shift sampled less than 2 n² ticks apart, with a single
start state and a single phase valid for every infinite signal. -/
theorem quadratic_samples (n : Nat) (E : Nat → Nat → Prop) (label : Nat → Bool)
    (x : Nat → Nat) (bound : ∀ t, x t<n) (actual : ∀ t, E (x t) (x (t+1)))
    (aperiodic : ∀ T p, 0<p → ∃ t, T≤t ∧ label (x (t+p)) ≠ label (x t)) :
    ∃ v L k, L<2*(n*n) ∧ k<L ∧ ∀ bits : Nat → Bool, ∃ y : Nat → Nat,
      y 0=v ∧ (∀ t, y t<n) ∧ (∀ t, E (y t) (y (t+1))) ∧ ∀ j, label (y (j*L+k))=bits j := by
  let R (a b : Nat) := a<n ∧ b<n ∧ E a b
  have path (i : Nat) : R (x i) (x (i+1)) := ⟨bound i,bound (i+1),actual i⟩
  obtain ⟨v,m,h,cut,u,w,diff⟩ := two_loops n R label x bound path aperiodic
  have stays (z : Walk R v v m) (i : Nat) (hi : i≤m) : z.vertex i<n := by
    by_cases inside : i<m
    · exact (z.step i inside).1
    · have endAt : i=m := by omega
      rw [endAt,z.last,← z.first]
      exact (z.step 0 (by omega)).1
  obtain ⟨L,k,cap,short,a,b,distinct⟩ := bounded_loops cut u w (stays u) (stays w) diff
  refine ⟨v,L,k,cap,short,fun bits => ?_⟩
  obtain ⟨y,first,edges,read⟩ := realize short a b distinct bits
  exact ⟨y,first,fun i => (edges i).1,fun i => (edges i).2.2,read⟩

/-- Uniform quantitative obstruction for the singleton. A graph of n
states carrying any tail of the actual center/east disjunction under a
periodic center must realize arbitrary sampled signals with spacing <2 n². -/
theorem physical_quadratic_samples (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : W51.Word13.Evolves s)
    (center : W51.GateLanguage.EventuallyPeriodic (fun t => s t 0))
    (N n : Nat) (E : Nat → Nat → Prop) (label : Nat → Bool) (x : Nat → Nat)
    (bound : ∀ t, x t<n) (actual : ∀ t, E (x t) (x (t+1)))
    (readout : ∀ t, label (x t)=(s (N+t) 0 || s (N+t) 1)) :
    ∃ v L k, L<2*(n*n) ∧ k<L ∧ ∀ bits : Nat → Bool, ∃ y : Nat → Nat,
      y 0=v ∧ (∀ t, y t<n) ∧ (∀ t, E (y t) (y (t+1))) ∧ ∀ j, label (y (j*L+k))=bits j := by
  apply quadratic_samples n E label x bound actual
  intro T p hp
  apply Classical.byContradiction
  intro fails
  apply W51.GateLanguage.physical_gate_aperiodic s start update center
  refine ⟨N+T,p,hp,?_⟩
  intro t ht
  have a : N+(t-N)=t := by omega
  have b : N+(t-N+p)=t+p := by omega
  calc
    _ = label (x (t-N+p)) := by rw [readout,b]
    _ = label (x (t-N)) := Classical.byContradiction (fun mismatch => fails ⟨t-N,by omega,mismatch⟩)
    _ = _ := by rw [readout,a]

#print axioms quadratic_samples
#print axioms physical_quadratic_samples
end W51.FiniteGateGraph

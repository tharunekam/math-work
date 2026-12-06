import W51PeriodicDriverWitness

/-! Finite-support initial configurations preserve arbitrary finite pieces
of a two-sided trajectory inside their causal cones. Applied to the shared
periodic-driver witness, this gives arbitrarily long periodic center
prefixes and the sharp sixteen-reading eastern horizon. -/

namespace W51.FiniteDriverWitness
open W51.SevenHistory

def evolve (initial : Int → Bool) : Nat → Int → Bool
  | 0,i => initial i
  | t+1,i => xor (evolve initial t (i-1))
      (evolve initial t i || evolve initial t (i+1))

theorem physical (initial : Int → Bool) : Evolves (evolve initial) := by
  intro t i
  rfl

def truncate (s : Nat → Int → Bool) (radius : Nat) : Nat → Int → Bool :=
  evolve (fun i => if -(radius : Int)≤i ∧ i≤(radius : Int) then s 0 i else false)

theorem finite_initial (s : Nat → Int → Bool) (radius : Nat) (i : Int)
    (outside : i < -(radius : Int) ∨ (radius : Int)<i) :
    truncate s radius 0 i=false := by
  change (if -(radius : Int)≤i ∧ i≤(radius : Int) then s 0 i else false)=false
  rw [if_neg (by omega)]

theorem causal_agreement (s : Nat → Int → Bool) (update : Evolves s)
    (radius t : Nat) (i : Int)
    (left : -(radius : Int)+(t : Int)≤i) (right : i+(t : Int)≤(radius : Int)) :
    truncate s radius t i=s t i := by
  induction t generalizing i with
  | zero =>
    change (if -(radius : Int)≤i ∧ i≤(radius : Int) then s 0 i else false)=s 0 i
    rw [if_pos (by constructor <;> omega)]
  | succ t ih =>
    change xor (truncate s radius t (i-1))
      (truncate s radius t i || truncate s radius t (i+1))=s (t+1) i
    rw [update t i,ih (i-1) (by omega) (by omega),
      ih i (by omega) (by omega),ih (i+1) (by omega) (by omega)]

/-- Every requested finite prefix length admits finite-support witnesses.
Both center prefixes share period P through H. Their eastern readings
agree at ages 35 through 50 and differ at age 51. -/
theorem sharp_finite_horizon (P H : Nat) (longPeriod : 51≤P) (longPrefix : 51≤H) :
    ∃ s v : Nat → Int → Bool, Evolves s ∧ Evolves v ∧
      (∀ i, i < -((H+1 : Nat) : Int) ∨ ((H+1 : Nat) : Int)<i →
        s 0 i=false ∧ v 0 i=false) ∧
      (∀ t, t≤H → s t 0=v t 0) ∧
      (∀ t, t+P≤H → s (t+P) 0=s t 0) ∧
      (∀ t, t<35 → s t 0=true) ∧ s 35 0=false ∧
      (∀ j : Fin 16, s (35+j.val) 1=v (35+j.val) 1) ∧ s 51 1≠v 51 1 := by
  obtain ⟨s,v,hs,hv,shared,clock,black,white,agreement,different⟩ :=
    W51.PeriodicDriverWitness.sharp_periodic_horizon P longPeriod
  have read_s (t : Nat) (ht : t≤H) (i : Int) (lo : 0≤i) (hi : i≤1) :
      truncate s (H+1) t i=s t i :=
    causal_agreement s hs (H+1) t i (by omega) (by omega)
  have read_v (t : Nat) (ht : t≤H) (i : Int) (lo : 0≤i) (hi : i≤1) :
      truncate v (H+1) t i=v t i :=
    causal_agreement v hv (H+1) t i (by omega) (by omega)
  refine ⟨truncate s (H+1),truncate v (H+1),physical _,physical _,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i outside
    exact ⟨finite_initial s (H+1) i outside,finite_initial v (H+1) i outside⟩
  · intro t ht
    exact (read_s t ht 0 (by decide) (by decide)).trans
      ((shared t).trans (read_v t ht 0 (by decide) (by decide)).symm)
  · intro t ht
    exact (read_s (t+P) ht 0 (by decide) (by decide)).trans
      ((clock t).trans (read_s t (by omega) 0 (by decide) (by decide)).symm)
  · intro t ht
    exact (read_s t (by omega) 0 (by decide) (by decide)).trans (black t ht)
  · exact (read_s 35 (by omega) 0 (by decide) (by decide)).trans white
  · intro j
    have hj := j.isLt
    exact (read_s (35+j.val) (by omega) 1 (by decide) (by decide)).trans
      ((agreement j).trans (read_v (35+j.val) (by omega) 1 (by decide) (by decide)).symm)
  · intro same
    apply different
    exact (read_s 51 longPrefix 1 (by decide) (by decide)).symm.trans
      (same.trans (read_v 51 longPrefix 1 (by decide) (by decide)))

#print axioms evolve
#print axioms physical
#print axioms truncate
#print axioms finite_initial
#print axioms causal_agreement
#print axioms sharp_finite_horizon
end W51.FiniteDriverWitness

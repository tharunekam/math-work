import RayExtension

namespace Rule30VacuumGap
open Rule30PairSeparation Rule30Ray

/-- A white block immediately before a black site in any full t-step
preimage of the identically white configuration. -/
def Gap (t g : Nat) : Prop :=
  ∃x : Nat→Int→Bool, RuleLaw x ∧ x 0 0=true ∧
    (∀i, -(g:Int)≤i → i<0 → x 0 i=false) ∧ ∀z, x t z=false

/-- At age t, a row with an initially leftmost black at 0 is entirely
contained in the first w positions of its moving light cone. -/
def Pulse (t w : Nat) : Prop :=
  ∃x : Nat→Int→Bool, RuleLaw x ∧ leftSeed x ∧
    ∀i, (w:Int)-(t:Int)≤i → x t i=false

/-- An exact existential equivalence. Equivalently, the largest vacuum
preimage gap is 2t minus the smallest positive finite pulse width. -/
theorem gap_iff_pulse (t g w : Nat) (sum : g+w=2*t) : Gap t g ↔ Pulse t w := by
  constructor
  · rintro ⟨x,law,on,blank,off⟩
    let row:=fun i : Int=>if i<0 then false else x 0 i
    let y:=evolution row
    have yl : RuleLaw y := evolution_law _
    have seed : leftSeed y := by
      constructor
      · simpa [y,evolution,row] using on
      · intro i lo
        simp [y,evolution,row,lo]
    have init (i : Int) (near : -(g:Int)≤i) : y 0 i=x 0 i := by
      change (if i<0 then false else x 0 i)=x 0 i
      split
      · symm
        apply blank <;> omega
      · rfl
    refine ⟨y,yl,seed,?_⟩
    intro k wk
    have e:=right_cone y x yl law (-(g:Int)) init t k (by omega)
    exact e.trans (off k)
  · rintro ⟨x,law,seed,off⟩
    obtain ⟨u,ul,gone,equals,_⟩:=extend_vacuum x law t ((w:Int)-(t:Int)) off
    refine ⟨u,ul,?_,?_,gone⟩
    · exact (equals 0 (by omega)).trans seed.1
    · intro i gi neg
      exact (equals i (by omega)).trans (seed.2 i neg)

end Rule30VacuumGap
#print axioms Rule30VacuumGap.gap_iff_pulse

prelude
import PeriodicPatch

namespace Rule30RightIsolation
open Rule30PairSeparation (RuleLaw)
abbrev Profile:=Nat→Bool

def tick (u : Profile) : Profile
  | 0=>u 0
  | 1=>u 1 ^^ u 0
  | j+2=>u (j+2) ^^ (u (j+1) || u j)

def back (v : Profile) : Profile
  | 0=>v 0
  | 1=>v 1 ^^ v 0
  | j+2=>v (j+2) ^^ (back v (j+1) || back v j)

private theorem cancel (a b : Bool) : ((a ^^ b) ^^ b)=a := by cases a <;> cases b <;> rfl

theorem tick_back (v : Profile) : tick (back v)=v := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => exact cancel _ _
    | succ j => exact cancel _ _

def forward (u : Profile) : Nat→Profile
  | 0=>u
  | t+1=>forward (tick u) t

def inverse (u : Profile) : Nat→Profile
  | 0=>u
  | t+1=>back (inverse u t)

theorem inverse_exact (u : Profile) (t : Nat) : forward (inverse u t) t=u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change forward (tick (back (inverse u t))) t=u
    rwa [tick_back]

private theorem tick_forward (u : Profile) (t : Nat) : forward u (t+1)=tick (forward u t) := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih => exact ih (tick u)

private theorem preserved (u v : Profile) (t n : Nat) (same : ∀j,j≤n→u j=v j) :
    ∀j,j≤n→forward u t j=forward v t j := by
  induction t generalizing u v with
  | zero => exact same
  | succ t ih =>
    apply ih (tick u) (tick v)
    intro j jn
    cases j with
    | zero => exact same 0 (by omega)
    | succ j =>
      cases j with
      | zero => simp only [tick,same 1 (by omega),same 0 (by omega)]
      | succ j => simp only [tick,same (j+2) (by omega),same (j+1) (by omega),same j (by omega)]

def row (u : Profile) (t : Nat) (z : Int) : Bool :=
  if z≤(t:Int) then forward u t ((t:Int)-z).toNat else false

theorem at_offset (u : Profile) (t j : Nat) : row u t ((t:Int)-(j:Int))=forward u t j := by
  unfold row
  rw [if_pos (by omega),show ((t:Int)-((t:Int)-(j:Int))).toNat=j by omega]

private theorem above (u : Profile) (t : Nat) (z : Int) (hi:(t:Int)<z) : row u t z=false := by
  simp [row,show ¬z≤(t:Int) by omega]

theorem physical (u : Profile) : RuleLaw (row u) := by
  intro t z
  by_cases high:(t:Int)+1<z
  · rw [above u (t+1) z (by omega),above u t (z-1) (by omega),above u t z (by omega),above u t (z+1) (by omega)]
    rfl
  let j:=((t:Int)+1-z).toNat
  have where_ : z=((t+1:Nat):Int)-(j:Int) := by dsimp [j];omega
  rw [where_,at_offset,tick_forward]
  cases j with
  | zero =>
    rw [show ((t+1:Nat):Int)-((0:Nat):Int)-1=(t:Int)-((0:Nat):Int) by omega,at_offset,
      above u t _ (by omega),above u t _ (by omega)]
    change forward u t 0=(forward u t 0 ^^ (false || false))
    cases forward u t 0 <;> rfl
  | succ j =>
    cases j with
    | zero =>
      rw [show ((t+1:Nat):Int)-((1:Nat):Int)-1=(t:Int)-((1:Nat):Int) by omega,at_offset,
        show ((t+1:Nat):Int)-((1:Nat):Int)=(t:Int)-((0:Nat):Int) by omega,at_offset,
        above u t _ (by omega)]
      change (forward u t 1 ^^ forward u t 0)=(forward u t 1 ^^ (forward u t 0 || false))
      cases forward u t 0 <;> rfl
    | succ j =>
      rw [show ((t+1:Nat):Int)-((j+2:Nat):Int)-1=(t:Int)-((j+2:Nat):Int) by omega,at_offset,
        show ((t+1:Nat):Int)-((j+2:Nat):Int)=(t:Int)-((j+1:Nat):Int) by omega,at_offset,
        show (t:Int)-((j+1:Nat):Int)+1=(t:Int)-(j:Int) by omega,at_offset]
      rfl

/-- Every finite terminal profile at the right-moving front can be prescribed
by a finite initial seed of the very same width. -/
theorem finite_prescription (v : Profile) (h n : Nat) :
    ∃u:Profile, (∀j,n<j→u j=false) ∧ ∀j,j≤n→row u h ((h:Int)-(j:Int))=v j := by
  let w:=inverse v h
  let u:=fun j:Nat=>if j≤n then w j else false
  have agree (j : Nat) (jn : j≤n) : u j=w j := by simp [u,jn]
  refine ⟨u,fun j jt=>by simp [u,show ¬j≤n by omega],?_⟩
  intro j jn
  rw [at_offset,preserved u w h n agree j jn]
  exact congrFun (inverse_exact v h) j

/-- The terminal rightmost black can be a first arrival isolated on an
arbitrarily long interval extending west. There is no multiplicative
unit-window version of a uniform spatial recurrence bound. -/
theorem isolated_arrival (h n : Nat) : ∃x:Nat→Int→Bool, RuleLaw x ∧
    (∀z:Int,z< -(n:Int) ∨ 0<z→x 0 z=false) ∧ x h (h:Int)=true ∧
    (∀t:Nat,t<h→x t (h:Int)=false) ∧
    ∀j:Nat,0<j→j≤n→x h ((h:Int)-(j:Int))=false := by
  obtain ⟨u,thin,out⟩:=finite_prescription (fun j=>decide (j=0)) h n
  refine ⟨row u,physical u,?_,?_,fun t ht=>above u t _ (by omega),?_⟩
  · intro z hz
    rcases hz with west|east
    · change (if z≤(0:Int) then u (((0:Int)-z).toNat) else false)=false
      rw [if_pos (by omega),thin _ (by omega)]
    · exact above u 0 z (by omega)
  · simpa using out 0 (Nat.zero_le _)
  · intro j pos jn
    simpa [show j≠0 by omega] using out j jn

end Rule30RightIsolation
#print axioms Rule30RightIsolation.tick_back
#print axioms Rule30RightIsolation.inverse_exact
#print axioms Rule30RightIsolation.physical
#print axioms Rule30RightIsolation.finite_prescription
#print axioms Rule30RightIsolation.isolated_arrival

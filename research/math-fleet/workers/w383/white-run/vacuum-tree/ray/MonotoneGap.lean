import GapPulse

namespace Rule30VacuumGap
open Rule30PairSeparation

theorem pulse_earlier (t u w : Nat) (ut : u≤t) (deep : Pulse t w) : Pulse u w := by
  obtain ⟨x,law,seed,blank⟩:=deep
  let b:=t-u
  let y:=fun a : Nat=>fun i : Int=>x (b+a) (i-(b:Int))
  have yl : RuleLaw y := by
    intro a i
    change x (b+(a+1)) (i-(b:Int))=_
    rw [show b+(a+1)=b+a+1 by omega,law]
    change (x (b+a) (i-(b:Int)-1) ^^ (x (b+a) (i-(b:Int)) || x (b+a) (i-(b:Int)+1)))=
      (x (b+a) (i-1-(b:Int)) ^^ (x (b+a) (i-(b:Int)) || x (b+a) (i+1-(b:Int))))
    rw [show i-(b:Int)-1=i-1-(b:Int) by omega,show i-(b:Int)+1=i+1-(b:Int) by omega]
  have e:=left_edge x seed law b
  have ys : leftSeed y := by
    constructor
    · simpa [y] using e.1
    · intro i neg
      exact e.2 (i-(b:Int)) (by omega)
  refine ⟨y,yl,ys,?_⟩
  intro i wi
  change x (b+u) (i-(b:Int))=false
  rw [show b+u=t by dsimp [b]; omega]
  exact blank _ (by dsimp [b]; omega)

theorem gap_shorten (t g q : Nat) (qg : q≤g) (deep : Gap t g) : Gap t q := by
  obtain ⟨x,law,on,off,dead⟩:=deep
  exact ⟨x,law,on,fun i lo hi=>off i (by omega) hi,dead⟩

theorem gap_lt (t g : Nat) (deep : Gap t g) : g<2*t := by
  apply Classical.byContradiction
  intro wide
  have moved := (gap_iff_pulse t (2*t) 0 (by omega)).mp (gap_shorten t g (2*t) (by omega) deep)
  obtain ⟨x,law,seed,blank⟩:=moved
  have on:=(left_edge x seed law t).1
  have off:=blank (-(t:Int)) (by omega)
  rw [off] at on
  cases on

/-- A finite check on every depth-u full vacuum preimage yields an
unconditional gap bound on every subsequent depth. -/
theorem transfer_gap (u t M g : Nat) (ut : u≤t)
    (checked : ∀h, Gap u h → h≤M) (deep : Gap t g) :
    g+2*u≤2*t+M := by
  have gt:=gap_lt t g deep
  let w:=2*t-g
  have pulse:=(gap_iff_pulse t g w (by dsimp [w]; omega)).mp deep
  have early:=pulse_earlier t u w ut pulse
  by_cases wide : 2*u≤w
  · dsimp [w] at wide
    omega
  · have small:=(gap_iff_pulse u (2*u-w) w (by omega)).mpr early
    have limit:=checked (2*u-w) small
    dsimp [w] at *
    omega

end Rule30VacuumGap
#print axioms Rule30VacuumGap.pulse_earlier
#print axioms Rule30VacuumGap.gap_lt
#print axioms Rule30VacuumGap.transfer_gap

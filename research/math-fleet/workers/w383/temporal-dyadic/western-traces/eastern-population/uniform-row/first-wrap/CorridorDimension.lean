prelude
import CorridorCensus
import RenewalCode
import FiniteDecoding

namespace Rule30CorridorDimension
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (front west)
open Rule30PairedRecords (Agrees)
open Rule30RecordSampling (readings phase Complements)
open Rule30CorridorCensus (site observed flips paired)
open Rule30EightColumnCorridor (adjacent)
open Rule30RenewalCode (code read count Law)
open Rule30WrapPhase (total)

def trace (x : Nat→Int→Bool) (m i : Nat) := adjacent x m (m+3+i)

private theorem trace_at (x : Nat→Int→Bool) (m i : Nat) :
    trace x m i=front x ((2*i:Nat):Int) (m+3+i) := by
  unfold trace adjacent west front
  congr 1;omega

theorem trace_law (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m n : Nat) (age : n+3≤m) (l : Agrees x m) (r : Agrees x (m+4)) : Law (trace x m) 0 n := by
  constructor
  · intro i _ hi one
    have p:=Rule30EightColumnCorridor.no_adjacent_black x ux seed m (m+3+i) (by omega) (by omega) l r one
    simpa only [trace,show m+3+(i+1)=m+3+i+1 by omega] using p
  · intro i _ hi one w2
    have w1:=Rule30EightColumnCorridor.no_adjacent_black x ux seed m (m+3+i) (by omega) (by omega) l r one
    have z:=Rule30EightColumnCorridor.local_words x ux seed m (m+3+i) (by omega) (by omega) l r
    have w2':adjacent x m (m+3+i+2)=false:=by simpa only [trace,show m+3+(i+2)=m+3+i+2 by omega] using w2
    simpa only [trace,show m+3+(i+3)=m+3+i+3 by omega] using z.2 one w1 w2'

def bitOfCode (x : Nat→Int→Bool) (n c j : Nat) : Bool :=
  if site x j%2=1 then false else read n c (site x j/2)

private theorem decode_bit (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m n j : Nat) (inside : site x j/2<n) (age : n+3≤m) (l : Agrees x m) (r : Agrees x (m+4)) :
    bitOfCode x n (code (trace x m) 0 n) j=observed x j m := by
  unfold bitOfCode
  split
  next odd=>
    have z:=((Rule30FirstWrap.even_character x ux seed m (by omega)).mp l) (site x j/2) (by omega)
    rw [show ((2*(site x j/2)+1:Nat):Int)=(site x j:Int) by omega] at z
    simpa only [observed,Rule30CorridorCensus.delay,odd,if_true] using z.symm
  next even=>
    have on:trace x m 0=true:=by
      rw [trace_at];exact Rule30FirstWrap.outer x ux seed _
    have z:=Rule30RenewalCode.code_read (trace x m) n 0 (trace_law x ux seed m n age l r) on _ inside
    have e:((2*(site x j/2):Nat):Int)=(site x j:Int):=by omega
    simpa only [Nat.zero_add,trace_at,e,observed,Rule30CorridorCensus.delay,even,if_false,Nat.add_assoc] using z

private theorem read_eq (u v : Nat→Nat→Bool) (r t a : Nat) (eq : ∀j,j<r→u j t=v j a) :
    readings u r t=readings v r a := by
  induction r with
  | zero=>rfl
  | succ r ih=>simp only [readings,ih (fun j lt=>eq j (by omega)),eq r (by omega)];rfl

/-- A whole block has at most the count of binary renewal prefixes of spatial length n
when every one of the first r even record coordinates is visible in that prefix. -/
theorem bound (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (r a n : Nat) (age : n+3≤a) (span : ∀j,j<r→site x j/2<n) :
    total (fun t=>paired x (a+t)) (2^r)≤count n := by
  let bit:=fun j t=>observed x j (a+t)
  have fl : Complements bit:=by
    intro j t
    change observed x j (a+(t+2^j))= !observed x j (a+t)
    rw [←Nat.add_assoc,flips x ux seed j]
  let dec:=fun c=>phase bit r (readings (fun j _=>bitOfCode x n c j) r 0)
  unfold paired
  apply Rule30FiniteDecoding.bound _ dec
  intro t lt ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  let m:=a+t
  let c:=code (trace x m) 0 n
  refine ⟨c,Rule30RenewalCode.code_lt _ _ _,?_⟩
  have eq:readings (fun j _=>bitOfCode x n c j) r 0=readings bit r t :=
    read_eq _ _ r 0 t (fun j hj=>decode_bit x ux seed m n j (span j hj) (by dsimp [m];omega) ok.1 ok.2)
  dsimp only [dec]
  rw [eq,Rule30RecordSampling.phase_readings bit fl r t lt]

end Rule30CorridorDimension
#print axioms Rule30CorridorDimension.trace_law
#print axioms Rule30CorridorDimension.bound

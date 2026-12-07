module
prelude
public import RunnerUpPrime
import Init.ByCases
import Init.RCases
@[expose] public section
namespace SunA154258.ConsecutiveShifts.NearCandidates
open SunA154258.HardRectangle SunA154258.ConsecutiveShifts.PrimeObstructions
open SunA154258.ConsecutiveShifts.RunnerUpPrime

/-- Divisor zero marks a parametric row. The others have a finite allowed-base list. -/
def shape0 : Constraint := ⟨3,[0,2,4,6,42,48,98],[]⟩
def shape1 : Constraint := ⟨3,[0,2,4,6,42,48,96],[]⟩
def shape2 : Constraint := ⟨3,[0,50,52,64,82,96,130],[]⟩
def shape3 : Constraint := ⟨3,[0,4,8,18,40,46,86],[]⟩
def shape4 : Constraint := ⟨3,[0,4,14,40,46,58,78],[]⟩
def shape5 : Constraint := ⟨0,[0,6,12,18,50,56,96],[]⟩
def shape6 : Constraint := ⟨3,[0,6,12,32,34,36,80],[]⟩
def shape7 : Constraint := ⟨5,[0,6,12,42,48,54,86],[]⟩
def shape8 : Constraint := ⟨5,[0,6,12,42,48,54,78],[5]⟩
def shape9 : Constraint := ⟨3,[0,6,12,38,42,52,86],[]⟩
def shape10 : Constraint := ⟨3,[0,6,12,42,52,56,96],[]⟩
def shape11 : Constraint := ⟨3,[0,6,12,42,54,68,106],[]⟩
def shape12 : Constraint := ⟨0,[0,6,12,32,44,60,80],[]⟩
def shape13 : Constraint := ⟨5,[0,6,12,32,38,44,60],[]⟩
def shape14 : Constraint := ⟨3,[0,6,12,44,50,58,90],[]⟩
def shape15 : Constraint := ⟨3,[0,6,12,38,44,52,84],[]⟩
def shape16 : Constraint := ⟨0,[0,6,12,46,52,84,96],[]⟩
def shape17 : Constraint := ⟨5,[0,64,66,70,96,102,108],[]⟩
def shape18 : Constraint := ⟨3,[0,66,70,82,96,98,102],[]⟩
def shape19 : Constraint := ⟨3,[0,380,386,392,412,424,460],[]⟩

structure Entry where
  width : Nat
  anchorParity : Nat
  largestAnchor : Nat
  shape : Constraint

def entries : List Entry := [
  ⟨126,0,2,shape0⟩,
  ⟨126,0,2,shape1⟩,
  ⟨126,0,4,shape1⟩,
  ⟨126,0,52,shape2⟩,
  ⟨126,0,2,shape3⟩,
  ⟨126,0,2,shape4⟩,
  ⟨126,0,2,shape5⟩,
  ⟨126,0,2,shape6⟩,
  ⟨126,0,2,shape7⟩,
  ⟨126,0,2,shape8⟩,
  ⟨126,0,2,shape9⟩,
  ⟨126,0,2,shape10⟩,
  ⟨126,0,2,shape11⟩,
  ⟨126,0,2,shape12⟩,
  ⟨126,0,2,shape13⟩,
  ⟨126,0,2,shape14⟩,
  ⟨126,0,2,shape15⟩,
  ⟨126,0,2,shape16⟩,
  ⟨126,0,4,shape9⟩,
  ⟨126,0,4,shape13⟩,
  ⟨126,0,4,shape15⟩,
  ⟨126,0,4,shape7⟩,
  ⟨126,0,4,shape14⟩,
  ⟨126,0,6,shape13⟩,
  ⟨126,0,6,shape15⟩,
  ⟨126,0,6,shape14⟩,
  ⟨126,0,64,shape17⟩,
  ⟨126,1,3,shape0⟩,
  ⟨126,1,3,shape1⟩,
  ⟨126,1,65,shape17⟩,
  ⟨126,1,67,shape18⟩,
  ⟨126,1,381,shape19⟩,
  ⟨126,1,7,shape15⟩,
  ⟨126,1,53,shape2⟩,
  ⟨126,1,3,shape4⟩,
  ⟨126,1,3,shape7⟩,
  ⟨126,1,3,shape8⟩,
  ⟨126,1,3,shape9⟩,
  ⟨126,1,3,shape11⟩,
  ⟨126,1,3,shape13⟩,
  ⟨126,1,3,shape14⟩,
  ⟨126,1,3,shape15⟩,
  ⟨126,1,5,shape13⟩,
  ⟨126,1,5,shape15⟩,
  ⟨126,1,5,shape14⟩,
  ⟨125,1,3,shape0⟩,
  ⟨125,1,3,shape1⟩,
  ⟨125,1,65,shape17⟩,
  ⟨125,1,5,shape1⟩,
  ⟨125,1,67,shape18⟩,
  ⟨125,1,381,shape19⟩,
  ⟨125,1,7,shape13⟩,
  ⟨125,1,7,shape15⟩,
  ⟨125,1,7,shape14⟩,
  ⟨125,1,53,shape2⟩,
  ⟨125,1,3,shape3⟩,
  ⟨125,1,3,shape4⟩,
  ⟨125,1,3,shape5⟩,
  ⟨125,1,3,shape6⟩,
  ⟨125,1,3,shape7⟩,
  ⟨125,1,3,shape8⟩,
  ⟨125,1,3,shape9⟩,
  ⟨125,1,3,shape10⟩,
  ⟨125,1,3,shape11⟩,
  ⟨125,1,3,shape12⟩,
  ⟨125,1,3,shape13⟩,
  ⟨125,1,3,shape14⟩,
  ⟨125,1,3,shape15⟩,
  ⟨125,1,3,shape16⟩,
  ⟨125,1,5,shape9⟩,
  ⟨125,1,5,shape13⟩,
  ⟨125,1,5,shape15⟩,
  ⟨125,1,5,shape7⟩,
  ⟨125,1,5,shape14⟩
]

def validEntry (c : Entry) : Bool :=
  if c.shape.divisor=0 then
    (c.largestAnchor == c.anchorParity+2) && decide (c.shape.offsets ∈ families) &&
      ((c.width == 126 && c.anchorParity == 0) || (c.width == 125 && c.anchorParity == 1))
  else c.shape.valid && ((c.shape.possibleBases == []) ||
    (c.shape.possibleBases == [5] && c.shape.offsets == [0,6,12,42,48,54,78] &&
     c.largestAnchor == c.anchorParity+2 && (c.width == 126 || (c.width == 125 && c.anchorParity == 1))))

theorem location_table : entries.all validEntry = true := by decide +kernel

theorem only_locations (c : Entry) (hc : c ∈ entries) (b : Nat)
    (primes : ∀ d ∈ c.shape.offsets, OddPrime (b+d)) :
    c.largestAnchor=c.anchorParity+2 ∧
    ((c.shape.offsets ∈ families ∧
      ((c.width=126 ∧ c.anchorParity=0) ∨ (c.width=125 ∧ c.anchorParity=1))) ∨
      (b=5 ∧ c.shape.offsets=[0,6,12,42,48,54,78] ∧
        (c.width=126 ∨ (c.width=125 ∧ c.anchorParity=1)))) := by
  have t := List.all_eq_true.mp location_table c hc
  by_cases hz : c.shape.divisor=0
  · simp only [validEntry,if_pos hz,Bool.and_eq_true_iff,Bool.or_eq_true_iff,
      decide_eq_true_eq,beq_iff_eq] at t
    exact ⟨t.1.1, Or.inl ⟨t.1.2,t.2⟩⟩
  · simp only [validEntry,if_neg hz,Constraint.valid,Bool.and_eq_true_iff,
      Bool.or_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at t
    obtain ⟨⟨hq,cert⟩,loc⟩ := t
    have mem := restrict_base c.shape.divisor hq c.shape.offsets c.shape.possibleBases cert b primes
    rcases loc with empty | ⟨⟨⟨keep,offsets⟩,anchor⟩,width⟩
    · simp [empty] at mem
    · have hb : b=5 := by simpa only [keep,List.mem_cons,List.not_mem_nil,or_false] using mem
      exact ⟨anchor,Or.inr ⟨hb,offsets,width⟩⟩

/-- The extra site in a left extension uses the least prime b and s=t=2. -/
theorem even_start_left_witness (c : Entry) (hc : c ∈ entries) (b n : Nat)
    (hn : n=b+c.largestAnchor) (par : c.anchorParity=1)
    (primes : ∀ d ∈ c.shape.offsets, OddPrime (b+d)) :
    n=b+3 ∧ primeCovers c.shape.offsets b (n-1) := by
  have anchor := (only_locations c hc b primes).1
  have loc : n=b+3 := by omega
  have table : entries.all (fun e => decide (0 ∈ e.shape.offsets)) = true := by decide +kernel
  have zero : 0 ∈ c.shape.offsets := of_decide_eq_true (List.all_eq_true.mp table c hc)
  have pb : OddPrime b := by simpa only [Nat.add_zero] using primes 0 zero
  refine ⟨loc,b,2,2,⟨0,zero,by omega⟩,pb,by decide,by decide,Or.inl (by decide +kernel),?_⟩
  change n-1=b+1+1
  omega

#print axioms only_locations
#print axioms even_start_left_witness
end SunA154258.ConsecutiveShifts.NearCandidates

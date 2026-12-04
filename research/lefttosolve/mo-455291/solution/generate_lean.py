"""Generate the reproducible finite data for the Lean witness from the checked coordinates."""
from pathlib import Path
from verify import make, admissible, bit

ROOT=Path(__file__).parent
base,moves=make()
v=frozenset({(22,3)});h=frozenset({(23,3)})
bb,ww,turn,q=base
seed=(bb-v,ww|h,True,1)
opening=admissible(seed,v)
assert opening is not None and opening[0]==(bb,ww,False,2)
states=[base]
caps=[]
for m in moves:
    res=admissible(states[-1],m);assert res is not None
    new,c,win=res;assert not win
    states.append(new);caps.append(c)
assert states[-1]==base
header='''import SavageStatement

/- Finite data for the 41 × 12 cycle.  Mask bit 41*y+x denotes point (x,y).
   Generated from solution/verify.py by solution/generate_lean.py. -/
namespace OMA.S_mo_455291.Cert

abbrev BoardPoint := Point 41 12
abbrev BoardSet := Stones 41 12
abbrev BoardPos := Position 41 12

def pointIndex (p : BoardPoint) : Nat := p.2.val * 41 + p.1.val

def boardSet (mask : Nat) : BoardSet :=
  Finset.univ.filter fun p => mask.testBit (pointIndex p) = true

@[simp] theorem mem_boardSet (p : BoardPoint) (mask : Nat) :
    p ∈ boardSet mask ↔ mask.testBit (pointIndex p) = true := by
  simp [boardSet]

def boardPosition (black white : Nat) (turn : Bool) (allowance : Nat) : BoardPos :=
  ⟨boardSet black, boardSet white, turn, allowance⟩

'''
s=[header]
def number(name,z):
    s.append(f'def {name} : Nat := {bit(z)}\n')
def sets(name,z):
    number(name+'Bits',z);s.append(f'def {name} : BoardSet := boardSet {name}Bits\n')
def state(label,st):
    b,w,t,q=st;sets(label+'Black',b);sets(label+'White',w)
    s.append(f'def {label} : BoardPos :=\n  ⟨{label}Black, {label}White, {str(t).lower()}, {q}⟩\n\n')
state('seed',seed);state('entry',opening[0]);sets('openingMove',v);sets('openingGone',h);s.append('\n')
for i,st in enumerate(states[:-1]):
    state('phase'+str(i),st);sets('move'+str(i),moves[i]);sets('gone'+str(i),caps[i]);s.append('\n')
s.append('end OMA.S_mo_455291.Cert\n')
(ROOT/'lean'/'SavageData.lean').write_text(''.join(s))

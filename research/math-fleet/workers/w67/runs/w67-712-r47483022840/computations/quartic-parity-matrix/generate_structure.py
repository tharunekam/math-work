"""Generate the finite side-pattern split of the general parity construction."""
from pathlib import Path
P=Path(__file__).resolve().parent
s='''prelude
import Init.Core
import Init.Data.List.Notation

namespace FleetHelpers.ParityFourUniform

variable {I J : Type}

/-- Row and column subsequences retain the original order. -/
def rows : List (Sum I J) → List I
  | [] => []
  | Sum.inl i :: xs => i :: rows xs
  | Sum.inr _ :: xs => rows xs

def cols : List (Sum I J) → List J
  | [] => []
  | Sum.inl _ :: xs => cols xs
  | Sum.inr j :: xs => j :: cols xs

def parity (x y : Bool) : Bool := if x then !y else y

def parityEdge (M : I → J → Bool) (xs : List (Sum I J)) : Bool :=
  match rows xs, cols xs with
  | [_,_,_], [_] => true
  | [_], [_,_,_] => true
  | [i,j], [x,y] => parity (parity (M i x) (M i y)) (parity (M j x) (M j y))
  | _, _ => false

set_option maxHeartbeats 15000000

/-- For every sign matrix and any five vertices, a four-point deletion is missing. -/
theorem no_five (M : I → J → Bool) (a b c d e : Sum I J) :
    (parityEdge M [b,c,d,e] && parityEdge M [a,c,d,e] && parityEdge M [a,b,d,e] &&
     parityEdge M [a,b,c,e] && parityEdge M [a,b,c,d]) = false := by
'''
def split(k,r,c,level):
    global s
    ind='  '*level
    if k==5:
        if min(len(r),len(c))<2:
            s+=ind+'rfl\n'
        else:
            pairs=[(a,b) for a in r for b in c]
            ordered=sorted(r+c,key=lambda x:x[-1])
            fs=[]
            for v in ordered:
                left=[x for x in r if x!=v]
                right=[x for x in c if x!=v]
                if len(left)!=2:fs.append('true');continue
                def pair(x):return '(parity (M '+x+' '+right[0]+') (M '+x+' '+right[1]+'))'
                fs.append('(parity '+pair(left[0])+' '+pair(left[1])+')')
            s+=ind+'change ('+' && '.join(fs)+') = false\n' 
            s+=ind+' <;> '.join(f'cases M {x} {y}' for x,y in pairs)+' <;> rfl\n'
        return
    v='abcde'[k]
    s+=ind+'cases '+v+' with\n'
    s+=ind+'| inl r'+v+' =>\n'
    split(k+1,r+['r'+v],c,level+1)
    s+=ind+'| inr c'+v+' =>\n'
    split(k+1,r,c+['c'+v],level+1)
split(0,[],[],1)
s+='\nend FleetHelpers.ParityFourUniform\n\n#print axioms FleetHelpers.ParityFourUniform.no_five\n'
(P/'ParityFourUniform.lean').write_text(s)

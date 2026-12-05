"""Map zero-based canonical CNF variables to exact geometric atoms."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from central_search import formula,PARENT
_,vars,_,_=formula(PARENT,2)
codes=[(4096 if t=='auxiliary' else 0)+256*a+16*b+c for t,a,b,c in vars]
assert len(codes)==1040 and len(set(codes))==1040
chunks=[sum(v<<(13*i) for i,v in enumerate(codes[k:k+32])) for k in range(0,len(codes),32)]
def select(z,offset):
    if len(z)==1:return hex(z[0])
    m=len(z)//2
    return f'(if i < {32*(offset+m)} then {select(z[:m],offset)} else {select(z[m:],offset+m)})'
source='''import FiniteRules
namespace W386Physical
open W40Atoms W40Coloring W40Rules
def physicalCode (i : Nat) : Nat :=
  if i < 1040 then ('''+select(chunks,0)+''' >>> (13*(i%32))) &&& 8191 else 0
def point (n : Nat) : Fin 16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
def tag (n : Nat) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by decide)⟩
def atom (j : Nat) : Atom :=
  let n := physicalCode j
  if n < 4096 then .inl (point (n / 256), point (n / 16), point n)
  else .inr (tag ((n-4096)/256), point (n/16), point n)
noncomputable def primitive (g : Coloring) (j : Nat) : Bool := atomValue g (atom j)
end W386Physical
'''
(HERE/'PhysicalAtoms.lean').write_text(source)

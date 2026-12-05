"""Turn finite parity certificates into two independently checked Lean propositions."""
import json
from collections import Counter
from pathlib import Path

folder = Path(__file__).resolve().parent
certificates = json.loads((folder/'checks.json').read_text())['signs']
source = '''import Std
namespace Ramsey552.DefectOneSigns

/-- Vertices are numbered 4i+j in the two graphs on sixteen vertices. -/
def rook (a b : Nat) : Bool := a != b && (a/4 == b/4 || a%4 == b%4)

def shrikhande (a b : Nat) : Bool :=
  let x := (b/4 + 4 - a/4)%4
  let y := (b%4 + 4 - a%4)%4
  [(1,0),(3,0),(0,1),(0,3),(1,1),(3,3)].contains (x,y)

def cycle (g : Nat → Nat → Bool) (a b c d : Nat) : Bool :=
  [a,b,c,d].all (· < 16) && [a,b,c,d].eraseDups.length == 4 &&
  g a b && g b c && g c d && g d a

def edgeBit (s : Nat → Nat → Int) (a b : Nat) : Int :=
  s (min a b) (max a b)

def sign (s : Nat → Nat → Int) (a b c d : Nat) : Int :=
  edgeBit s a b + edgeBit s b c + edgeBit s c d + edgeBit s d a

'''
for name,report in certificates.items():
    source += (f'theorem {name}NoLift (s : Nat → Nat → Int)\n'
               f'    (h : ∀ a b c d, cycle {name} a b c d = true → ∃ z : Int, sign s a b c d = 2*z+1) : False := by\n')
    labels=[]
    sums=[]
    counts=Counter()
    for ci,edges in enumerate(report['odd_cycle_certificate']):
        adj={}
        for a,b in edges:
            adj.setdefault(a,[]).append(b)
            adj.setdefault(b,[]).append(a)
        a=min(adj); b=min(adj[a]); c=next(i for i in adj[b] if i!=a); d=next(i for i in adj[a] if i!=b)
        assert len({a,b,c,d})==4 and d in adj[c]
        vertex_order=[a,b,c,d]
        terms=[]
        for i,u in enumerate(vertex_order):
            v=vertex_order[(i+1)%4]
            terms.append(f's {min(u,v)} {max(u,v)}')
        label=f'h{ci}'; labels.append(label)
        counts.update(terms)
        expr=' + '.join(terms); sums.append('('+expr+')')
        source+=f"  obtain ⟨z{ci},{label}⟩ : ∃ z : Int, {expr} = 2*z+1 := h {a} {b} {c} {d} (by decide)\n"
    assert all(v%2==0 for v in counts.values())
    half=' + '.join(t for t,m in counts.items() for _ in range(m//2))
    zsum=' + '.join('z'+str(i) for i in range(len(labels)))
    left=' + '.join(sums)
    source+=f'  have oddEven : 2*({half}) = 2*({zsum}) + {len(labels)} := calc\n'
    source+=f'    _ = {left} := by omega\n'
    source+='    _ = _ := by rw ['+', '.join(labels)+']; omega\n'
    source+='  omega\n\n'
source += '#print axioms rookNoLift\n#print axioms shrikhandeNoLift\nend Ramsey552.DefectOneSigns\n'
(folder/'DefectOneSigns.lean').write_text(source)

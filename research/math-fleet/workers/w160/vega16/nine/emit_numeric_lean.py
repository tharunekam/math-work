"""Generate Lean integer proof obligations for every leaf in the frozen packet.

Each capacity/half coordinate is a nine-bit digit. The endpoint table includes
its neighbor sums, which are checked once from the fourteen fixed edges.
Every retained policy is positive, feasible and satisfies the required
mixture bound over all unordered pairs of local simplex vertices.
"""
import json
from pathlib import Path
from energy_packet import EDGES, replay
P=Path(__file__).parent
def packed(a,bits):
    assert all(isinstance(i,int) and 0<=i<(1<<bits) for i in a)
    return sum(i<<(bits*j) for j,i in enumerate(a))
def emit():
    packets=json.loads((P/'energy-certificate.json').read_text())
    router=json.loads((P/'router-certificate.json').read_text())
    stats=replay(packets,router);assert stats['missing']==[]
    N=[[j for j in range(9) if (min(i,j),max(i,j)) in EDGES] for i in range(9)]
    neigh=[sum(1<<j for j in row) for row in N]
    bank=[(packed(s,9),packed([sum(s[j] for j in ns) for ns in N],9)) for s in packets['halves']]
    leaves=[]
    def visit(points,node):
        if 'policies' in node:leaves.append((points,node['policies']));return
        i,j=node['edge'];a,b=points[i],points[j]
        c=[(u+v)//2 for u,v in zip(a,b)];assert all(2*t==u+v for t,u,v in zip(c,a,b))
        left=points.copy();left[j]=c;right=points.copy();right[i]=c
        visit(left,node['children'][0]);visit(right,node['children'][1])
    for s,node in zip(router['simplices'],packets['cells']):
        visit([[16*x for x in router['vertices_deci_thirds'][i]] for i in s],node)
    nat_array=lambda row:'#['+', '.join(map(str,row))+']'
    tuples=lambda row:'['+', '.join(f'({a}, {b})' for a,b in row)+']'
    text=['import Mathlib','','namespace W160NinePacket','',
      'def digit (v i : ℕ) : ℕ := (v >>> (9*i)) % 512',
      'def selected (v i : ℕ) : ℕ := (v >>> (10*i)) % 1024',
      'def at9 (f : ℕ → ℕ) : ℕ := '+ ' + '.join('f '+str(i) for i in range(9)),
      'def neighbors : Array ℕ := '+nat_array(neigh),
      'def neighbor (v i : ℕ) : ℕ := at9 fun j => if (neighbors[i]!).testBit j then digit v j else 0',
      'def bank : Array (ℕ × ℕ) := #'+tuples(bank),'',
      '''def bankOK (i : ℕ) : Bool :=
  let b := bank[i]!
  decide (at9 (digit b.1) = 240) &&
    (List.range 9).all (fun j => decide (digit b.2 j = neighbor b.1 j))

def policyOK (weights : Array ℕ) (p : ℕ × ℕ) : Bool :=
  decide (0 < p.1) && (List.range 9).all (fun i =>
    let k := selected p.2 i
    decide (k < bank.size) && (List.range 9).all (fun j =>
      decide (digit (bank[k]!).1 j ≤ digit weights[i]! j)))

def cross (x y : ℕ) : ℕ := at9 fun k => digit (bank[x]!).1 k * digit (bank[y]!).2 k

def leafOK (weights : Array ℕ) (policies : List (ℕ × ℕ)) : Bool :=
  let total := policies.foldl (fun a p => a+p.1) 0
  decide (0 < total) && policies.all (policyOK weights) &&
    (List.range 9).all (fun i => (List.range (9-i)).all (fun off =>
      let j := i+off
      let cost := policies.foldl (fun a p =>
        a + p.1 * cross (selected p.2 i) (selected p.2 j)) 0
      decide (25*cost ≤ 230400*total)))
''']
    for i in range(0,len(bank),12):
        text+=['set_option maxRecDepth 16000 in','set_option maxHeartbeats 4000000 in',
            f'theorem bank_{i} : ((List.range {min(12,len(bank)-i)}).all (fun j => bankOK ({i}+j))) = true := by decide +kernel','']
    for i,(w,ps) in enumerate(leaves):
        text +=[f'def weights_{i} : Array ℕ := '+nat_array([packed(x,9) for x in w]),
            f'def policies_{i} : List (ℕ × ℕ) := '+tuples([(b,packed(ys,10)) for b,ys in ps]),
            'set_option maxRecDepth 32000 in','set_option maxHeartbeats 12000000 in',
            f'theorem leaf_{i} : leafOK weights_{i} policies_{i} = true := by decide +kernel','']
    text+=['end W160NinePacket','']
    return '\n'.join(text)
if __name__=='__main__':(P/'NumericCertificates.lean').write_text(emit())

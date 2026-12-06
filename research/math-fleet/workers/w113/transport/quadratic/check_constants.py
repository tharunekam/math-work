"""Replay the exact weighted increment and radii with integer and rational arithmetic."""
from fractions import Fraction
from itertools import combinations, product
import argparse, hashlib, json, re
from collections import Counter
from pathlib import Path
n=4
pairs=list(combinations(range(n),2))
graphs=tests=equality=0
for bits in range(1<<len(pairs)):
    edges={e for j,e in enumerate(pairs) if bits & (1<<j)}
    if any(all(e in edges for e in combinations(t,2)) for t in combinations(range(n),3)):
        continue
    graphs+=1
    for b in product(range(3),repeat=n):
        d=sum(b)
        bb=2*sum(b[i]*b[j] for i,j in edges)
        for i in range(n):
            row=sum(b[v] for v in range(n) if tuple(sorted((i,v))) in edges)
            assert bb<=2*d*(d-row)
            for a in (d,d+1):
                lhs=2*a*row+bb
                assert lhs<=2*a*d
                tests+=1
                equality+=lhs==2*a*d
radii=[]
for count,cost in [(52,Fraction(1,82)),(4,Fraction(15,992)),(10,Fraction(1,112))]:
    old=4*(Fraction(1,50)-cost)
    general=old/(1-old/2)
    triangle=old/(1-old)
    assert 0<old<general<triangle<Fraction(1,2)
    radii.append(dict(supports=count,cost=str(cost),old=str(old),general=str(general),triangle=str(triangle),
        triangle_exact_root='(1-sqrt('+str(1-4*old)+'))/2',general_exact_root='1-sqrt('+str(1-2*old)+')',
        general_slack=str(Fraction(1,50)-cost-general/4+general**2/8),
        triangle_slack=str(Fraction(1,50)-cost-triangle/4+triangle**2/4)))
assert all(Fraction(d['triangle_slack'])>0 for d in radii)
p=Path(__file__).resolve().parent
out=dict(original_four_vertex_triangle_free_graphs=graphs,integer_test_instances=tests,instances_attaining_equality=equality,
    triangle_control={'edge_set':[[0,1],[0,2],[1,2]],'a':[2,0,0],'b':[0,1,1],'increment':10,'twice_mass_product':8},
    original_cycle_witnesses=radii)
parser=argparse.ArgumentParser()
parser.add_argument('--graph',type=Path,default=p.parents[1]/'notes/c00-sharpness/C00PrimitiveGuard.lean')
parser.add_argument('--cycles',type=Path,default=p.parents[1]/'uniform/cycle-balls/CycleRayBalls.lean')
args=parser.parse_args()
graph=args.graph.read_bytes();cycles=args.cycles.read_bytes()
pins={'graph':hashlib.sha256(graph).hexdigest(),'cycles':hashlib.sha256(cycles).hexdigest()}
assert pins=={'graph':'680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b','cycles':'481bb034b948d6989c019ca5f8f22b1c3de16a7b58e2af5906d845f70a5c8ade'}
part=graph.decode().split('def rowMask',1)[1].split('def capacity0',1)[0]
masks=[int(b) for a,b in re.findall(r'\| (\d+) => (\d+)',part)]
assert len(masks)==13 and all(not (m>>i & 1) for i,m in enumerate(masks))
edge13={(i,j) for i in range(13) for j in range(13) if masks[i]>>j & 1}
assert len(edge13)==56 and all((j,i) in edge13 for i,j in edge13)
assert all(not ((i,j) in edge13 and (i,k) in edge13 and (j,k) in edge13)
           for i in range(13) for j in range(13) for k in range(13))
pents=set()
for group in combinations(range(13),5):
    if all(sum((i,j) in edge13 for j in group)==2 for i in group):pents.add(sum(1<<i for i in group))
assert len(pents)==66
schema={}
for kind,values in re.findall(r'\| \.(two|one|three) => ⟨([\d,]+)⟩',cycles.decode().split('structure Entry')[0]):
    schema[kind]=list(map(int,values.split(',')))
records=re.findall(r'\| (\d+) => ⟨(\d+),\.(two|one|three),(\d+),(\d+),(\d+)⟩',cycles.decode())
assert len(records)==66 and {int(r[1]) for r in records}==pents
counts=Counter();source_audit=[]
for index,(j,sup,f,full,pivot,res) in enumerate(records):
    assert int(j)==index
    mask,full,pivot,res=map(int,(sup,full,pivot,res))
    pn,pd,den,high,low,rn,rd,cn,cd=schema[f]
    w=[high if mask>>i&1 else low for i in range(13)]
    x=[v if full>>i&1 else res if i==pivot else 0 for i,v in enumerate(w)]
    assert sum(w)==den and 2*sum(x)==den and all(0<=a<=v for a,v in zip(x,w))
    cost=Fraction(sum(x[i]*x[j] for i,j in edge13),2*den**2)
    assert cost==Fraction(cn,cd)
    a=4*(Fraction(1,50)-cost);radius=a/(1-a)
    assert a==Fraction(rn,rd) and cost+radius/4-radius**2/4<=Fraction(1,50)
    source_audit.append([index,mask,f,str(cost),str(radius)])
    counts[f]+=1
assert counts=={'two':52,'one':4,'three':10}
out['original_vega13']={'immutable_source_sha256':pins,'row_masks':masks,'edges':28,'ordered_triangle_tests':13**3,
    'five_sets':1287,'induced_five_cycles':66,'family_counts':dict(counts),'witnesses':source_audit}
(p/'arithmetic.json').write_text(json.dumps(out,indent=2)+'\n')
print(graphs,tests,equality)

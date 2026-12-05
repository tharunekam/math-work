"""Translate independently checked unit-weight physical trees into ordinary kernel proofs."""
from collections import Counter
import gzip
import json
from pathlib import Path

OPTIONS=['set_option maxHeartbeats 0','set_option maxRecDepth 32768']

def geometry():
    source=[]
    for width,cap in ((4,3),(12,8),(18,11),(24,14)):
        for step in range(1,89//(width-1)+1):
            for start in range(90-(width-1)*step):
                mask=sum(1<<(start+t*step) for t in range(width))
                if mask>>45:source.append((start,step,width,cap,mask))
    return source

def uses(t):
    if t[0]=='l':return set(t[2])
    return uses(t[2])|uses(t[3])

def render(records,build):
    geometry_rows=geometry()
    required=set().union(*(uses(t) for _,t in records))
    head=['import UnitCover','','namespace Erdos142Interval90.UnitCover.Pilot',
          'open FourTermInterval FourTermInterval.Extrema',*OPTIONS,'']
    rows=head.copy()
    for i in sorted(required):
        a,d,w,c,mask=geometry_rows[i]
        rows.extend([f'def row{i} : Cell := fromWindow ⟨{a},{d},{w},{c},1⟩ {mask}',
                     '  (by decide +kernel) (by decide +kernel)',''])
    rows.append('end Erdos142Interval90.UnitCover.Pilot')
    (build/'UnitPilotCells.lean').write_text('\n'.join(rows)+'\n')
    body=head.copy();body[0]='import UnitPilotCells'
    exports=[]
    for number,(m,t) in enumerate(records):
        serial=0
        def walk(node,yes,no):
            nonlocal serial
            if node[0]=='s':
                _,j,on,off=node
                a=walk(on,yes|(1<<(45+j)),no)
                b=walk(off,yes,no|(1<<(45+j)))
                rhs=f'split (i := {45+j}) {a} {b}'
            else:
                _,den,indices=node
                if den:
                    rhs='leaf ['+', '.join(f'row{i}' for i in indices)+'] (by decide +kernel)'
                else:
                    assert len(indices)==1
                    rhs=f'impossible row{indices[0]} (by decide +kernel)'
            name=f'step{number}_{serial}';serial+=1
            body.extend([f'private theorem {name} : Upper {yes} {no} 40 :=','  '+rhs,''])
            return name
        top=walk(t,m,((1<<45)-1)^m)
        name=f'case{number}'
        body.extend([f'theorem {name} {{s : Nat → Bool}} (free : Free s 90) (h : mask s 0 45 = {m}) :',
                     '    count s 0 90 ≤ 40 :=',f'  prefix_case {top} free h','#print axioms '+name,''])
        exports.append('Erdos142Interval90.UnitCover.Pilot.'+name)
    body.append('end Erdos142Interval90.UnitCover.Pilot')
    (build/'UnitPilotCases.lean').write_text('\n'.join(body)+'\n')
    return dict(profiles=len(records),physical_rows=len(required),exports=exports)

if __name__=='__main__':
    import sys
    records=[json.loads(x) for x in Path(sys.argv[1]).read_text().splitlines()]
    out=Path(sys.argv[2]);out.mkdir(exist_ok=True,parents=True)
    print(json.dumps(render(records,out)))

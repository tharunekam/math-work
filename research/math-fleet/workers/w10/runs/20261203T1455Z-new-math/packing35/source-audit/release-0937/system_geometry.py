"""Augmented original-geometry encodings and explicit SAT witness extraction."""
from pathlib import Path
import json
import subprocess
from endpoint import QUADS,CROSS,P,fixed,cells,rectangle
from prior_model import exact_cover

ROOT=Path(__file__).resolve().parent
RUNS=ROOT/'models'
RUNS.mkdir(exist_ok=True)

def patterns():
    return json.loads((ROOT/'projections-17.json').read_bytes())

def local(q,point):
    r,c=divmod(point,64)
    return (34-r if q>=2 else r,34-c if q%2 else c)

def problem(region='A',kind='free',catalog=True,cert_pattern=False):
    if cert_pattern:
        groups=[QUADS[0]];caps=[3]
        tiles,hv,num,cls=exact_cover(groups,caps)
        for s in patterns():
            pos={local(0,x) for x in s}
            row=[-hv[p] for p in sorted(pos)]
            if len(s)<3:
                row.extend(hv[p] for p in sorted(QUADS[0]-pos))
            cls.append(row)
        return tiles,hv,num,cls,groups,caps
    caps=list({'A':(2,3,3,3),'B':(2,3,4,2),'C':(3,3,3,3),'F':(2,3,3,4),
               'G':(2,4,3,3),'J':(2,3,5,2),'K':(2,4,4,2)}[region[0]])
    groups=list(QUADS)
    if kind!='free':
        groups.append(CROSS)
        caps.append(15-sum(caps))
    emp=set();occ=set()
    if len(region)>1:
        i=int(region[1]);j=int(region[2]) if len(region)>2 else None
        emp,occ=fixed(i,j)
    tiles,hv,num,cls=exact_cover(groups,caps,fixed_empty=sorted(emp),fixed_occupied=sorted(occ))
    if catalog:
        ps=patterns()
        for index,cap in enumerate(caps[:4]):
            if cap not in (2,3):
                continue
            if len(region)>1 and (index==0 or (len(region)>2 and index==3)):
                continue
            flags=[]
            by={pt:[] for pt in QUADS[index]}
            for pp in ps:
                if len(pp)!=cap:
                    continue
                points=tuple(local(index,x) for x in pp)
                num+=1;flags.append(num)
                for pt in points:
                    cls.append([-num,hv[pt]])
                    by[pt].append(num)
            cls.append(flags)
            for pt in sorted(by):
                cls.append([-hv[pt]]+by[pt])
    if kind=='parity':
        for axis in (0,1):
            for residue in range(3):
                ids=[hv[p] for p in sorted(hv) if p[axis]%3==residue]
                current=ids[0]
                for new in ids[1:]:
                    num+=1;y=num;x=current
                    cls.extend([[-x,-new,-y],[x,new,-y],[x,-new,y],[-x,new,y]])
                    current=y
                cls.append([current if residue==2 else -current])
    return tiles,hv,num,cls,groups,caps

def prepare(name,data):
    tiles,hv,n,cs,groups,caps=data
    cnf=RUNS/(name+'.cnf')
    with cnf.open('w',encoding='ascii',newline='\n') as out:
        out.write(f'p cnf {n} {len(cs)}\n')
        for cl in cs:
            out.write(' '.join(map(str,cl))+' 0\n')
    return cnf

def solve(name,data,solver,budget=120000,cert=False):
    cnf=prepare(name,data)
    tiles,hv,n,cs,groups,caps=data
    cmd=[solver,'-c',str(budget),'--seed=0']
    if cert:
        cmd+=['--lrat','--no-binary',str(cnf),str(RUNS/(name+'.lrat'))]
    else:
        cmd.append(str(cnf))
    ret=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='ascii',errors='replace')
    status={0:'UNKNOWN',10:'SAT',20:'UNSAT'}[ret.returncode]
    lines=ret.stdout.splitlines()
    stats={k:next((z.split()[2] for z in lines if z.startswith('c '+k+':')),None) for k in ['conflicts','decisions']}
    answer=dict(name=name,status=status,vars=n,clauses=len(cs),limit=budget,**stats)
    if status=='SAT':
        selected={int(t) for line in lines if line.startswith('v ') for t in line[2:].split() if int(t)>0}
        placed=[t for k,t in enumerate(tiles,1) if k in selected];grid=set()
        for t in placed:
            shape=cells(t)
            assert shape.isdisjoint(grid)
            grid.update(shape)
        for p,var in hv.items():
            assert (p not in grid)==(var in selected)
        cost=[len(g-grid) for g in groups]
        assert all(i<=j for i,j in zip(cost,caps))
        answer.update(tiles=placed,holes=1225-len(grid),local=cost,cross=len(CROSS-grid))
    (RUNS/(name+'.json')).write_text(json.dumps(answer),encoding='ascii')
    print(name,status,n,len(cs),stats,answer.get('holes'),flush=True)
    return answer

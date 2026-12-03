"""Exact-cover projections of the uncut 35 by 35 board. All indices are zero-based."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import json
import os
import subprocess
import sys

BASE = Path(__file__).resolve().parent
N = 35
PYRAMIDS = [(r,c,i,j) for r in range(N-2) for c in range(N-2)
            for i in (0,2) for j in (0,2)]

def cells(tile):
    r,c,i,j = tile
    return {(r+i,c+k) for k in range(3)} | {(r+k,c+j) for k in range(3)}

def rectangle(rlo,rhi,clo,chi):
    return {(r,c) for r in range(rlo,rhi) for c in range(clo,chi)}

def corner(t):
    q=rectangle(0,t,0,t)
    return [q], [2]

def pair(t, cap):
    left=rectangle(0,t,0,17)
    right=rectangle(0,t,18,35)
    spine=rectangle(0,t,17,18)
    return [left,right,spine],[2,2,cap]

def exact_cover(groups, caps, denied=(), fixed_empty=(), fixed_occupied=()):
    forced=set.union(*groups)
    cells_to_items=defaultdict(list)
    tiles=[]
    for shape in PYRAMIDS:
        pts=cells(shape)
        if forced.isdisjoint(pts):
            continue
        tiles.append(shape)
        for pt in pts:
            cells_to_items[pt].append(len(tiles))
    hole_vars={point: len(tiles)+i+1 for i,point in enumerate(sorted(forced))}
    for point,index in hole_vars.items():
        cells_to_items[point].append(index)
    clauses=[]
    for pt, choices in sorted(cells_to_items.items()):
        if pt in forced:
            clauses.append(list(choices))
        clauses.extend([-a,-b] for a,b in combinations(choices,2))
    for pos in fixed_empty:
        clauses.append([hole_vars[pos]])
    for pos in fixed_occupied:
        clauses.append([-hole_vars[pos]])
    for invalid in denied:
        clauses.append([-hole_vars[pos] for pos in invalid])
    count=len(tiles)+len(hole_vars)
    for region,cap in zip(groups,caps):
        if cap>=len(region):
            continue
        ids=[hole_vars[p] for p in sorted(region)]
        if cap==0:
            clauses.extend([-var] for var in ids)
            continue
        previous=[]
        for var in ids:
            row=list(range(count+1,count+cap+1))
            count+=cap
            clauses.append([-var,row[0]])
            if previous:
                clauses.extend([-a,b] for a,b in zip(previous,row))
                clauses.extend([-var,-a,b] for a,b in zip(previous,row[1:]))
                clauses.append([-var,-previous[-1]])
            previous=row
    return tiles,hole_vars,count,clauses

def model_run(name, groups, caps, solver=None, cert=False, denied=(), fixed_empty=(), fixed_occupied=(), limit=150000):
    repo=BASE/'runs'
    repo.mkdir(exist_ok=True)
    tiles, hv, variables, clauses=exact_cover(groups,caps,denied,fixed_empty,fixed_occupied)
    case=dict(name=name,variables=variables,clauses=len(clauses),full_tiles=len(tiles),
              regions=[len(group) for group in groups],caps=caps)
    cnf=repo/(name+'.cnf')
    with cnf.open('w',encoding='ascii',newline='\n') as f:
        f.write(f'p cnf {variables} {len(clauses)}\n')
        for clause in clauses:
            f.write(' '.join(map(str,clause))+' 0\n')
    if solver is None:
        return case
    command=[solver,'-c',str(limit),'--seed=0','--quiet']
    if cert:
        command+=['--lrat','--no-binary',str(cnf),str(repo/(name+'.lrat'))]
    else:
        command+=[str(cnf)]
    answer=subprocess.run(command,cwd=repo,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                          encoding='ascii',errors='replace')
    case['status']={10:'SAT',20:'UNSAT',0:'UNKNOWN'}.get(answer.returncode,'ERROR')
    if answer.returncode==10:
        true={int(k) for line in answer.stdout.splitlines() if line.startswith('v ')
              for k in line[2:].split() if int(k)>0}
        chosen=[tile for i,tile in enumerate(tiles,1) if i in true]
        used=set()
        for tile in chosen:
            s=cells(tile)
            assert s.isdisjoint(used)
            used|=s
        holes=set(hv)-used
        assert all((var in true)==(pt in holes) for pt,var in hv.items())
        assert set(fixed_empty)<=holes and not(set(fixed_occupied)&holes)
        assert not any(set(d)<=holes for d in denied)
        assert all(len(region&holes)<=cap for region,cap in zip(groups,caps))
        case['holes_by_group']=[sorted(group&holes) for group in groups]
        case['tiles']=chosen
    elif answer.returncode not in (0,20):
        raise RuntimeError(answer.stdout[-2000:])
    (repo/(name+'.json')).write_text(json.dumps(case),encoding='ascii')
    print(name,case['status'],variables,len(clauses),[len(h) for h in case.get('holes_by_group',[])],flush=True)
    return case

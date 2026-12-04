"""Geometric necessary condition for a bounded-hole square: three-sided end cap with intact tile footprints."""
from itertools import combinations
from collections import defaultdict
from periodic_square import fp,sequential
from pathlib import Path
import sys, json, subprocess, time
def model(n,h,budget):
    tile=[]; cells=defaultdict(list)
    for r in range(min(n-2,h)):
        for c in range(n-2):
            for i in (0,2):
                for j in (0,2):
                    t=(r,c,i,j); tile.append(t)
                    for z in fp(*t):cells[z].append(len(tile))
    vars=len(tile)
    def new():
        nonlocal vars
        vars+=1;return vars
    holes={z:new() for z in sorted(cells) if z[0]<h}
    clauses=[]; overlap=set()
    for z,ls in sorted(cells.items()):
        if z[0]<h:ls=ls+[holes[z]];clauses.append(tuple(ls))
        for a,b in combinations(ls,2):overlap.add((-a,-b))
    clauses+=sorted(overlap)
    sequential(clauses,list(holes.values()),budget,new)
    return vars,clauses,tile,holes
def run(n,h,budget,seconds):
    m,f,tiles,hs=model(n,h,budget)
    dest=Path('cap-%d-%d-%d.cnf'%(n,h,budget));dest.write_text('p cnf %d %d\n'%(m,len(f))+''.join(' '.join(map(str,c))+' 0\n' for c in f))
    cad='/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical'
    start=time.time()
    r=subprocess.run([cad,'-q','-t',str(seconds),str(dest)],stdout=subprocess.PIPE,text=True)
    print(n,h,budget,r.returncode,round(time.time()-start,2),flush=True)
    if r.returncode==10:
        ans={int(x) for line in r.stdout.splitlines() if line.startswith('v ') for x in line[2:].split() if int(x)>0}
        ts=[t for i,t in enumerate(tiles,1) if i in ans]; Z=set()
        for t in ts: a=fp(*t);assert not (a&Z);Z|=a
        holes=[(i,j) for i in range(h) for j in range(n) if (i,j) not in Z]
        assert len(holes)<=budget
        dest.with_suffix('.json').write_text(json.dumps({'side':n,'depth':h,'tiles':ts,'holes':holes},separators=(',',':')))
if __name__=='__main__':
    for s in map(int,sys.argv[1:]): run(s,s//2,7,20)

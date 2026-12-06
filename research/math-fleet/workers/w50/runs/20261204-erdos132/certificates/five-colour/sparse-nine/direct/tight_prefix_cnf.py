"""Tseitin encoding with explicit prefix-count semantics; also emit ordinary DIMACS for LRAT."""
import gzip
import itertools
import json
import sys
from collections import Counter
from pathlib import Path
EDGES=list(itertools.combinations(range(9),2))
OPEN=[i for i,(a,b) in enumerate(EDGES) if b>=6]
def atom(e,c):return 1+5*e+c
def prefix(c,i,j):return 106+((c*22+i)*11+j)
def formula(bank):
    cnf=[]
    for i in range(21):
        vs=[atom(i,c) for c in range(5)];cnf.append(vs)
        for x,y in itertools.combinations(vs,2):cnf.append([-x,-y])
    counts=Counter(bank['root']);q=bank['q']
    for c in range(5):
        needed=max(0,(1 if c in (4,q) else 10)-counts[c])
        highest=max(needed,4 if c==4 else 0)
        if highest==0:continue
        for i in range(22):cnf.append([prefix(c,i,0)])
        for j in range(1,highest+1):cnf.append([-prefix(c,0,j)])
        for i in range(1,22):
            for j in range(1,highest+1):
                k=prefix(c,i,j);a=prefix(c,i-1,j);b=prefix(c,i-1,j-1);x=atom(i-1,c)
                cnf.extend(([-a,k],[-x,-b,k],[-k,a,x],[-k,a,b]))
        if needed:cnf.append([prefix(c,21,needed)])
        if c==4:cnf.append([-prefix(c,21,4)])
    # Three disjoint heavy colours on 36 edges leave at most six positions
    # for the two rare colours combined. Encode that implied bound explicitly.
    cap=6-counts[q]
    group=[atom(i,c) for i in range(21) for c in (q,4)]
    base=1400
    def gp(i,j):return base+8*i+j
    if cap<0:cnf.append([])
    else:
        top=cap+1
        for i in range(43):cnf.append([gp(i,0)])
        for j in range(1,top+1):cnf.append([-gp(0,j)])
        for i,x in enumerate(group,1):
            for j in range(1,top+1):
                k=gp(i,j);a=gp(i-1,j);b=gp(i-1,j-1)
                cnf.extend(([-a,k],[-x,-b,k],[-k,a,x],[-k,a,b]))
        cnf.append([-gp(42,top)])
    for r in bank['entries']:
        cnf.append([-atom(OPEN.index(e),c) for e,c in r['cube']])
    return cnf
def main(path,destination):
    bank=json.loads(gzip.decompress(path.read_bytes()));cnf=formula(bank)
    last=max(abs(lit) for clause in cnf for lit in clause)
    data=f'p cnf {last} {len(cnf)}\n'+''.join(' '.join(map(str,clause))+' 0\n' for clause in cnf)
    destination.write_text(data)
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))

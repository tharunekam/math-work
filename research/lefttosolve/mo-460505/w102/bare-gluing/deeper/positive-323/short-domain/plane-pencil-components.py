"""Compile compulsory equalities among points off each of the 37 known rooted Steiner lines."""
import argparse
from collections import Counter,defaultdict
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
import json
from pathlib import Path
import sys

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
spec=spec_from_file_location('bose',HERE/'bose-plane-forbidden.py');bose=module_from_spec(spec);spec.loader.exec_module(bose)
g=bose.g;add,minus,neg,check=bose.add,bose.minus,bose.neg,bose.check
N=2187

class UF:
    def __init__(self):self.parent=list(range(N));self.forest=[]
    def root(self,x):
        while self.parent[x]!=x:
            self.parent[x]=x=self.parent[self.parent[x]]
        return x
    def union(self,x,y,f,origin):
        u,v=self.root(x),self.root(y)
        if u!=v:
            self.parent[v]=u;self.forest.append((x,y,f,origin))

def align(T):
    candidates=[]
    for o in T:
        candidates.append((tuple(sorted(minus(x,o) for x in T)),o))
    L=min(q[0] for q in candidates)
    return L,[o for l,o in candidates if l==L]

def make_pencils(rows,D):
    host_bases={}
    for d,t in sorted(D.items()):
        L,_=align((0,d,minus(t,d)))
        host_bases[L]=sorted({add(i,j) for i in (0,d,neg[d]) for j in (0,t,neg[t])}) if t else []
    keys=sorted(host_bases);check(len(keys)==37,'Unexpected number of known line types')
    structures={L:UF() for L in keys};by_fragment=[[] for _ in rows]
    for f,(_,F,_) in enumerate(rows):
        lines=set()
        for a,b in combinations(F,2):
            t=D.get(minus(a,b))
            if t is None:continue
            c=minus(t,add(a,b))
            check(c in F,'Unexpected source closure')
            lines.add(tuple(sorted([a,b,c])))
        for T in sorted(lines):
            L,origins=align(T);Q=structures[L]
            for o in origins:
                outs=sorted(minus(x,o) for x in F if x not in T)
                for y in outs[1:]:Q.union(outs[0],y,f,o)
                by_fragment[f].append((keys.index(L),o,outs[0]))
    for i,L in enumerate(keys):
        Q=structures[L];G=host_bases[L]
        if G:
            check(len(G)==9 and set(L)<=set(G),'Invalid long native support')
            outs=sorted(set(G)-set(L))
            for y in outs[1:]:Q.union(outs[0],y,-i-1,0)
    pencils=[]
    for i,L in enumerate(keys):
        Q=structures[L];groups=defaultdict(list)
        for x in range(N):
            if x not in L:groups[Q.root(x)].append(x)
        classes=sorted(groups.values());hist=Counter(map(len,classes))
        check(sum(len(c) for c in classes)==2184,'Incorrect number of off-line points')
        if max(hist)>24:raise RuntimeError('Overfull compulsory pencil block at '+str(L))
        pencils.append({'line':L,'known_vector_support':host_bases[L],'component_histogram':dict(sorted(hist.items())),
                        'nontrivial_components':[C for C in classes if len(C)>1],'forest':Q.forest})
    return pencils,by_fragment


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    rows,D,*_=bose.roots();P,_=make_pencils(rows,D)
    report={'sample':323,'line_size':3,'plane_size':27,'points_outside_each_line':2184,'planes_through_each_line':91,'off_line_points_per_plane':24,'source_fragments':len(rows),'line_representatives':P}
    a.output.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print('orbits',len(P),'physical spanning-forest unions',sum(len(r['forest']) for r in P),
          'full blocks',sum(r['component_histogram'].get(24,0) for r in P),
          'block histogram',dict(sum((Counter(r['component_histogram']) for r in P),Counter())))

if __name__=='__main__':main()

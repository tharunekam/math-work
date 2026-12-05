"""Propagate point nonincidence through mandatory memberships in the bare 37 plane pencils."""
import argparse
from collections import Counter,defaultdict
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
import json
from pathlib import Path
import sys
from base64 import b64encode
import zlib

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
def module(name,file):
    spec=spec_from_file_location(name,HERE/file);m=module_from_spec(spec);spec.loader.exec_module(m);return m
base=module('pencils','plane-pencil-components.py');initial=module('nonvector','nonvector-forbidden-sums.py')
bose,g=base.bose,base.g
N=2187;add,minus,neg,rep=bose.add,bose.minus,bose.neg,bose.rep
check=g.check

def roots():
    rows,D,full,ns,prior=bose.roots()
    P,aligns=base.make_pencils(rows,D)
    translations={};containing=defaultdict(list);seen=set()
    for s in range(N):
        Q=frozenset(add(x,s) for x in full)
        if Q in seen:continue
        seen.add(Q);translations[s]=Q
        for x in Q:containing[x].append(s)
    return rows,D,ns,prior,P,aligns,translations,containing

def root_forbidden(F,ns,D,translations,containing):
    E=set(initial.forbidden_points(F,D,ns))
    incidence=defaultdict(list)
    for x in F:
        for s in containing[x]:incidence[s].append(x)
    for s,Y in incidence.items():
        if len(Y)>=2 and len(Y)<len(F):
            check(len(Y)==3,'new contradiction at full plane')
            E.update(translations[s]-set(Y))
    return E

def groups_for_fragment(F,P,coordinates):
    # For any two off-line points in one pencil component, a plane through this line
    # contains both or contains neither. Equalities from all lines of F may be united.
    uf=base.UF()
    for line,o,_ in coordinates:
        for C in P[line]['nontrivial_components']:
            first=add(C[0],o)
            for point in C[1:]:uf.union(first,add(point,o),-1,0)
    components=defaultdict(list)
    for x in range(N):components[uf.root(x)].append(x)
    return sorted(components.values())

def run(work,until):
    rows,D,ns,prior,P,aligns,trans,containing=roots()
    old1=bose.read_mask(HERE/'nonvector-forbidden-sums.json');old2=bose.read_mask(HERE/'bose-forbidden-sums.json')
    old=bytes(x|y for x,y in zip(old1,old2));new=bytearray(len(old));packed=bytearray()
    counts=Counter();shorts=[];summaries=[]
    for f,(_,F,_) in enumerate(rows[:until]):
        E=root_forbidden(F,ns,D,trans,containing);size_before=len(E)
        C=groups_for_fragment(F,P,aligns[f]);initial_set=set(F)
        mandatory=set().union(*(set(X) for X in C if not initial_set.isdisjoint(X)))
        if len(mandatory)>27 or not mandatory.isdisjoint(E):
            raise RuntimeError('New potential absolute obstruction, fragment '+str(f))
        for X in C:
            if len(X)>27-len(mandatory) and mandatory.isdisjoint(X):E.update(X)
            elif not E.isdisjoint(X):E.update(X)
        check(mandatory.isdisjoint(E) and N-len(E)>=27,'Impossible fragment quantities '+str(f))
        if len(mandatory)>len(F):
            print('new required points',f,len(F),len(mandatory),flush=True)
        summaries.append([f,len(mandatory),len(E),size_before])
        counts['input_point_nonincidences']+=size_before;counts['propagated_point_nonincidences']+=len(E)-size_before
        for j,y in enumerate(F):
            for i in range(j):
                x=F[i];d=rep[minus(x,y)];xy=j*(j-1)//2+i;positive=add(x,y)
                if d in D:continue
                for h in E:
                    t=add(positive,h)
                    if t==d or t==neg[d] or bose.in_mask(old,d,t) or bose.in_mask(new,d,t):continue
                    arms={d,rep[add(t,d)],rep[minus(t,d)]}
                    if any((a in D and D[a]!=t) or (a,t) in prior or (not t and a in ns) for a in arms):continue
                    if not t:shorts.append(d)
                    for r in arms:
                        idx=r*N+t;new[idx//8]|=1<<(idx%8)
                    n=(((f<<9)|xy)<<12)|h;packed.extend(n.to_bytes(5,'little'))
        if (f+1)%256==0:
            print('processed',f+1,'new orbits',len(packed)//5,'new shorts',len(shorts),flush=True)
    report={'sample':323,'source_fragments':len(rows[:until]),'geometric_point_totals':dict(counts),
            'source_pencils':len(P),'additional_orbits':len(packed)//5,'new_short_directions':sorted(shorts),
            'source_combined_sha256':sha256(old).hexdigest(),'cells':sum(x.bit_count() for x in new),
            'bitmask_sha256':sha256(new).hexdigest(),'bitmask_zlib_base64':b64encode(zlib.compress(new,9)).decode('ascii')}
    (work/'pencil-forbidden-sums.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
    (work/'pencil-row-counts.json').write_text(json.dumps(summaries,separators=(',',':'))+'\n')
    (work/'pencil-witness-bytes.bin').write_bytes(packed)
    print('final', {k:v for k,v in report.items() if k!='bitmask_zlib_base64'},'arm 1446 extra',sum(bose.in_mask(new,1446,i) for i in range(N)),flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--work',required=True,type=Path);p.add_argument('--until',type=int,default=3481)
    a=p.parse_args();a.work.mkdir(exist_ok=True,parents=True);run(a.work,a.until)

if __name__=='__main__':main()

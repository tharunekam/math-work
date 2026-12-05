"""Independently reconstruct the compulsory plane-pencil classes and check every additional excluded defect."""
from base64 import b64decode
from collections import defaultdict,Counter
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
from pathlib import Path
import json
import sys
import zlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent
sp=spec_from_file_location('geom',H/'verify-nonvector-fragments.py');g=module_from_spec(sp);sp.loader.exec_module(g)
add,sub,neg,check=g.add,g.sub,g.neg,g.check;N=2187
def read(file):return g.load(H/file)
def decompress(s):return zlib.decompress(b64decode(s,validate=True))


class Components:
    def __init__(self):self.labels=list(range(N))
    def find(self,v):
        parent=self.labels
        while parent[v]!=v:
            previous=v;v=parent[v];parent[previous]=parent[v]
        return v
    def join_all(self,values):
        if not values:return
        root=self.find(values[0])
        for v in values[1:]:self.labels[self.find(v)]=root

def all_pencils(Fs,D):
    # Independently locate every copy of each known line by traversing all possible
    # origins in each fragment, then testing membership of the other two points.
    lines={}
    for d,t in D.items():
        L=(0,d,sub(t,d))
        key=min(tuple(sorted(sub(c,o) for c in L)) for o in L)
        lines[key]=[d,t]
    check(len(lines)==37,'wrong rooted line count')
    pencils=[];alignments=[[] for _ in Fs]
    for line_number,(line,(d,t)) in enumerate(sorted(lines.items())):
        _,e,k=line;uf=Components()
        for f,F in enumerate(Fs):
            points=set(F)
            for o in F:
                if add(o,e) in points and add(o,k) in points:
                    off=sorted(sub(x,o) for x in F if sub(x,o) not in line)
                    uf.join_all(off);alignments[f].append((line_number,o))
        if t:
            G={add(i,j) for i in (0,d,neg[d]) for j in (0,t,neg[t])}
            check(len(G)==9 and set(line)<=G,'incorrect vector pencil')
            uf.join_all(sorted(G-set(line)))
        parts=defaultdict(list)
        for x in range(N):
            if x not in line:parts[uf.find(x)].append(x)
        groups=sorted(G for G in parts.values() if len(G)>1)
        check(all(len(c)<=24 for c in groups),'overfull class')
        pencils.append(groups)
    return pencils,alignments

def base_exclusion(F,ns,D,through):
    E=set();intersections=defaultdict(set);U=set(F)
    for x in F:
        for P in through[x]:intersections[P].add(x)
    for P,C in intersections.items():
        if len(C)<2 or len(C)==len(F):continue
        a,b,c=sorted(C);check(D[sub(a,b)]==add(a,add(b,c)),'invalid full-plane intersection')
        E.update(P-C)
    for a,b in combinations(F,2):
        diff=sub(a,b)
        if min(diff,neg[diff]) in ns:E.add(neg[add(a,b)])
        t=D.get(diff)
        if not t:continue
        c=sub(t,add(a,b));u=sub(b,a);v=sub(c,a)
        G={add(a,add(i,j)) for i in (0,u,neg[u]) for j in (0,v,neg[v])}
        check(c in U and len(G)==9,'invalid native long line')
        E.update(G-{a,b,c})
    check(E.isdisjoint(U),'incorrect initial nonincidence');return E

def main():
    corpus=read('direct-census.json');relations=read('bare-unconditional-merged-planes.json')
    rows=g.checked_rows(corpus,relations,read('nonvector-fragments.json'));Fs=[f[1] for f in rows]
    D=g.relations.geometry(corpus['sample_record'])
    non=read('nonvector-forbidden-sums.json');ns=set(non['nonshort_inputs_including_native_arms'])
    bose=read('bose-forbidden-sums.json');full=set(g.direct([0,1,3],D))
    check(len(full)==27 and all(sub(a,b) in D for a,b in combinations(full,2)),'incomplete Bose source')
    planes={frozenset(add(x,s) for x in full) for s in range(N)};through=defaultdict(list)
    for P in planes:
        for x in P:through[x].append(P)
    pencils,aligns=all_pencils(Fs,D)
    old=bytes(x|y for x,y in zip(decompress(non['bitmask_zlib_base64']),decompress(bose['bitmask_zlib_base64'])))
    archive=read('pencil-line-witnesses.json');mask=read('pencil-forbidden-sums.json')
    encoded=decompress(archive['bytes_zlib_base64'])
    check(len(encoded)==5*archive['orbits'] and sha256(encoded).hexdigest()==archive['sha256'],'damaged proof points')
    groups=defaultdict(list);xy=[(i,j) for j in range(27) for i in range(j)]
    for offset in range(0,len(encoded),5):
        n=int.from_bytes(encoded[offset:offset+5],'little');n,h=divmod(n,4096);f,ij=divmod(n,512);i,j=xy[ij]
        groups[f].append((i,j,h))
    output=bytearray(len(old));shorts=set();sum1446=0
    for f,targets in groups.items():
        F=Fs[f];E=base_exclusion(F,ns,D,through);uf=Components()
        for line,o in aligns[f]:
            for C in pencils[line]:uf.join_all([add(p,o) for p in C])
        mandatory_ids={uf.find(x) for x in F}
        sizes=Counter(uf.find(x) for x in range(N));mandatory=sum(sizes[x] for x in mandatory_ids)
        excluded={uf.find(x) for x in E}
        check(mandatory<=27 and mandatory_ids.isdisjoint(excluded),'bare contradiction')
        for i,j,h in targets:
            comp=uf.find(h)
            check(comp in excluded or (comp not in mandatory_ids and mandatory+sizes[comp]>27),
                  'prospective common point is not excluded')
            x,y=F[i],F[j];T=(x,y,h);t=add(x,add(y,h))
            arms={min(sub(a,b),sub(b,a)) for a,b in combinations(T,2)}
            check(len(arms)==(3 if t else 1),'invalid line orbit')
            if t==0:shorts.update(arms)
            for d in arms:
                k=d*N+t;bit=1<<(k%8);check(not ((old[k//8]|output[k//8])&bit),'duplicate previously rejected defect')
                output[k//8]|=bit;sum1446+=int(d==1446)
    check(output==decompress(mask['bitmask_zlib_base64']) and sha256(output).hexdigest()==mask['bitmask_sha256'],'mask differs from replay')
    check(sorted(shorts)==mask['new_short_directions'] and sum(x.bit_count() for x in output)==mask['cells'],'bad census')
    print(json.dumps({'verified_orbits':len(encoded)//5,'cells':mask['cells'],'new_shorts':sorted(shorts),
                      'r1446':sum1446,'witness_sha256':archive['sha256'],'mask_sha256':mask['bitmask_sha256']}))
if __name__=='__main__':main()

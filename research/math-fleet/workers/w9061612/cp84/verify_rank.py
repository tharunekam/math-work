"""Replay a (3,4,6) distance-rank row in canonical W05 order."""
from collections import Counter
from itertools import combinations
import hashlib,importlib.util,json,sys
from pathlib import Path
N=13
def ck(a,b):return (a,b-a) if b-a<=6 else (b,13+a-b)

def coordinate_lengths(J,K,w):
    e=[]
    for a in range(N):
        if (a-6)%N not in J:e.append((a,(a+6)%N))
        if a in J and not K>>a&1:e.append((a,(a+5)%N))
    ns=[sorted([b if a==i else a for a,b in e if i in (a,b)],key=lambda j:(j-i)%N) for i in range(N)]
    labels=sorted(set(w)-{'0'});assert 1<=len(labels)<=2
    def inc(i,a,b):
        h=[0,0];p,q=ns[i].index(a),ns[i].index(b)
        for z in range(min(p,q),max(p,q)):
            k=labels.index(w[ns[i][z]]);h[k]+=1 if q>p else -1
        return tuple(h)
    co={};comp={};sizes=[]
    for root in range(N):
        if root in co:continue
        co[root]=Counter();comp[root]=root;q=[(root,None,(0,0),1)];sizes.append(0)
        for i,pa,e,sign in q:
            sizes[-1]+=1
            for j in ns[i]:
                if j==pa:continue
                assert j not in co
                z=inc(i,ns[i][0] if pa is None else pa,j);h=tuple(a+b for a,b in zip(e,z))
                a=co[i].copy();a[h]+=sign;co[j]=a;comp[j]=root;q.append((j,i,h,-sign))
    assert sorted(sizes)==[3,4,6]
    out={}
    for a,b in combinations(range(N),2):
        if comp[a]!=comp[b]:continue
        d=co[b].copy();d.subtract(co[a]);v=Counter()
        for e,i in d.items():
            for f,j in d.items():
                h=tuple(a-b for a,b in zip(e,f));v[min(h,tuple(-a for a in h))]+=i*j
        out[ck(a,b)]=tuple(sorted((h,c) for h,c in v.items() if c))
    assert len(out)==24
    return out


def rows(path):
 raw=path.read_bytes()
 assert hashlib.sha256(raw).hexdigest()=='f1793cd9e2281f1acfffee3284650f958f5c2f8dd95cd8d08b5436da21762975'
 out=[]
 for line in raw.decode().splitlines():
  if line.startswith('shape '):
   _,s,_,m=line.split();J=tuple(map(int,s.rstrip(',').split(',')));M=int(m)
  else:
   _,w,_,r=line.split();out.append((J,M,w,r))
 assert len(out)==326
 return out

def check(n,line,engine):
 J,M,w,r=line
 forms=coordinate_lengths(J,M,w)
 counts,survivors=engine.verify(J,M,w,r)
 return {'position':n,'marked':J,'mask':M,'word':w,'within_component_distances':len(forms),'distinct_forms':len(set(forms.values())),'rank_assignments':sum(counts.values()),'counts':dict(counts),'surviving_ranks':survivors,'excluded':not survivors}

if __name__=='__main__':
 input_path=Path(sys.argv[1]);n=int(sys.argv[2]);assert 1<=n<=326
 audit_path=Path(sys.argv[3]);s=audit_path.read_bytes();assert hashlib.sha1(b'blob '+str(len(s)).encode()+b'\x00'+s).hexdigest()=='c45d375119571d8437c64384377a27fd10604e4f'
 spec=importlib.util.spec_from_file_location('w05_exact',audit_path);audit=importlib.util.module_from_spec(spec);spec.loader.exec_module(audit)
 audit.coordinate_lengths=coordinate_lengths
 print(json.dumps(check(n,rows(input_path)[n-1],audit),indent=2))

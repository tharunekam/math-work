"""Independently replay each eliminated signed model in a 36-support arc result.

Physical model IDs and the canonical input hash are asserted. When --all-partners is
passed, additionally replay all positive partner witnesses in the binary completion.
"""
import argparse,hashlib,itertools,collections,struct
from pathlib import Path
N=2187
neg=[0]*N
for x in range(1,N):neg[x]=(-x%3)+3*neg[x//3]
def add(x,y):
    z=0
    for power in (1,3,9,27,81,243,729):
        z+=power*((x//power+y//power)%3)
    return z
def rep(x):return min(x,neg[x])
def make_row(s,i,fields):
    signed=dict(zip(fields[::2],fields[1::2]))
    long=collections.defaultdict(set)
    for a,t in signed.items():
        if t:long[t].add(a)
    zero={a for a,t in signed.items() if not t}
    assert len(zero)==4 and len(long)==3 and all(len(x)==3 for x in long.values())
    K=frozenset({N*a for a in zero}|{N*min(v)+t for t,v in long.items()})
    S=zero|{1};other=frozenset(w for a,b in itertools.combinations(S,2) for w in (rep(add(a,b)),rep(add(a,neg[b]))))
    assert S.isdisjoint(other);return (s,i,frozenset(signed),frozenset(zero),other,K)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('rows','clauses','unary','report','positive_matrix'):p.add_argument(name,type=Path)
    p.add_argument('--all-partners',action='store_true');args=p.parse_args()
    data=args.rows.read_bytes()
    assert hashlib.sha256(data).hexdigest()=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    R={};S=[[] for _ in range(36)]
    for s,i,*f in struct.iter_unpack('<BH'+'HH'*13,data):
        r=make_row(s,i,f);R[s,i]=r;S[s].append((s,i))
    assert len(R)==59984
    clauses=[]
    for p in (args.clauses,args.unary):
        for line in p.read_text().splitlines():
            n,*c=map(int,line.split());assert len(set(c))==len(c)==n;clauses.append(frozenset(c))
    freq=collections.Counter(v for c in clauses for v in c)
    anchored=collections.defaultdict(list)
    for i,c in enumerate(clauses):anchored[min(c,key=lambda k:(freq[k],k))].append((i,c))
    def blocker(a,b=None):
        if b is not None:
            common=a[2]&b[2]
            if len(common)>1:return 'projective intersection'
            if common-a[3] or common-b[3]:return 'common nonshort'
            if a[4]&b[3] or b[4]&a[3]:return 'short cap'
            v=a[5]|b[5]
        else:v=a[5]
        for k in v:
            for i,c in anchored.get(k,()):
                if c<=v:return 'signed clause '+str(i)
        return None
    intrinsic=[];rounds=collections.defaultdict(list);expected={}
    for line in args.report.read_text().splitlines():
        kind,*ss=line.split();nums=tuple(map(int,ss))
        if kind=='unary':intrinsic.append(nums)
        elif kind=='arc':rounds[nums[0]].append(nums[1:])
        else:assert kind=='domain';expected[nums[0]]=nums[1]
    dead=set();result={}
    for z in intrinsic:
        reason=blocker(R[z]);assert reason;dead.add(z);result[str(z)]=reason
    for step in sorted(rounds):
        new=set()
        for s,i,target in rounds[step]:
            z=(s,i);assert z not in dead and z not in new and s!=target
            causes=[]
            for b in S[target]:
                if b in dead:continue
                why=blocker(R[z],R[b]);assert why is not None,(z,b)
                causes.append([b[1],why])
            assert causes
            new.add(z);result[str(z)]=[step,target,len(causes),hashlib.sha256(repr(causes).encode()).hexdigest()]
        dead.update(new)
    for s in range(36):assert expected[s]==len(set(S[s])-dead)
    records=args.positive_matrix.read_bytes();out=set();pairs=0
    for s,i,*w in struct.iter_unpack('<BH36H',records):
        z=(s,i);assert z in R and z not in dead and z not in out and w[s]==i;out.add(z)
        for h,j in enumerate(w):
            b=(h,j);assert b in R and b not in dead
            if h!=s and args.all_partners:
                assert blocker(R[z],R[b]) is None,(z,b);pairs+=1
    assert out==set(R)-dead
    import json
    print(json.dumps({'individually_replayed_losses':result,'retained_models':len(out),'indexed_positive_partner_entries':len(out)*35,'coordinate_replayed_positive_partners':pairs,'positive_matrix_sha256':hashlib.sha256(records).hexdigest(),'per_support':[expected[i] for i in range(36)]},separators=(',',':')))
if __name__=='__main__':main()

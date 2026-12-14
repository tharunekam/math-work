"""Independent coverage and witness-inventory check (not a primality test)."""
import collections, json, math, sys
lo,hi,M=1808757749704855,1999999999999999,7420738134810
f=[0,1]
while f[-1]<=hi:f.append(f[-1]+f[-2])
c=[1];t=1
while c[-1]<=hi:c.append(math.comb(2*t,t)//(t+1));t+=1
h=collections.Counter(f[s]+c[t] for s in range(2,len(f)) for t in range(1,len(c)) if f[s]+c[t]+3<=lo)
assert len(h)==2107 and sum(h.values())==2116 and max(h)+4094==lo
assert not any(lo-3 < x+y <= hi-3 for x in f[2:] for y in c[1:])
counts=collections.Counter();late=collections.Counter();classes=collections.Counter();lifts=collections.Counter()
minimum=10**9; minima=[]; late_min=10**9; late_minima=[]; distinct=idx=tests=0; prev=-1
with open(sys.argv[1]) as cl,open(sys.argv[2]) as stream:
    for row in cl:
        r,k=map(int,row.split());assert prev<r<M and r%2==1 and 117<=k<=120;prev=r
        classes[k]+=1
        for n in range(lo+(r-lo)%M,hi+1,M):
            lifts[k]+=1
            a,b,d,e,w=stream.readline().rstrip('\n').split('\t')
            a,b,d,e=map(int,(a,b,d,e));assert a==n and 0<=d<=b<=k
            ws=list(map(int,w.split(','))) if w else []
            assert len(ws)==d and all(x<y for x,y in zip(ws,ws[1:]))
            assert all(v in h and v%2==0 and n-v>4093 for v in ws)
            assert sum(h[v] for v in ws)==e
            counts[e]+=1;late[b]+=1;idx+=e;distinct+=d;tests+=b
            if e<minimum:minimum=e;minima=[]
            if e==minimum:minima.append([n,b,d,e,ws])
            if b<late_min:late_min=b;late_minima=[]
            if b==late_min:late_minima.append([n,b,d,e,ws])
    assert not stream.read(1)
print(json.dumps(dict(classes=classes,lifts=lifts,targets=sum(lifts.values()),indexed=idx,distinct=distinct,tests=tests,counts=counts,late=late,minima=minima,late_minima=late_minima),sort_keys=True,separators=(',',':')))

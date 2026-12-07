import json, math, sys
from collections import Counter
from pathlib import Path

root=Path(sys.argv[1]); data=json.loads((root/'cloud-census-pack.json').read_text())
old=json.loads((root/'census-core.json').read_text())
S=1<<60
named={int(p):json.loads((root/'staged-census'/f'hist-{p}.json').read_text()) for p in data['nine']}
def ceil(n,d):return (n+d-1)//d
graphs=json.loads((root/'fifteen-graphs.json').read_text())
S3=1051250311061909060391*S//(1<<72)
S5=945152969694934163780*S//(1<<72)
def phases(k):return [(h,g) for h in range(6) for g in range(6) if (h%3 or g%3) and int(h%3!=0 and g%3!=0)==k]
fib={}
for p in [3,7,23]:
    seq=[0,1]
    while len(seq)<61:seq.append((seq[-1]+seq[-2])%p)
    fib[p]=seq
low={}
for k in (0,1):
    for j,(h,g) in enumerate(phases(k)):
        sig=[]
        loc=[tuple((fib[p][2*h+12*a]+fib[p][2*g+12*b]**2)%p for p in [3,7,23]) for a in range(4) for b in range(4)]
        for s in range(483):
            r=(s%3,s//3%7,s//21);sig.append(sum(all(a!=b for a,b in zip(x,r)) for x in loc))
        low[k,j]=sig
def rank_min(p,bins,other):
    clip=S//8
    a=Counter();b=Counter()
    for v,m in bins:a[max(clip,v)]+=m
    a[clip]+=p-sum(a.values())
    for v in other:b[max(clip,v)]+=1
    assert sum(a.values())==sum(b.values())==p
    aa=sorted(a.items());bb=sorted(b.items());i=j=ac=bc=0;out=Counter()
    while i<len(aa) and j<len(bb):
        v,n=aa[i];w,m=bb[j];take=min(n-ac,m-bc);out[min(v,w)]+=take
        ac+=take;bc+=take
        if ac==n:i+=1;ac=0
        if bc==m:j+=1;bc=0
    assert sum(out.values())==p
    return list(out.items())
def phase_majorants(p,k,s,beta):
    arr=graphs[str(p)+'-'+str(k)]
    by=[]
    for r in range(p):
        levels=[0]*6
        for j in range(16):levels[arr[j][r]]+=low[k,j][s]
        rem=beta*256;acc=0
        for v in range(5,-1,-1):
            t=min(rem,levels[v]*S);rem-=t;acc+=t*v
        assert rem==0
        by.append(ceil(acc*S,256*beta*10))
    return by
print(2*483,S)
for k in (0,1):
    for s in range(483):
        beta=int(data['x'][7]['dyadic_survival'][k])+(data['x'][4]['binary_prefix_lower'][k][s]-1112)*S//4096
        odds=[0,S3,S5]
        providers=[]
        for p,h in named.items():
            oldbins=[(int(v),m) for v,m in h[k][s]]
            if p in (181,541):oldbins=rank_min(p,oldbins,phase_majorants(p,k,s,beta))
            providers.append((p,oldbins))
        for t in data['expanded']:
            O=t['T']//math.gcd(t['T'],12); total=16*O*O; odd=S
            for idx,q in enumerate((3,5)):
                if t['d']%q==0:odd=odd*int(odds[idx+1])//S
            bins=[(min(ceil(int(h)*S**3,total*beta*odd),int(t['prices'][k])),m) for h,m in t['hists'][k]]
            providers.append((int(t['p']),bins))
        delta=0
        for t in data['tail']:
            if 8*int(t['cap'][k])<=S:continue
            b=1+int(t['bound']); odd=S
            for idx,q in enumerate((3,5)):
                if t['d']%q==0:odd=odd*odds[idx+1]//S
            assert odd>=int(t['odd'])
            N=8*S*S//(beta*odd)
            delta+=ceil(t['slots']*N*S,b)
        assert 0<=delta<S
        print(k,s,old['by_binary_signature'][k][s],delta,len(providers))
        for p,bins in providers:
            c=Counter()
            for v,m in bins:
                if v>S//8:c[v]+=m
            assert all(v<=S and m>0 for v,m in c.items()) and sum(c.values())<=p
            print(p,len(c),' '.join(f'{v} {m}' for v,m in sorted(c.items())))

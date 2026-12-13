"""Exact partial autocorrelation decoder for all committed cut configurations."""
import itertools, json, math, sys
from collections import Counter, defaultdict

C = {'full': [(0,0),(1,0),(0,1),(1,1),(-1,0)],
     'redundant': [(0,0),(1,0),(0,1),(2,-1),(2,1)],
     'overfull': [(0,0),(1,0),(-1,0),(0,1),(0,-1),(2,-1),(2,1)],
     'triangle': [(0,0),(1,0),(0,1)]}
Z=(0,0); ONE=(1,0)
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def conj(a): return a[0],-a[1]
def norm(a): return a[0]**2+a[1]**2
def power(a,k):
    v=ONE
    for _ in range(k): v=mul(v,a)
    return v

def quotient_residue(v,m):
    u=mul(v,conj(m)); N=norm(m)
    return u[0]%N,u[1]%N

def analyze(case):
    name,slots,factors,signs,n,want,_,_=case
    s=list(map(int,signs)); gamma=ONE
    for f in factors: gamma=mul(gamma,f)
    h=conj(gamma); D=slots[-1]; P=norm(gamma); k=len(slots)-1
    digits=C[name]; words=[]; U=[]; seen=set()
    w=[mul(power(gamma,j),power(h,D-j)) for j in slots]
    for word in itertools.product(digits,repeat=k):
        v=Z
        for a,b in zip(word,w): v=add(v,mul(a,b))
        if v not in seen: seen.add(v); U.append(v); words.append(word)
    assert len(U)==n
    A=[add(u,w[-1]) if a else u for u,a in zip(U,s)]
    B=[u if a else add(u,w[-1]) for u,a in zip(U,s)]
    assert len(set(A+B))==2*n
    pairs=defaultdict(list)
    for i,j in itertools.combinations(range(len(slots)),2): pairs[slots[j]-slots[i]].append((i,j))
    lags=sorted(pairs,reverse=True)
    gaps={d:d-(lags[i+1] if i+1<len(lags) else 0) for i,d in enumerate(lags)}
    mods={d:power(h,gaps[d]) for d in lags}
    diff=set(sub(a,b) for a in digits for b in digits)
    digit_diffs=[diff]*k+[{(-1,0),Z,ONE}]
    # Independent product sums ignore all correlations between pairs. Their
    # maximum residue occupancy is a rigorous upper bound, not an actual palette.
    caps={}; sizes={}
    for d in lags:
        cand={Z}
        for i,j in pairs[d]:
            terms={mul(b,conj(a)) for a in digit_diffs[i] for b in digit_diffs[j]}
            cand={add(a,b) for a in cand for b in terms}
        sizes[d]=len(cand)
        caps[d]=max(Counter(quotient_residue(a,mods[d]) for a in cand).values())
    by_scalar=defaultdict(list); formal_to_scalar={}; seen_diff={}
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            label=norm(sub(a,b)); assert label>0
            diffword=tuple(sub(x,y) for x,y in zip(words[i],words[j]))+((s[i]+s[j]-1,0),)
            if diffword in seen_diff:
                assert seen_diff[diffword]==label
                continue
            seen_diff[diffword]=label
            f=[]
            for d in lags:
                v=Z
                for r,t in pairs[d]: v=add(v,mul(diffword[t],conj(diffword[r])))
                f.append(v)
            f.append((sum(map(norm,diffword)),0)); f=tuple(f)
            if f in formal_to_scalar: assert formal_to_scalar[f]==label
            else: formal_to_scalar[f]=label; by_scalar[label].append(f)
    assert len(by_scalar)==want
    observed={d:1 for d in lags}; nodes=0; certs=0; sharp=0
    def traverse(group,idx):
        nonlocal nodes,certs,sharp
        if len(group)==1: return
        assert idx<len(lags), 'constant term not uniquely recovered'
        d=lags[idx]; split=defaultdict(list)
        for a in group: split[a[idx]].append(a)
        vals=list(split); assert len(vals)<=caps[d]
        if len(vals)>1:
            nodes+=1; observed[d]=max(observed[d],len(vals)); a=vals[0]
            for b in vals[1:]:
                delta=sub(b,a); assert quotient_residue(delta,mods[d])==Z
                certs+=1; sharp+=norm(delta)==norm(mods[d])
        for small in split.values(): traverse(small,idx+1)
    for group in by_scalar.values(): traverse(group,0)
    cap_product=math.prod(caps.values()); observed_product=math.prod(observed.values())
    worst=max(map(len,by_scalar.values())); assert worst<=observed_product<=cap_product
    if cap_product==1: assert len(formal_to_scalar)==want
    return {'n':n,'name':name,'slots':slots,'P':str(P),'K':want,'formalK':len(formal_to_scalar),'differenceWords':len(seen_diff),
            'maxFormalFiber':worst,'capProduct':str(cap_product),'observedProduct':str(observed_product),
            'lagData':[[d,gaps[d],len(pairs[d]),sizes[d],caps[d],observed[d]] for d in lags],
            'branchNodes':nodes,'divisibilityChecks':certs,'sharpChecks':sharp}

def main():
    raw=json.load(open(sys.argv[1]))
    if isinstance(raw,dict): raw=[[x['name'],x['slots'],x['factors'],x['signs'],x['n'],x['optimizedK'],x['parityK'],x['unavoidable']] for x in raw['results']]
    results=[analyze(c) for c in raw]
    print(json.dumps({'cases':len(results),'edges':sum(x['n']**2 for x in results),'branchNodes':sum(x['branchNodes'] for x in results),'divisibilityChecks':sum(x['divisibilityChecks'] for x in results),'sharpChecks':sum(x['sharpChecks'] for x in results),'results':results},separators=(',',':')))
if __name__=='__main__': main()

"""Exact span-stratified mixed palette census for variable-radix seeds."""
import itertools,json,math
from experiment import add,mul,norm,sub,digest

def census(r):
    qs=r['qs'];P=math.prod(qs);b=len(qs);W=[]
    for word in itertools.product(*(range(q) for q in qs)):
        p=(0,0)
        for w,T,k in zip(r['weights'],r['seeds'],word):p=add(p,mul(w,T[k]))
        W.append((p,word,sum(word)%2))
    A=[(p,w) for p,w,c in W if not c][:-1];B=[(p,w) for p,w,c in W if c]
    intervals={};multiplicity={};by_gcd={};edges=0
    for p,w in A:
        for q,z in B:
            active=[j for j in range(b) if w[j]!=z[j]];u,v=active[0],active[-1]
            L=norm(sub(p,q));D=P//math.prod(qs[u:v+1]);assert L%D==0
            intervals.setdefault((u,v),set()).add(L)
            multiplicity[L]=multiplicity.get(L,0)+1;edges+=1
    for L in multiplicity:
        g=math.gcd(L,P);by_gcd[g]=by_gcd.get(g,0)+1
    labels=set(multiplicity);assert digest(labels)==r['hash']
    coverage=sum(map(len,intervals.values()));d_min=min(math.gcd(L,P) for L in labels);X=max(labels)
    budget=sum(X//math.gcd(L,P) for L in labels) # diagnostic only; not divisor-cover theorem
    del budget
    return dict(qs=qs,n=len(A),K=len(labels),edges=edges,hash=digest(labels),intervals=[[u,v,len(S),digest(S)] for (u,v),S in sorted(intervals.items())],sum_interval_palettes=coverage,overlap_savings=coverage-len(labels),gcd_counts=sorted(by_gcd.items()),X=X,d_min=d_min,max_label_fiber=max(multiplicity.values()))

if __name__=='__main__':
    print(json.dumps([census(r) for r in json.load(open('variable_radix.json'))],separators=(',',':')))

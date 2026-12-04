from fractions import Fraction as F
from itertools import product
import json, hashlib
Q=[(10,-2),(-3,11),(-10,18),(25,-17),(7,5),(4,8),(3,9),(0,12)]
def pairs(l):
    # Enumerate all signed divisors of l^2, not a bounded denominator scan.
    ans=set()
    for x in range(1,l*l+1):
        if l*l%x:continue
        for s in (-1,1):
            a=l+s*x;b=l+s*(l*l//x)
            if a*b==0 or a==b or a%2 or b%2:continue
            assert F(1,a)+F(1,b)==F(1,l)
            ans.add(tuple(sorted((a,b))))
    return sorted(ans)
def valid(es):
    out={};ins=set()
    for a,b in es:
        if a==b or a in out or b in ins:return False
        out[a]=b;ins.add(b)
    for a in out:
        seen=set()
        while a in out:
            if a in seen:return False
            seen.add(a);a=out[a]
    return True
# Use tagged high offsets until normalization so low label and negative high offset never collide.
def template(l,ds,dt,s):
    high=[(p-d//2,p+d//2) for p,dd in [(-l,ds),(l,tuple(-x for x in dt))] for d in dd]
    mn=min(0,*[x for e in high for x in e]);u=-mn
    es=[(a-mn,b-mn) for a,b in high]+[(u,-l)]
    if s==-1:es=[(b,a) for a,b in es]
    return tuple(sorted(es))
def residues(es):
    out={}
    for a,b in es:
        if a<0 and b<0:raise ValueError('low-low')
        if a>=0 and b>=0:terms=[(a+b,F(1,b-a))]
        elif a>=0:terms=[(2*(a-b),F(1,-b)),(2*(a+b),F(-1,-b))]
        else:terms=[(2*(b-a),F(-1,-a)),(2*(b+a),F(1,-a))]
        for p,r in terms:out[p]=out.get(p,F(0))+r
    return {p:r for p,r in out.items() if r}
def check(es):
    assert valid(es) and not residues(es)
    for mask in range(1, (1<<len(es))-1):assert residues([e for i,e in enumerate(es) if mask>>i&1])
    for n in (max(211,max(v for e in es for v in e)+100),max(347,max(v for e in es for v in e)+200),max(503,max(v for e in es for v in e)+300)):
        def val(x):return -x if x<0 else n-x
        assert sum(F(1,val(a)**2-val(b)**2) for a,b in es)==0

def slots(C):return {(u,k) for e in Q for k in range(2) for u in range(C-e[k]-8,-1,-8)}
def placements(C,es):
    sl=slots(C);roof=max(u for u,k in sl);span=max(x for e in es for x in e if x>=0)
    for shift in range(roof-span+1):
        row=tuple((a+shift if a>=0 else a,b+shift if b>=0 else b) for a,b in es)
        if all((v,k) in sl for e in row for k,v in enumerate(e) if v>=0):yield row

if __name__=='__main__':
    stats={};tiles=set()
    for l in range(1,26,2):
        ps=pairs(l);alltiles={template(l,a,b,s) for a,b,s in product(ps,ps,(-1,1))};good={x for x in alltiles if valid(x)};bounded={x for x in good if max(v for e in x for v in e if v>=0)<=72};
        for es in bounded:check(es)
        stats[l]={'pair_count':len(ps),'generated':len(alltiles),'valid':len(good),'span72':len(bounded)};tiles.update(bounded)
    placements_by_C={};examples={}
    for C in (42,50,58,66,74,82,90,94):
        rows={row for es in tiles for row in placements(C,es)};placements_by_C[C]=len(rows);examples[C]=sorted(rows)[:3]
        for row in rows:assert not residues(row) and valid(row)
    result={'label_stats':stats,'tiles':sorted(tiles),'placement_counts':placements_by_C,'examples':examples,'subset_checks':len(tiles)*30,'direct_exact_checks':len(tiles)*3}
    print(json.dumps(result,indent=2))
    # The exceptional single-bridge l=1 minimum: all terms at either pole
    # have distinct nonzero signed even differences.
    s10=sum((F(1,k) for k in range(2,12)),F(0))
    s9=sum((F(1,k) for k in range(2,11)),F(0))
    assert s9<2 and s10+F(1,12)-F(1,9)<2
    s8=sum((F(1,k) for k in range(2,10)),F(0))
    assert s8+F(1,10)+F(1,15)<2
    assert s8+F(1,11)+F(1,13)<2
    assert s8+F(1,12)+F(1,13)<2
    poss=[]
    for a,b in [(10,11),(10,12),(10,13),(10,14),(11,12)]:
        r=s8+F(1,a)+F(1,b)-2;assert r>0;poss.append((a,b,str(r)))
    left=(2,4,6,12);right=tuple(2*k for k in [2,3,4,5,6,7,8,9,10,14,-2520])
    assert sum((F(1,d) for d in left),F(0))==sum((F(1,d) for d in right),F(0))==1
    es=template(1,left,right,1);assert len(es)==16;check(es)
    print(json.dumps({'label1':{'candidate_positive_sets':poss,'left_d':left,'right_d':right,'edges':es,'span':max(v for e in es for v in e),'proper_subsets_checked':(1<<16)-2}},indent=2))

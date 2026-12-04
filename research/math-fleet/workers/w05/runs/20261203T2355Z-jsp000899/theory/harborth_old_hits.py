"""Enumerate all plane extensions of H8 with at least two old squared lengths.

Centers have been scaled by 2 relative to the unit square normalization. Each
candidate's two coordinates are in Q(sqrt(3),sqrt(U)) for its own U in Z[sqrt(3)].
Comparing E + F sqrt(U) to zero requires no common field for different U.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb
import json


def z(a,b=0): return (a,b)
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def mul(x,y): return (x[0]*y[0]+3*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sc(a,x): return (a*x[0],a*x[1])
def sq(x): return mul(x,x)
def sign(x):
    a,b=x
    if a*b>=0: return (a>0 or b>0)-(a<0 or b<0)
    delta=a*a-3*b*b
    return ((delta>0)-(delta<0))*((a>0)-(a<0))
def equalzero(c,e,U):
    # U>0. If c=e=0 the squared and sign conditions also hold.
    return sign(c)==-sign(e) and sq(c)==mul(sq(e),U)
def minus(P,Q): return (sub(P[0],Q[0]),sub(P[1],Q[1]))
def dot(v,w): return add(mul(v[0],w[0]),mul(v[1],w[1]))
def det(v,w): return sub(mul(v[0],w[1]),mul(v[1],w[0]))


S=[(z(0),z(0)),(z(2),z(0)),(z(2),z(2)),(z(0),z(2)),
   (z(1),z(0,-1)),(z(2,1),z(1)),(z(1),z(2,1)),(z(0,-1),z(1))]
D=sorted({dot(minus(x,y),minus(x,y)) for x,y in combinations(S,2)})
assert set(D)=={z(4),z(8),z(8,4),z(16,8)}
assert all(det(minus(p,q),minus(r,q))!=z(0) for p,q,r in combinations(S,3))
assert all(sum(dot(minus(w,p),minus(w,p))==dot(minus(w,q),minus(w,q)) for w in S)==2
           for p,q in combinations(S,2))


def enumerate_sites():
    raw=Counter(); candidates=[]; positive_height=0
    for i,j in combinations(range(8),2):
        A=S[i];v=minus(S[j],A); perp=(sc(-1,v[1]),v[0]);g=dot(v,v)
        # Distinct old radii at the two anchors by saturation of their bisector.
        for a,b in permutations(D,2):
            X=add(g,sub(a,b));U=sub(sc(4,mul(g,a)),sq(X))
            if sign(U)<=0: continue
            positive_height+=2
            for eps in [-1,1]:
                # q=A+(X*v+eps*sqrt(U)*perp)/(2g). Check every seed line.
                def on_line(h,k):
                    w=minus(S[k],S[h]);t=minus(A,S[h]);c=add(sc(2,mul(g,det(w,t))),mul(X,det(w,v)))
                    return equalzero(c,sc(eps,det(w,perp)),U)
                if any(on_line(h,k) for h,k in combinations(range(8),2)): continue
                hits=[]; spectrum=[]
                for h in range(8):
                    t=minus(A,S[h]);c=add(mul(g,add(a,dot(t,t))),mul(X,dot(t,v)));e=sc(eps,dot(t,perp))
                    sig=(c,e,U,g);spectrum.append(sig)
                    for radius in D:
                        if equalzero(sub(c,mul(g,radius)),e,U): hits.append((h,radius))
                assert len({h for h,_ in hits})==len({radius for _,radius in hits})==len(hits)
                assert (i,a) in hits and (j,b) in hits
                raw[len(hits)]+=1
                # Canonical anchor pair from at least two known palette hits.
                if [h for h,_ in hits[:2]]==[i,j]:
                    candidates.append({'anchors':[i,j],'a':a,'b':b,'epsilon':eps,'X':X,'U':U,'g':g,'hits':hits,'spectrum':spectrum})
    counts=Counter(len(row['hits']) for row in candidates)
    assert all(raw[t]==comb(t,2)*n for t,n in counts.items())
    return candidates,{'positive_height_signed_intersections':positive_height,'raw_admissible_by_hit_count':dict(raw),'distinct_admissible_by_hit_count':dict(counts)}

def radical_sign(a,b,U):
    sa,sb=sign(a),sign(b)
    if sa==0: return sb
    if sb==0 or sa==sb: return sa
    return sa*sign(sub(sq(a),mul(sq(b),U)))


def same_value(left,right):
    c,e,U,g=left;h,f,V,k=right
    # Equate A+B sqrt(U)+C sqrt(V) to zero. The sign test is essential
    # before replacing the equation by its square. The denominators are positive.
    A=sub(mul(c,k),mul(h,g));B=mul(e,k);C=sc(-1,mul(f,g))
    if sign(C)==0: return equalzero(A,B,U)
    if radical_sign(A,B,U)!=-sign(C): return False
    return equalzero(sub(add(sq(A),mul(sq(B),U)),mul(sq(C),V)),sc(2,mul(A,B)),U)


def group_spectra(candidates):
    groups=[]
    for index,p in enumerate(candidates):
        known={i for i,_ in p['hits']}
        new=[v for i,v in enumerate(p['spectrum']) if i not in known]
        assert len(new)==6
        for spectrum,indices in groups:
            if all(any(same_value(x,y) for y in spectrum) for x in new):
                indices.append(index)
                break
        else:
            groups.append((new,[index]))
    return groups


def maximum_compatible_orbit(rec, spare=0):
    # Center at (1,1), scale coordinates by 2g. The eight symmetries of
    # H8 act by sign changes and swapping coordinates. Work in F[sqrt(U)].
    i,j=rec['anchors'];A=S[i];v=minus(S[j],A);perp=(sc(-1,v[1]),v[0])
    X,U,g,e=rec['X'],rec['U'],rec['g'],rec['epsilon']
    def neg(w): return sc(-1,w[0]),sc(-1,w[1])
    def bsub(a,b): return sub(a[0],b[0]),sub(a[1],b[1])
    def badd(a,b): return add(a[0],b[0]),add(a[1],b[1])
    def bmul(a,b):
        return add(mul(a[0],b[0]),mul(U,mul(a[1],b[1]))),add(mul(a[0],b[1]),mul(a[1],b[0]))
    def bz(w): return equalzero(w[0],w[1],U)
    def delta(x,y): return bsub(x[0],y[0]),bsub(x[1],y[1])
    def dist(x,y):
        h,k=delta(x,y);return badd(bmul(h,h),bmul(k,k))
    def flat(x,y,t):
        h,k=delta(x,t);a,b=delta(y,t);return bz(bsub(bmul(h,b),bmul(k,a)))
    def unit_h(pt): return tuple((sc(2,mul(g,sub(w,z(1)))),z(0)) for w in pt)
    seed=[unit_h(pt) for pt in S]
    Q=tuple((add(sc(2,mul(g,sub(A[k],z(1)))),mul(X,v[k])),sc(e,perp[k])) for k in range(2))
    orbit=[]
    for x,y in [Q,Q[::-1]]:
        for h,k in product((False,True),repeat=2): orbit.append((neg(x) if h else x,neg(y) if k else y))
    assert not any(bz(dist(a,b)) for a,b in combinations(orbit,2))
    allowed=[(sc(4,mul(sq(g),d)),z(0)) for d in D]
    for c,f,_,_ in rec['spectrum']: allowed.append((sc(4,mul(g,c)),sc(4,mul(g,f))))
    extra=[];pair_ok={};pair_colour={}
    for a,b in combinations(range(8),2):
        d=dist(orbit[a],orbit[b]); pair_ok[a,b]=not any(flat(orbit[a],orbit[b],pt) for pt in seed)
        if any(bz(bsub(d,w)) for w in allowed): colour=-1
        else:
            colour=next((index for index,w in enumerate(extra) if bz(bsub(d,w))),None)
            if colour is None: colour=len(extra);extra.append(d)
        pair_colour[a,b]=colour
    for nodes in range(8,0,-1):
        for inds in combinations(range(8),nodes):
            pairlist=list(combinations(inds,2))
            if not all(pair_ok[p] for p in pairlist): continue
            if len({pair_colour[p] for p in pairlist if pair_colour[p]>=0})>spare: continue
            if not any(flat(orbit[a],orbit[b],orbit[c]) for a,b,c in combinations(inds,3)):
                return nodes
    raise AssertionError('Expected at least one admissible extension')


def independent_sum_intervals(candidates):
    # Directed integer enclosures with common denominator 2^80 for all values.
    # These only need to distinguish unequal sums, so connected overlapping
    # intervals provide an upper bound on the multiplicity of any true sum.
    from math import isqrt
    M=1<<80; rt=isqrt(3*M*M)
    def bound(v):
        a,b=v; lo=a*M+b*rt; hi=lo+b
        return min(lo,hi),max(lo,hi)
    def pmul(x,y):
        v=[a*b for a in x for b in y]
        return min(v)//M,-(-max(v)//M)
    def pdiv(x,y):
        assert y[0]>0
        low=min(a*M//b for a in x for b in y)
        high=max(-(-a*M//b) for a in x for b in y)
        return low,high
    intervals=[]
    for rec in candidates:
        forbidden={i for i,_ in rec['hits']}; C=z(0);E=z(0)
        for i,(a,b,U,g) in enumerate(rec['spectrum']):
            if i not in forbidden: C=add(C,a);E=add(E,b)
        lo,hi=bound(U); assert lo>0
        w=pmul(bound(E),(isqrt(M*lo),isqrt(M*hi)+1));v=bound(C)
        intervals.append(pdiv((v[0]+w[0],v[1]+w[1]),bound(g)))
    clusters=[]
    for lo,hi in sorted(intervals):
        if not clusters or clusters[-1][0]<lo: clusters.append([hi,1])
        else:
            clusters[-1][0]=max(hi,clusters[-1][0]);clusters[-1][1]+=1
    return Counter(k for _,k in clusters)


if __name__=='__main__':
    candidates,summary=enumerate_sites()
    groups=group_spectra(candidates)
    summary['identical_six_new_lengths_group_size_histogram']=dict(Counter(len(ids) for _,ids in groups))
    assert all(len(ids)==8 for _,ids in groups)
    summary['maximum_compatible_added_sites_by_pool_histogram']=dict(Counter(maximum_compatible_orbit(candidates[ids[0]]) for _,ids in groups))
    summary['independent_directed_sum_interval_cluster_sizes']=dict(independent_sum_intervals(candidates))
    summary['intersection_sizes_between_distinct_pools']=dict(Counter(sum(any(same_value(x,y) for y in B) for x in A) for (A,_),(B,_) in combinations(groups,2)))
    summary['max_two_old_cohort_by_pool_with_one_more_length']=dict(Counter(maximum_compatible_orbit(candidates[ids[0]],spare=1) for _,ids in groups))
    print(json.dumps(summary,sort_keys=True))

"""Prove the exact two-piece minimum on the closed C00 ray using rational arithmetic."""
from fractions import Fraction as Q
import hashlib
import json
from uniform_vega import adjacent


V=tuple(range(13))
HIGH={0,5,6,7,8}
EDGES=[(i,j) for i in V for j in V if i<j and adjacent(2,i,j)]
N=[tuple(j for j in V if adjacent(2,i,j)) for i in V]
BIAS=tuple(26 if i in HIGH else 0 for i in V)
SLOPE=tuple(-16 if i in HIGH else 10 for i in V)
CUT=Q(13,18)
PIECES=((Q(0),CUT,(338,-416,328),(0,1,4,6,9,10,11),7),
        (CUT,Q(1),(0,260,40),(0,1,4,6,9,11),10))


def intersect_nonnegative(interval,a,b):
    """Intersect an interval with the exact inequality a+b*t >= 0."""
    if interval is None:
        return None
    lo,hi=interval
    if not b:
        return interval if a>=0 else None
    zero=Q(-a,b)
    if b>0:
        lo=max(lo,zero)
    else:
        hi=min(hi,zero)
    return (lo,hi) if lo<=hi else None


def value(c,t):
    return c[0]+t*(c[1]+t*c[2])


def minimum(c,lo,hi):
    points=[lo,hi]
    critical=Q(-c[1],2*c[2]) if c[2]>0 else None
    if critical is not None and lo<critical<hi:
        points.append(critical)
    return min(value(c,t) for t in points),len(points)==3


def candidates():
    for mask in range(1<<13):
        full=tuple(i for i in V if mask>>i&1)
        a=65-sum(BIAS[i] for i in full)
        b=-sum(SLOPE[i] for i in full)
        cc=cl=ll=0
        for i,j in EDGES:
            if mask>>i&1 and mask>>j&1:
                cc+=BIAS[i]*BIAS[j]
                cl+=BIAS[i]*SLOPE[j]+SLOPE[i]*BIAS[j]
                ll+=SLOPE[i]*SLOPE[j]
        for pivot in V:
            if mask>>pivot&1:
                continue
            interval=intersect_nonnegative((Q(0),Q(1)),a,b)
            interval=intersect_nonnegative(interval,BIAS[pivot]-a,SLOPE[pivot]-b)
            neighbors=[i for i in N[pivot] if mask>>i&1]
            neighbor0=sum(BIAS[i] for i in neighbors)
            neighbor1=sum(SLOPE[i] for i in neighbors)
            coeff=(cc+a*neighbor0,cl+a*neighbor1+b*neighbor0,ll+b*neighbor1)
            yield mask,pivot,interval,coeff


def verify():
    done=feasible=0
    tests=[0,0]
    interior=[0,0]
    tight=[0,0]
    attaining=[False,False]
    classes=set()
    digest=hashlib.sha256()
    for mask,pivot,interval,c in candidates():
        done+=1
        record=[mask,pivot,None if interval is None else list(map(str,interval)),c]
        digest.update((json.dumps(record,separators=(',',':'))+'\n').encode())
        if interval is None:
            continue
        feasible+=1
        classes.add((interval,c))
        for j,(start,end,want,full,apex) in enumerate(PIECES):
            lo,hi=max(start,interval[0]),min(end,interval[1])
            if lo>hi:
                continue
            diff=tuple(a-b for a,b in zip(c,want))
            least,extra=minimum(diff,lo,hi)
            assert least>=0,(mask,pivot,lo,hi,c,want)
            tests[j]+=1
            interior[j]+=int(extra)
            tight[j]+=int(least==0)
            if pivot==apex and mask==sum(1<<i for i in full):
                assert c==want and lo==start and hi==end
                attaining[j]=True
    assert done==13*2**12 and feasible==24458 and all(attaining)
    p,q=PIECES[0][2],PIECES[1][2]
    assert value(p,CUT)==value(q,CUT)
    opt=Q(-p[1],2*p[2])
    assert minimum(p,0,CUT)[0]==value(p,opt)<minimum(q,CUT,1)[0]
    assert value(p,0)/Q(130**2)==Q(1,50) and value(q,1)/Q(130**2)==Q(3,169)
    return {'weights_denominator':130,'half_units':65,'energy_denominator':130**2,
            'all_endpoint_policies':done,'feasible_endpoint_policies':feasible,
            'distinct_feasible_polynomial_interval_pairs':len(classes),
            'candidate_record_sha256':digest.hexdigest(),'breakpoint':str(CUT),
            'piecewise_witnesses':[{'interval':[str(a),str(b)],'coefficients':coef,
                                    'full':full,'pivot':piv} for a,b,coef,full,piv in PIECES],
            'comparisons_by_piece':tests,'interior_critical_points_checked':interior,
            'comparisons_attaining_equality_somewhere':tight,'minimum_parameter':str(opt),
            'minimum_unordered_energy':str(value(p,opt)/130**2),
            'energy_at_breakpoint':str(value(p,CUT)/130**2)}


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))

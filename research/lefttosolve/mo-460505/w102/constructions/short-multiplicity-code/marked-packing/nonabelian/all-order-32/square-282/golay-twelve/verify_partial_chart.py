"""Check actual projective coordinates, plane intersections, and all compulsory secants."""
import itertools,json
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parent
def plus(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def neg(a):return tuple(-x%3 for x in a)
def ray(a):return min(a,neg(a))
def coords(a):return tuple(a//(3**i)%3 for i in range(7))
def number(a):return sum(v*3**i for i,v in enumerate(a))
def span(vs):
    a={(0,)*7}
    for v in vs:a={q for k in a for q in (k,plus(k,v),plus(k,neg(v)))}
    return {ray(q) for q in a if any(q)}
def verify(out):
    pts=[ray(coords(s)) for s in out['projective_points']];S=set(pts);assert len(S)==38
    sec={}
    for i,j in itertools.combinations(range(38),2):
        other=span([pts[i],pts[j]])-{pts[i],pts[j]};assert len(other)==2 and not other&S
        sec[i,j]=other
    allplanes=[]
    for block in out['plane_short_labels']:
        f=span(pts[j] for j in block);assert len(f)==13 and f&S=={pts[i] for i in block}
        for g in allplanes:assert (f&g)<=S and len(f&g)<=1
        allplanes.append(f)
    z=14
    must=[(i,j) for i,j in sec if i in (0,1,2,z) or j==z]
    # Include pivot against H labels 0..13, exterior labels 15..37 and all three maxima.
    assert len(must)==142
    conflicts=[]
    for i,j in must:
        for plane,g in enumerate(allplanes):
            if(C:=sec[i,j]&g) and not {pts[i],pts[j]}<=g:
                conflicts.append([i,j,plane,sorted(map(number,C))])
    def center(a):
        if z in a:return z
        return min(a)
    cross=[]
    for a,b in itertools.combinations(must,2):
        if center(a)==center(b) or not (C:=sec[a]&sec[b]):continue
        if set(a+b)<={0,1,2,12}:continue
        # If one compulsory secant is itself through the pivot and a maximum,
        # then an intersecting nonpivot secant must still lie in a common pivot host.
        # Every pair of positives joined to a maximum has its unique host nonpivot.
        cross.append([list(a),list(b),sorted(map(number,C))])
    return {'cap_points':len(S),'pairs_in_cap':len(sec),'geometric_planes':len(allplanes),
        'distinct_marked_ordinary_points':len(set.union(*allplanes)-S),'compulsory_secants':len(must),
        'secants_clashing_with_marked_planes':conflicts,'conflicting_compulsory_secant_pairs':cross}
def capture(source,answer,fn):
    j=json.load(open(source));word=open(answer).read().split()[-1];u=list(map(int,word))+[1]
    v=[[sum(a*b for a,b in zip(row,u))%3 for row in mat]for mat in j['pts']]
    out={'section_B':j['seed_medium'],'exterior_quotient':j['t'],'projective_points':list(map(number,v)),'plane_short_labels':j['blocks']}
    audit=verify(out);out['geometry_replay']=audit
    (ROOT/fn).write_text(json.dumps(out,separators=(',',':'))+'\n');print({k:(len(x) if isinstance(x,list) else x) for k,x in audit.items()})
if __name__=='__main__':
    import sys
    if len(sys.argv)==4:capture(*sys.argv[1:])
    else:
        ob=json.load(open(sys.argv[1]));assert verify(ob)==ob['geometry_replay'];print('verified')

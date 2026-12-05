"""Extract additional HPZ integral points by rational chords, and test every six-subset on the outer component."""
from sweep import *
from pair_bound import add

A,B=583680,18207
source=json.loads((DIR/'hpz-points.json').read_bytes())
def getmore():
    input_points=[((Q(x)-1696419)/9,Q(y,27)) for x,y in source['points']]
    for X,Y in input_points:assert Y**2==(X+A)*X*(X-B)
    old=set(input_points);steps=[];new=set(old)
    while new:
        extra=set()
        for P in new:
            for X,Y in old:
                for s in [1,-1]:
                    R=add(A,B,P,(X,s*Y))
                    if R is None:continue
                    if (9*R[0]).denominator==1 and (27*R[1]).denominator==1:extra.add((R[0],abs(R[1])))
        new=extra-old
        steps.append(len(new));old|=new
    return sorted(old),steps
if __name__=='__main__':
    points,steps=getmore()
    outer=[P for P in points if P[0]>B];bounded=sum(Y!=0 and X<B for X,Y in points)
    rec=dict(affineNonnegativeY=len(points),bounded=bounded,outer=len(outer),torsion=3,rounds=steps,fullPoints=[[9*X+1696419,27*Y] for X,Y in points],outerIndices=[i for i,(X,Y) in enumerate(points) if X>B])
    (DIR/'hpz-expanded.json').write_text(json.dumps(rec,default=str,separators=(',',':'))+'\n')
    result=sweep(A,B,outer)
    print(json.dumps(dict(outer=len(outer),**result),separators=(',',':'),default=str))

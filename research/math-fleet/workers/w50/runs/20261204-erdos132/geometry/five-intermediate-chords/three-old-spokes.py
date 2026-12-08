"""Canonical rational observer records with at least three spokes to old hues."""
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import argparse
import json
import runpy
from flint import fmpz_poly

triangle=runpy.run_path(str(Path(__file__).with_name("triangle-real-pencil.py")))
boundary=runpy.run_path(str(Path(__file__).with_name("triangle-real-boundary.py")))


def geometry(model):
    u=fmpz_poly([0,1])
    if model=="ap":
        b=1+u*u
        c,s=1-u*u,2*u
        D=b*b
        pins=[(D,0*u),(b*c,b*s),(b*c,-b*s),(c*c-s*s,2*c*s),(c*c-s*s,-2*c*s)]
        metric=1
    elif model=="triangle":
        pins,_,_,_,D=triangle["pin_data"](u)
        metric=3
    else:
        raise ValueError(model)
    def norm(x,y):
        return x*x+metric*y*y
    old=[]
    for p,q in combinations(pins,2):
        h=norm(p[0]-q[0],p[1]-q[1])
        if h not in old:
            old.append(h)
    assert len(old)==4 and all(norm(*p)==D*D for p in pins)
    return pins,D,old,metric,norm


def templates(model):
    pins,D,old,k,norm=geometry(model)
    for i,j,l in combinations(range(5),3):
        A,B=2*(pins[j][0]-pins[i][0]),2*k*(pins[j][1]-pins[i][1])
        C,F=2*(pins[l][0]-pins[i][0]),2*k*(pins[l][1]-pins[i][1])
        det=A*F-B*C
        for a,b,c in product(range(4),repeat=3):
            X=(old[a]-old[b])*F-B*(old[a]-old[c])
            Y=A*(old[a]-old[c])-(old[a]-old[b])*C
            labels=[det*det*h for h in old]
            spokes=[norm(X-det*p,Y-det*q) for p,q in pins]
            guards=[det,norm(X,Y),norm(X,Y)-D*D*det*det,*old,*(b-a for a,b in combinations(old,2))]
            for t in range(l):
                if t not in (i,j):
                    guards.extend(spokes[t]-h for h in labels)
            yield (i,j,l,a,b,c),(X,Y,det),spokes[i]-labels[a],guards


def axis_templates(model):
    pins,D,old,k,norm=geometry(model)
    axes=[]
    for p,q in combinations(pins,2):
        direction=(k*(q[1]-p[1]),p[0]-q[0])
        if not any(direction[0]*b==direction[1]*a for a,b in axes):
            axes.append(direction)
    assert len(axes)==7
    base=[*old,*(b-a for a,b in combinations(old,2))]
    for z,(dx,dy) in enumerate(axes):
        for i,j in combinations(range(5),2):
            den=2*(dx*(pins[j][0]-pins[i][0])+k*dy*(pins[j][1]-pins[i][1]))
            for a,b in product(range(4),repeat=2):
                if a==b:
                    continue
                X,Y=(old[a]-old[b])*dx,(old[a]-old[b])*dy
                labels=[den*den*h for h in old]
                spokes=[norm(X-den*p,Y-den*q) for p,q in pins]
                guards=[*base,den,norm(X,Y),norm(X,Y)-D*D*den*den]
                for l in range(5):
                    if l not in (i,j):
                        guards.extend(spokes[l]-h for h in labels)
                yield (z,i,j,a,b),(X,Y,den),spokes[i]-labels[a],guards


def combined_templates(model, axes):
    yield from templates(model)
    if axes:
        yield from axis_templates(model)


def supports(model, axes=False):
    generic=[]
    table=defaultdict(list)
    for i,(word,point,equation,guards) in enumerate(combined_templates(model,axes)):
        if any(not g for g in guards):
            continue
        if not equation:
            generic.append(i)
            continue
        q=equation//equation.gcd(equation.derivative())
        for guard in guards:
            q=q//q.gcd(guard)
            if q.degree()<1:
                break
        if q.degree()>0:
            for f,_ in q.factor()[1]:
                t=tuple(map(int,f))
                if boundary["has_real_root"](t):
                    table[t].append(i)
    return {"model":model,**({"axis_two_old":True} if axes else {}),"words":i+1,"generic":generic,"factors":len(table),
            "exceptional":[{"phase":p,"ids":ids} for p,ids in sorted(table.items())]}


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("model",choices=["ap","triangle"])
    p.add_argument("--axes",action="store_true")
    args=p.parse_args()
    print(json.dumps(supports(args.model,args.axes),separators=(",",":")))

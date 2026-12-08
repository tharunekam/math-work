"""Residue-field upper bounds for real algebraic three-old-spoke phases."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse,json,runpy
from flint import fmpz,fmpz_poly,nmod_poly

core=runpy.run_path(str(Path(__file__).with_name("three-old-spokes.py")))


def eval_mod(f,x,p):
    v=0
    for a in reversed(list(f)):
        v=(v*x+int(a))%p
    return v


def grade_positions(points,marked,k,p):
    def dist(a,b):
        return ((a[0]-b[0])**2+k*(a[1]-b[1])**2)%p
    pairs=[[dist(x,y) for y in points[:i]] for i,x in enumerate(points)]
    seed=tuple(range(marked))
    initial=Counter(pairs[i][j] for j,i in combinations(seed,2))
    hist=Counter()
    maximum=marked
    def visit(chosen,start,counts):
        nonlocal maximum
        maximum=max(maximum,len(chosen))
        if len(chosen)>=17:
            hist[len(chosen),sum(v<=len(chosen) for v in counts.values())]+=1
        for i in range(start,len(points)):
            if len(chosen)+len(points)-i<=maximum and len(chosen)+len(points)-i<17:
                break
            new=counts.copy()
            new.update(pairs[i][j] for j in chosen)
            if len(new)<=8:
                visit(chosen+(i,),i+1,new)
    visit(seed,marked,initial)
    return maximum,[[a,b,c] for (a,b),c in sorted(hist.items())]


def grade_factor(worddata,template,generic,model,all_fields=False):
    pins,D,old,k,_=core["geometry"](model)
    poly=worddata["phase"]
    f=fmpz_poly(poly)
    ids=[i for i in generic+worddata["ids"] if all(g%f!=0 for g in template[i][3])]
    if not ids or (not all_fields and len(ids)+6<17):
        return {"phase":poly,"records":len(ids),"upper":len(ids)+6,"large":[]}
    for p in (1009,2017,2521,3361,7561,10009,15121,20161,65521,65537,998244353):
        if not fmpz(p).is_prime():
            continue
        roots=nmod_poly(poly,p).roots()
        for alpha,_ in roots:
            t=int(alpha)
            val=lambda s:eval_mod(s,t,p)
            oldvals=set(map(val,old))
            if not val(D) or 0 in oldvals or len(oldvals)!=4:
                continue
            pts=[(val(x),val(y)) for x,y in pins]+[(0,0)]
            for i in ids:
                x,y,d=template[i][1]
                den=val(d)
                if not den:
                    break
                inv=pow(den,-1,p)
                pts.append((val(x)*inv%p,val(y)*inv%p))
            else:
                maximum,counts=grade_positions(pts,5,k,p)
                if all(rare>=2 for _,rare,_ in counts):
                    return {"phase":poly,"records":len(ids),"prime":p,"residue":t,"upper":maximum,"large":counts}
    return {"phase":poly,"records":len(ids),"pending":True}


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("source")
    cli.add_argument("--all-fields",action="store_true")
    args=cli.parse_args()
    src=json.loads(Path(args.source).read_text())
    model=src["model"]
    axes=src.get("axis_two_old",False)
    templates=list(core["combined_templates"](model,axes))
    assert len(templates)==src["words"] and len(src["generic"])+6<17
    selected=[q for q in src["exceptional"] if args.all_fields or len(q["ids"])+len(src["generic"])+6>=17]
    grades=[grade_factor(q,templates,src["generic"],model,args.all_fields) for q in selected]
    print(json.dumps({"model":model,"generic_upper":len(src["generic"])+6,
                      "total_factors":src["factors"],"grades":grades},separators=(",",":")))


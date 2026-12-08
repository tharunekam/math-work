"""Project an AP seed's observer incidence equations onto the circular phase.

Run with python-flint 0.9.0. Each input line is one row from export-four-spokes.js.
"""
import json
import sys
from collections import defaultdict
from flint import fmpz_mpoly_ctx, fmpz_poly

CTX = fmpz_mpoly_ctx.get(("u","v"))
ONE = fmpz_poly([1])
UPLUS = fmpz_poly([1,1])
UMINUS = fmpz_poly([-1,1])

def decode(rows):
    return CTX.from_dict({(i,j):int(a) for j,row in enumerate(rows)
                          for i,a in enumerate(row) if a != "0"})

def phase_support(m):
    coeff = m.to_dict()
    if not coeff:
        raise ValueError("unrestricted resultant")
    assert all(j == 0 for i,j in coeff)
    vals = [0] * (1+max(i for i,j in coeff))
    for (i,_),a in coeff.items():
        vals[i]=int(a)
    q=fmpz_poly(vals)
    if q.degree()<=0:
        return ONE
    q=q//q.gcd(q.derivative())
    q=q.gcd(fmpz_poly(list(q)[::-1]))
    for linear in (UPLUS,UMINUS):
        if q % linear == 0:
            q=q//linear
    return q//q.content() if q.degree()>0 else ONE

def safe_lcm(a,b):
    return (a//a.gcd(b))*b

def grade(data):
    if data.get("excluded"):
        return set(),False
    norm=decode(data["norm"])
    guards=list(map(decode,data["guards"]))
    groups=[list(map(decode,g)) for g in data["groups"]]
    return project_polynomials(norm, guards, groups)

def project_polynomials(norm, guards, groups, filter_phase=phase_support, components=None):
    if any(not guard for guard in guards):
        return set(),False
    groups=[group for group in groups if all(group)]
    seeds=[norm] if norm else min(groups,key=len) if groups else []
    if not seeds:
        if components is not None:
            components["global"]=None
        return set(),True
    values=set()
    for seed in seeds:
        if not seed:
            raise ValueError("empty projection seed")
        for f,_ in seed.factor()[1]:
            if any(g%f==0 for g in guards):
                continue
            if f.degrees()[1]==0:
                q=filter_phase(f)
            else:
                q=None
                for group in groups:
                    if any(h%f==0 for h in group):
                        continue
                    part=ONE
                    for h in group:
                        result=filter_phase(f.resultant(h,1))
                        if q is not None:
                            result=q.gcd(result)
                        part=safe_lcm(part,result)
                        if q is not None and part.degree()==q.degree():
                            break
                    q=part if q is None else q.gcd(part)
                    if q.degree()<1:
                        break
                if q is None:
                    if components is None:
                        return set(),True
                    key=tuple(sorted((a,int(b)) for a,b in f.to_dict().items()))
                    components[key]=f
                    continue
            if q.degree()>0:
                for t,_ in q.factor()[1]:
                    values.add(tuple(map(int,t)))
    return values,bool(components)

if __name__=="__main__":
    wild=[]
    incidence=defaultdict(list)
    words=0
    for line in sys.stdin:
        row=json.loads(line)
        assert row['i']==words
        words+=1
        polys,always=grade(row)
        if always:
            wild.append(row['i'])
        else:
            for p in polys:
                incidence[p].append(row['i'])
    if len(wild)>=10:
        raise ValueError("ten unconditional observer records")
    supports=[{'phasePolynomial':list(f),'ids':sorted(set(ids+wild))}
              for f,ids in sorted(incidence.items()) if len(set(ids+wild))>=10]
    extra={'merge':list(map(int,sys.argv[2:4]))} if len(sys.argv)==4 else {}
    print(json.dumps({'chart':int(sys.argv[1]),**extra,'words':words,'wild':wild,
         'factors':len(incidence),'largest':max([len(x)+len(wild) for x in incidence.values()]+[len(wild)]),
         'supports':supports},separators=(',',':')))



"""Use finite-field values and infinity limits to sieve divisors before exact norm recovery."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd,prod
from pathlib import Path
import argparse,hashlib,json,subprocess
from cycle_ratios import factor,qroot
from nine_prime_norm import EDGES,bit,norm_poly,sign
from relation_orbits import orbits

def residue_data(columns,p):
    rts={a*a%p:a for a in range(p)}
    points=[]
    for t in range(p):
        xs=[rts.get((t+c)%p) for c in columns]
        if None in xs:continue
        for s in range(16):
            x=[(1-2*bit(s,i))*u%p for i,u in enumerate(xs)]
            y=tuple((x[i]+x[j])%p for i,j in EDGES)
            assert 0 not in y
            points.append(y)
    infinity=[]
    for s in range(16):
        y=[]
        for i,j in EDGES:
            e=1-2*bit(s,i)
            if sign(s,(i,j))==1:
                v=2*e
            else:
                v=(columns[i]-columns[j])*pow(2*e,-1,p)
            y.append(v%p)
        infinity.append(y)
    return points,infinity

def residues(k,p,points,infinity):
    def value(y):
        a=prod(v for v,e in zip(y,k) if e>0)
        b=prod(v for v,e in zip(y,k) if e<0)
        return a*pow(b,-1,p)%p
    vals={value(y) for y in points}
    for s,y in enumerate(infinity):
        if sum(e*sign(s,edge) for e,edge in zip(k,EDGES))==0: vals.add(value(y))
    return vals

def run_one(k,roots,known,engine,mods,skip_norm):
    cols=[a*a for a in roots]
    pos=[i for i,e in enumerate(k) if e>0];neg=[i for i,e in enumerate(k) if e<0]
    H=prod(abs(cols[i]-cols[j]) for i,j in (EDGES[e] for e in neg))
    factors=Counter()
    for e,(i,j) in zip(k,EDGES):
        if e:
            assert abs(e)==1
            factors+=factor(roots[i]-roots[j])+factor(roots[i]+roots[j])
    filters=[]
    for p,finite,inf in mods:
        rs=residues(k,p,finite,inf)
        allowed={d%p for r in rs for d in (H*r,-H*r)}
        bits=''.join('1' if i in allowed else '0' for i in range(p))
        filters.append((len(allowed)/p,p,bits,rs))
    filters.sort(key=lambda row:(row[0],row[1]))
    data=f"{len(factors)} {len(filters)}\n"+''.join(f"{p} {e}\n" for p,e in sorted(factors.items()))+''.join(f"{p} {b}\n" for _,p,b,_ in filters)
    p=subprocess.run([str(engine.resolve())],input=data,capture_output=True,text=True,check=True)
    count,first,survivors=map(int,p.stderr.split())
    assert count==prod(e+1 for e in factors.values())
    Ds=sorted(map(int,p.stdout.split()))
    assert len(Ds)==len(set(Ds))==survivors
    signed=set()
    for d in Ds:
        for r in (F(d,H),-F(d,H)):
            if all(r.numerator*pow(r.denominator,-1,p)%p in vals for _,p,_,vals in filters):signed.add(r)
    known_x=[F(x)**2-cols[0] for x in known]
    known_hit=set()
    for t in known_x:
        xx=[qroot(t+c) for c in cols]
        assert None not in xx
        for s in range(16):
            x=[(1-2*bit(s,i))*u for i,u in enumerate(xx)]
            y=[x[i]+x[j] for i,j in EDGES]
            r=F(prod(y[i] for i in pos),prod(y[i] for i in neg))
            if H%r.denominator==0 and (H*r).denominator==1 and abs(int(H*r)) and prod(p**e for p,e in factors.items())%abs(int(H*r))==0:
                assert r in signed, ("known finite or infinite fiber rejected",t,r)
                known_hit.add((t,r))
    rows=set() if skip_norm else recover(cols,k,signed)
    if not skip_norm: assert {t for t,r in known_hit}.issubset(rows)
    return {"edge_vector":k,"positive_divisor_count":count,"first_four_survivors":first,"all_union_sieve_survivors":survivors,
            "filters_used":len(filters),"signed_ratio_count":len(signed),"ratios":list(map(str,sorted(signed))),
            "known_control_pairs":len(known_hit),"offsets":list(map(str,sorted(rows))),"verified_numerically":not skip_norm}

def recover(cols,k,signed):
    pos=[i for i,e in enumerate(k) if e>0];neg=[i for i,e in enumerate(k) if e<0]
    rows=set();cache={}
    for r in signed:
        poly=norm_poly(cols,pos,neg,r.numerator,r.denominator).sqf_part()
        coeffs=tuple(poly.all_coeffs())
        if coeffs not in cache:cache[coeffs]={F(v) for v in poly.ground_roots()}
        for t in cache[coeffs]:
            if all(qroot(t+c) is not None for c in cols):rows.add(t)
    return rows

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--seeds',type=Path,required=True);ap.add_argument('--table',type=int,required=True)
    ap.add_argument('--engine',type=Path,required=True);ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--orbits',nargs='*',type=int);ap.add_argument('--skip-norm',action='store_true');ap.add_argument('--max-prime',type=int,default=499)
    a=ap.parse_args();know,roots,_=json.loads(a.seeds.read_bytes())[a.table-1];cols=[v*v for v in roots]
    from sympy import primerange
    usable=[int(p) for p in primerange(3,a.max_prime+1) if len({c%p for c in cols})==5]
    mods=[(p,*residue_data(cols,p)) for p in usable]
    oo=sorted(orbits());ids=list(range(len(oo))) if a.orbits is None else a.orbits
    a.out.mkdir(exist_ok=True,parents=True)
    for i in ids:
        fp=a.out/f"orbit-{i:02d}.json"
        digest=hashlib.sha256(a.seeds.read_bytes()).hexdigest()
        if fp.exists():
            r=json.loads(fp.read_bytes())
            assert r["orbit"]==i and r["seed_sha256"]==digest and r["seed_table"]==a.table and r["max_prime"]==a.max_prime
            assert tuple(r["edge_vector"])==oo[i]
            if r["verified_numerically"] or a.skip_norm:continue
            rows=recover(cols,oo[i],list(map(F,r["ratios"])))
            r["offsets"]=list(map(str,sorted(rows)));r["verified_numerically"]=True
        else:
            r=run_one(oo[i],roots,know,a.engine,mods,a.skip_norm)
            r.update(orbit=i,seed_table=a.table,seed_sha256=digest,max_prime=a.max_prime)
        tmp=fp.with_suffix('.tmp');tmp.write_text(json.dumps(r,indent=2)+"\n");tmp.replace(fp)
        print(json.dumps({k:r[k] for k in ("orbit","positive_divisor_count","signed_ratio_count","known_control_pairs","offsets")}),flush=True)
if __name__=='__main__':main()

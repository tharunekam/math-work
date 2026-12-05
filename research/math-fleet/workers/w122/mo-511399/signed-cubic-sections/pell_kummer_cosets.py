"""Local squareclass obstructions for all 32 generic modulo-two classes on both Pell orbits."""
import json
from itertools import product
from math import gcd,lcm
from conic_sections import root
from functools import lru_cache
seeds=[(4,27),(47,274)]
moduli=[16,128,512,27,81,25,49,121,169,17,19,23,29,31,37,41,43,47,53]
def orbit(seed,m):
    t,s=seed;seen=set();out=[]
    while (t%m,s%m) not in seen:
        t,s=t%m,s%m;seen.add((t,s));out.append((t,s))
        t,s=1057*t+184*s+736,6072*t+1057*s+4232
    assert (t%m,s%m)==out[0];return out
def codes():
    return list(product(range(2),range(2),range(2),(0,3)))
def vectors(t,s,m):
    b=12*t+7;c=12*t*t+19*t+8;A=b*c;roots=[-b,-c,-A]
    xx=[0,4*t+1,(21*t+13+3*s)//2];assert (21*t+13+3*s)%2==0
    v=[[((A*x-e)%m) for e in roots] for x in xx]
    # Positive-component torsion at e=-b.
    T=[((roots[0]-roots[1])*(roots[0]-roots[2]))%m,(roots[0]-roots[1])%m,(roots[0]-roots[2])%m]
    return v,T,A,roots
def table(m):
    codes0=codes();out=[];squares={v*v%m for v in range(m)}
    for seed in seeds:
        phases=orbit(seed,2*m);allowed={c:[] for c in codes0}
        for j,(t,s) in enumerate(phases):
            V,T,A,ee=vectors(t,s,m)
            tests={}
            for code in codes0:
                d=tuple((pow(V[0][l],code[0])*pow(V[1][l],code[1])*pow(V[2][l],code[2])*(T[l] if code[3] else 1))%m for l in range(3))
                if d not in tests:
                    tests[d]=any(all(d[k]*(A*x-ee[k])%m in squares for k in range(3)) for x in range(m))
                if tests[d]:allowed[code].append(j)
        out.append((len(phases),allowed))
    return out
def run():
    raw={m:table(m) for m in moduli}
    result=[]
    for i,seed in enumerate(seeds):
        rows=[]
        for code in codes():
            ob=[m for m in raw if not raw[m][i][1][code]]
            if not ob:
                # Empty intersections can also arise across moduli when the allowed Pell exponents disagree.
                constraints=sorted([(period,set(dic[code]),m) for m,data in raw.items() for period,dic in [data[i]] if len(dic[code])<period],key=lambda c:len(c[1])/c[0])
                active={0};period=1;used=[]
                for p,a,m in constraints:
                    L=lcm(period,p)
                    if L>150000:continue
                    active={n for n in range(L) if n%period in active and n%p in a};period=L;used.append(m)
                    if not active:break
                if not active:ob=used
            rows.append(dict(code=code,obstructions=ob))
        print(seed,'possible',[r['code'] for r in rows if not r['obstructions']],flush=True)
        result.append(dict(seed=seed,classes=rows))
    (root/'pell-kummer-cosets.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
if __name__=='__main__':run()

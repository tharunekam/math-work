"""Rebuild the split-prime certificate by local chords and two-variable determinants."""
import ast
import hashlib
import itertools
import json
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "c" / "chabauty43"
P = 449
MOD = P**2
HIGH = P**4


def f6(r):
    return r**6 - 6*r**4 - 6*r**3 + 54*r**2 - 12*r + 14


def reconstruct(r):
    eta = -(34*r**5 + 47*r**4 - 224*r**3 + 506*r**2 + 6784*r + 2852)*pow(321,-1,HIGH) % HIGH
    v = eta*pow(27,-1,HIGH) % HIGH
    s = -(27*v**3+32*v**2-56*v-4)*pow(20*v**2-8*v-16,-1,HIGH) % HIGH
    assert (s*s+5) % HIGH == 0
    alpha = eta+32+20*s
    beta = -1512-216*s+eta*alpha
    delta = (486**2+alpha*486*17+beta*17**2) % HIGH
    q2, q1, q0 = 32-20*s, -1512+216*s, -2916+11664*s
    h = (eta**3+q2*eta**2+q1*eta+q0) % HIGH
    cap = delta*h
    a = delta*(3*eta**2+2*q2*eta+q1)
    b = delta**2*h*(3*eta+q2)
    c = delta**3*h**2
    dc = a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
    assert dc % P and cap % P
    return tuple(t % HIGH for t in (eta,cap,a,b,c))


def add(pt, qt, a, b, modulus, doubling=False):
    x, y = pt
    u, v = qt
    if doubling:
        slope = (3*x*x+2*a*x+b)*pow(2*y,-1,modulus) % modulus
    else:
        slope = (v-y)*pow(u-x,-1,modulus) % modulus
    new_x = (slope*slope - a - x - u) % modulus
    return new_x, (slope*(x-new_x)-y) % modulus


def chord_log(pt, a, b, group_size):
    """Walk to -pt modulo p. The reciprocal of the last chord slope is z modulo p²."""
    x,y = (t % MOD for t in pt)
    assert y % P
    multiple = add((x,y),(x,y),a,b,MOD,True)
    d = 3
    while (multiple[0]-x) % P:
        multiple = add(multiple,(x,y),a,b,MOD)
        d += 1
        assert d <= group_size
    assert (multiple[1]+y) % P == 0 and group_size % d == 0
    s = (multiple[0]-x) * pow(multiple[1]-y,-1,MOD) % MOD
    assert s % P == 0
    return (s//P)*pow(d,-1,P) % P


def reconstruct_rows(i, val, sqrt_table):
    root,eta,cap,a,b,c,xp,yp,xh,yh,xq,yq = val
    assert f6(root) % HIGH == 0
    assert (eta,cap,a,b,c) == reconstruct(root)
    def cubic(x):
        return ((x+a)*x+b)*x+c
    for x,y in ((xp,yp),(xh,yh),(xq,yq)):
        assert (cubic(x)-y*y) % HIGH == 0
    assert add((xh,yh),(xh,yh),a,b,HIGH,True) == add((xp,yp),(xq,yq),a,b,HIGH)
    assert ((27*18-17*eta)*xp-17*cap) % HIGH == 0
    assert ((162-eta)*xq-cap) % HIGH == 0
    points = [(x,y) for x in range(P) for y in sqrt_table.get(cubic(x)%P,())]
    order = len(points)+1
    lp,lh,lq = (chord_log(pt,a,b,order) for pt in ((xp,yp),(xh,yh),(xq,yq)))
    assert (lq+lp-2*lh) % P == 0 and order % P
    embed = (i,root%P,order,lp,lh,eta%P,cap%P)
    rows = [(i,eta%P,-1,-1,eta//P%P,0,0)]
    for x,y in points:
        if y:
            xx = x
            yy = (y+P*(((cubic(x)-y*y)//P)*pow(2*y,-1,P))) % MOD
            logarithm = chord_log((xx,yy),a,b,order)
        else:
            xx = (x-pow(3*x*x+2*a*x+b,-1,P)*cubic(x)) % MOD
            yy = logarithm = 0
        assert (cubic(xx)-yy*yy)%MOD == 0
        if x:
            t = (eta+cap*pow(xx,-1,MOD)) % MOD
            tangent = -2*yy*cap*pow(xx,-2,P) % P
            r = t % P
        else:
            t = xx*pow(eta*xx+cap,-1,MOD) % MOD
            tangent = 2*yy*cap*pow(eta*xx+cap,-2,P) % P
            r = P
        rows.append((i,r,x,y,(t//P-tangent*logarithm)%P,tangent*lp%P,tangent*lh%P))
    return embed, rows


def solutions(tup):
    c,a,b = tup[0][-3:]
    eqs = [((d[-2]-a)%P,(d[-1]-b)%P,(c-d[-3])%P) for d in tup[1:]]
    for (u,v,w),(x,y,z) in itertools.combinations(eqs,2):
        det = (u*y-x*v)%P
        if det:
            m = (y*w-v*z)*pow(det,-1,P)%P
            n = (u*z-x*w)*pow(det,-1,P)%P
            if all((aa*m+bb*n-cc)%P==0 for aa,bb,cc in eqs):
                return [(m,n,det)]
            return []
    # A deficient coefficient matrix requires checking consistency too.
    return [(m,n,0) for m in range(P) for n in range(P)
            if all((aa*m+bb*n-cc)%P==0 for aa,bb,cc in eqs)]


def main():
    lines = (SOURCE/"local_data.txt").read_text().splitlines()
    expected = json.loads((SOURCE/"intersection.json").read_text())
    exact = dict(ast.literal_eval(s[6:]) for s in lines if s.startswith("EXACT "))
    reported = {tuple(ast.literal_eval(s[4:])) for s in lines if s.startswith("ROW ")}
    roots = [r for r in range(P) if f6(r)%P==0]
    assert len(roots) == 6 and roots == [exact[i][0]%P for i in range(1,7)]
    squares = defaultdict(list)
    for y in range(P):
        squares[y*y%P].append(y)
    embs = []
    rebuilt = set()
    groups = defaultdict(lambda: defaultdict(list))
    for i in range(1,7):
        emb, rows = reconstruct_rows(i,exact[i],squares)
        embs.append(emb)
        for row in rows:
            rebuilt.add(row)
            groups[row[1]][i].append(row)
    assert rebuilt==reported and embs==list(map(tuple,expected["embeddings"]))
    minor=(embs[0][3]*embs[1][4]-embs[0][4]*embs[1][3])%P
    assert minor==276
    common=sorted(r for r,places in groups.items() if len(places)==6)
    nt=0
    survivors={}
    for r in common:
        for t in itertools.product(*(groups[r][i] for i in range(1,7))):
            nt+=1
            for m,n,minor2 in solutions(t):
                assert minor2
                pts=tuple((v[2],v[3]) for v in t)
                survivors[r,m,n,pts]=minor2
    assert len(survivors)==8
    requested = {(r["Tmod"],r["m"],r["n"],tuple(map(tuple,r["residue_points"])))
                 for r in expected["surviving_mod_p2"]}
    assert requested==set(survivors)
    keep=[]
    digits={}
    for row in expected["surviving_mod_p2"]:
        r,m,n=row["Tmod"],row["m"],row["n"]
        pts=tuple(tuple(xy) for xy in row["residue_points"])
        assert (r,m,n,pts) in survivors
        if r!=92:
            tag,sgn=row["exact_point"],row["sign"]
            k=6 if tag=="P18" else 10
            assert tag in ("P18","P6") and sgn in (1,-1)
            assert ((m,n)==(sgn%P,0) if k==6 else (m,n)==((-sgn)%P,(2*sgn)%P))
            assert all((vals[k]%P,sgn*vals[k+1]%P)==pts[i-1] for i,vals in exact.items())
            keep.append([tag,sgn])
        else:
            # Center each branch independently at an actual Hensel-lifted cubic root.
            rho=exact[3][1]
            ds=[]
            for i in (1,3,5,6):
                eta,cap,a,b,c=exact[i][1:6]
                x0,y0=pts[i-1]
                if x0==-1:
                    assert i==3 and y0==-1
                    center=eta
                    k=cap%P
                else:
                    assert y0==0 and x0
                    xx=x0
                    for power in (P**2,P**4):
                        xx = (xx-(((xx+a)*xx+b)*xx+c)*pow(3*xx**2+2*a*xx+b,-1,power))%power
                    assert (((xx+a)*xx+b)*xx+c)%HIGH==0
                    center=(eta+cap*pow(xx,-1,HIGH))%HIGH
                    k= -cap*(3*xx**2+2*a*xx+b)*pow(xx,-2,P) % P
                assert center==rho
                ds.append(k*(m*embs[i-1][3]+n*embs[i-1][4])**2%P)
            assert ds==row["branch_quadratic_digits"] and len(set(ds))>1
            digits[f"{m},{n}"]=ds
    assert sorted(keep)==[["P18",-1],["P18",1],["P6",-1],["P6",1]]
    ct=expected["counts"]
    assert [len(common),nt,len(survivors),len(keep)]==list(ct.values())
    print(json.dumps({"frozen_manifest_sha256":hashlib.sha256((SOURCE/"MANIFEST.sha256").read_bytes()).hexdigest(),
          "checker_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          "roots":roots,"embeddings":embs,"local_points":len(rebuilt),"unit_minor":minor,
          "common_reductions":common,"residue_tuples":nt,"mod_p2_tuples":len(survivors),
          "mod_p3_branch_digits":digits,"controls":keep},indent=2))


if __name__=="__main__":
    main()

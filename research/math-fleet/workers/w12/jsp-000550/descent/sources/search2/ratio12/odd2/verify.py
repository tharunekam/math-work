"""Verify both complete bad-place maps, both CRT lifts, and the relevant global saturation."""
import argparse,json,math,subprocess
from pathlib import Path
from cells import D,ev,getcells
from export import data
from generate import run
from lifts import good_data,lift
HERE=Path(__file__).resolve().parent

def quorem(poly,r,p):
    q=[0]*(len(poly)-1)
    for i in reversed(range(len(q))):
        q[i]=(poly[i+1]+r*(q[i+1] if i+1<len(q) else 0))%p
    return q,(poly[0]+r*q[0])%p

def rank(rows,p):
    A=[r.copy() for r in rows];i=0
    for j in range(6):
        k=next((k for k in range(i,len(A)) if A[k][j]%p),None)
        if k is None:continue
        A[i],A[k]=A[k],A[i]
        u=pow(A[i][j],-1,p);A[i]=[v*u%p for v in A[i]]
        for k in range(i+1,len(A)):
            c=A[k][j];A[k]=[(v-c*w)%p for v,w in zip(A[k],A[i],strict=True)]
        i+=1
    return i

def group_order(p):
    qr={k*k%p for k in range(1,p)}
    def leg(a):return 0 if not a%p else 1 if a%p in qr else -1
    n1=2+sum(1+leg(ev(D,k)) for k in range(p))
    # F_(p^2) has p embedded base-field elements followed by conjugate pairs.
    n2=2+sum(1+int(ev(D,k)%p!=0) for k in range(p))
    for s in range(p):
        for n in range(p):
            if leg(s*s-4*n)!=-1:continue
            a=b=0
            for c in reversed(D):
                a,b=(b+a*s)%p,(c-a*n)%p
            n2+=2*(1+leg(a*a*n+a*b*s+b*b))
    return (n1*n1+n2)//2-p

def run_saturation(gp):
    relevant=[3,5,7,11,23]
    records=[]
    for l in (HERE/'../../../c/ratio12/oddsat2.txt').read_text().splitlines():
        if l.startswith('ROW '):
            row=json.loads(l[4:])
            if row[0] in relevant:records.append(row)
    for q in relevant:
        assert rank([r for ell,p,h,r in records if ell==q],q)==6
    script='read("../odd/arithmetic.gp");\nread("saturation.gp");\n'+''.join(f'checkRow({q},{p},{h},{w});\n' for q,p,h,w in records)
    r=subprocess.run([gp,'-fq'],cwd=HERE,input=script,text=True,capture_output=True,check=True)
    assert not (r.stderr or r.stdout)
    assert [group_order(p) for p in (7,17,19)]==[143,483,592]
    for q in {2,3,5,7,11,13,17,19,23,37}:
        assert math.gcd(*(h for p,h in zip((7,17,19),(143,483,592),strict=True) if p!=q))%q!=0
    return len(records)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--gp',default='gp')
    gp=parser.parse_args().gp
    facts={}
    for p,r,ells,nE in [(71,28,[2,5,7,11],77),(401,108,[2,3,5,23],414)]:
        q,rem=quorem(list(D),r,p);assert not rem
        q,rem=quorem(q,r,p);assert not rem and ev(q,r)%p
        assert ev(D,r)%(p*p)!=0
        qr={a*a%p for a in range(1,p)};assert ev(q,r)%p in qr
        ne=2+sum(1+(0 if not ev(q,t)%p else 1 if ev(q,t)%p in qr else -1) for t in range(p))
        assert ne==nE
        # GCD's absence over algebraic closure verifies the quartic is smooth.
        start=f'q=Mod(1,{p})*Polrev({q}); print(poldegree(gcd(q,deriv(q))));\n'
        g=subprocess.run([gp,'-fq'],input=start,text=True,capture_output=True,check=True)
        assert not g.stderr and g.stdout=='0\n'
        rows=getcells(p)
        assert 'listOdd='+str([list(c) for c in rows])+';\n'==(HERE/f'cells{p}.gp').read_text()
        for ell in ells:assert run(gp,p,ell)==(HERE/f'p{p}k{ell}.txt').read_text()
        facts[p]=(nE,(p-1)*nE,len(rows))
    bd=data();assert json.loads(json.dumps(bd))==json.loads((HERE/'coupled.json').read_text())
    for p in bd:assert math.prod(bd[p]['factor_orders'])==facts[p][1]==math.lcm(*bd[p]['factor_orders'])
    old=[json.loads(l) for l in (HERE/'../witness6048/witnesses.jsonl').read_text().splitlines()]
    got=[lift(w,good_data(),bd) for w in old]
    assert [json.loads(json.dumps(w)) for w in got]==[json.loads(l) for l in (HERE/'lifted.jsonl').read_text().splitlines()]
    print(json.dumps({'bad_places':facts,'saturation_rows':run_saturation(gp),'modulus':got[0]['modulus'],'masks':[w['mask'] for w in got]},indent=2))

if __name__=='__main__':main()

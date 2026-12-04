"""Replay all chosen minors with a certified independent integer evaluation oracle."""
from pathlib import Path
from hashlib import sha256
import itertools
import json
import subprocess
import sympy as s

HERE=Path(__file__).resolve().parent
SRC=HERE.parent/'checkpoint-polynomial'/'elliptic-search'
manifest=SRC.parent/'SHA256SUMS'
k=s.Symbol('k')
checked=[]
def word(x): return x or '-'
def row_order(d,j,h,r):
    n1,n2=d-1-j,d-1-h
    if r<n1: return r+j+1
    if r<n1+n2: return r-n1+h+1
    return r-n1-n2+d
def labels():
    slots=[('I',(0,1)),('O',(0,2)),('Z',(0,2)),('P',(1,2)),('Q',(1,2))]
    for select in itertools.product((False,True),repeat=5):
        parts=['','','']
        for (c,ij),chosen in zip(slots,select):
            if chosen:
                for i in ij: parts[i]+=c
        if len(parts[0])%2 and not len(parts[1])%2: yield tuple(parts)
def audit_case(d,r):
    a,b,c=r['label']
    l,j,h=(d-len(a))//2,(d+1-len(b))//2,(d+2-len(c))//2
    ids=r['minor_rows']; q=l+1
    assert len(set(ids))==q and all(0<=x<3*d-2-j-h for x in ids)
    weight=sum(row_order(d,j,h,x) for x in ids)-l*q//2
    bits=3+13*q+q*q+7*weight
    request=' '.join(map(str,[d,bits,a,word(b),c,*ids]))+'\n'
    result=subprocess.run([str(HERE/'minor.run')],input=request,text=True,capture_output=True,check=True)
    words=result.stdout.strip().split(); assert words[-1]=='!'
    coefs=[int(t,16) for t in words[:-1]]
    assert len(coefs)==1+r['degree'] and len(coefs)<=1+3*weight and coefs[-1]
    p=s.Poly.from_list(list(reversed(coefs)),gens=k,domain=s.ZZ)
    # Factor over QQ; the admissible rational roots are exactly the in-range linear factors.
    linear=[]
    for f,e in p.factor_list()[1]:
        if f.degree()==1:
            z=-f.TC()/s.Rational(f.LC())
            if 0<abs(z)<1: linear.append(z)
    roots=list(map(str,sorted(linear)))
    assert roots==r['candidates'],(d,r['label'],roots,r['candidates'])
    if roots: assert (d,a,b,c,roots)==(5,'Z','PQ','ZPQ',['1/2'])
    coeff_hash=sha256(' '.join(words[:-1]).encode()).hexdigest()
    return dict(d=d,labels=[a,b,c],degree=p.degree(),q=q,encoding_bits=bits,roots=roots,coefficient_sha256=coeff_hash)
if __name__=='__main__':
    for d in range(3,24,2):
        rows=json.loads((SRC/f'pade-degree-{d}.json').read_text())
        assert len(rows)==8 and {tuple(r['label']) for r in rows}==set(labels())
        for r in rows: checked.append(audit_case(d,r))
        print('finished',d,len(checked),flush=True)
        body=dict(manifest_sha256=sha256(manifest.read_bytes()).hexdigest(),cases=checked,count=len(checked),complete=len(checked)==88)
        (HERE/'replay.json').write_text(json.dumps(body,indent=2)+'\n')

#!/usr/bin/env python3
"""Complete divisor enumeration with recursively verified primality certificates.
SymPy is used only to discover factorizations; verify_prime uses exact arithmetic.
"""
from math import gcd, prod
from sympy import factorint
from itertools import product
import json
import signal
from pathlib import Path

class Unfinished(Exception): pass

def timeout(_sig, _frame): raise Unfinished('factor search timed out')
signal.signal(signal.SIGALRM, timeout)

def factor(n):
    f = {int(p):int(e) for p,e in factorint(n).items()}
    assert prod(p**e for p,e in f.items()) == n
    return f

def certify(p, cert):
    if p in cert: return
    if p==2:
        cert[p]={'a':1,'f':{}}; return
    f=factor(p-1)
    for r in f: certify(r,cert)
    for a in range(2,200):
        if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//r,p)-1,p)==1 for r in f):
            cert[p]={'a':a,'f':f}; return
    raise Unfinished(f'no primitive-root certificate for {p}')

def verify_prime(p, cert, verified):
    if p in verified: return
    row=cert[p]; a=row['a']; f=row['f']
    if p==2:
        assert a==1 and not f
    else:
        assert p>2 and 1<a<p and f
        assert all(2<=r<p and e>=1 for r,e in f.items())
        assert prod(r**e for r,e in f.items())==p-1
        for r in f: verify_prime(r,cert,verified)
        assert pow(a,p-1,p)==1
        assert all(gcd(pow(a,(p-1)//r,p)-1,p)==1 for r in f)
    verified.add(p)

def enumerate_divisor_chart(h, f):
    q=1<<h; M=2*q-1; S=q*q-q+1; C=(h+2)//2
    checked=0; out=set()
    options=[[(p**i,p**j,p**(e-i-j)) for i in range(min(1,e)+1) for j in range(e-i+1)] for p,e in sorted(f.items())]
    for tup in product(*options):
        v,U,W=(prod(row[z] for row in tup) for z in range(3))
        if U>W: continue
        checked+=1
        assert v*U*W==M
        total=U+W
        if total%6: continue
        j=(total & -total).bit_length()-2
        assert j>=0
        V=1<<j; w=total//(6*V)
        assert w%2 and total==6*w*V
        c=h-2*j
        if not 2<=c<=C: continue
        k=(h+c)//2; assert 2*k==h+c
        A=1<<k; a=v*w*U; b=v*w*W
        if not 0<a<=b<A: continue
        s=(q*q//A)*a; t=(q*q//A)*b
        if not 0<s<=t<S: continue
        assert (2*(q+1)*s*t+s+t)%S==0
        assert gcd(2*(q+1)*s+1,S)==1
        out.add((s,t,c))
    return checked,sorted(out)

def main():
    cert={}; profiles=[]; skipped=[]; verified=set()
    for h in range(8,129,2):
        try:
            signal.alarm(10)
            f=factor((1<<(h+1))-1)
            for p in f: certify(p,cert)
            for p in f: verify_prime(p,cert,verified)
            count,pairs=enumerate_divisor_chart(h,f)
            profiles.append({'h':h,'factorization':f,'divisor_pairs':count,'pairs':pairs})
            print(h,count,len(pairs),flush=True)
        except Unfinished as ex:
            skipped.append({'h':h,'reason':str(ex)})
            print('SKIP',h,str(ex),flush=True)
        finally: signal.alarm(0)
    cert={p:row for p,row in cert.items() if p in verified}
    result={'profiles':profiles,'certificates':cert,'skipped':skipped}
    out=Path(__file__).with_name('two-adic-profiles.json')
    out.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    print('complete',len(profiles),'divisor pairs',sum(x['divisor_pairs'] for x in profiles),'prime certificates',len(cert),'skipped',len(skipped))

if __name__=='__main__':main()

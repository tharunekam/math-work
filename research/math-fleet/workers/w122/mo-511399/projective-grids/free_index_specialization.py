"""Find injective specialization fibers for the free-third-Pell-index pencil."""
import argparse,json,subprocess,shutil
from itertools import combinations
from math import prod
from pathlib import Path
from sympy import Poly,Symbol,factor_list,factorint
t=Symbol('t')
gp=shutil.which('gp') or Path(__file__).resolve().parents[1]/'pari-local'/'gp-2.17'
def pell(n,i):
    u,v=0,1
    for _ in range(i):u,v=n*u+v,(n*n-1)*u+n*v
    return u,v
def squareclasses(roots):
    data=[]
    for i,e in enumerate(roots):
        k,fs=factor_list(prod(e-v for j,v in enumerate(roots) if i!=j))
        data.append((int(k),[Poly(p,t) for p,_ in fs]))
    return data
def witness(data,m):
    answer=[]
    for c,fs in data:
        fixed=set(factorint(abs(c)))
        span={frozenset()};vec=[]
        for f in fs:
            z=int(f.eval(m))
            if not z:return
            primes=frozenset(int(p) for p,e in factorint(abs(z)).items() if e%2 and p not in fixed)
            if primes in span:return
            span|={s^primes for s in span}
            vec.append([str(f.as_expr()),z,sorted(primes)])
        answer.append([c,vec])
    return answer
def search(n,i,j,limit):
    d=n*n-1;A,S=pell(n,i);B,L=pell(n,j);a,b=A*A,B*B
    root=[-4*b*t*t,-4*a*t*t,-a*b*(1-d*t*t)**2]
    data=squareclasses(root)
    tested=0
    for m in range(2,limit+1):
        cert=witness(data,m)
        if not cert:continue
        raw=[int(e.subs(t,m)) for e in root]
        if len(set(raw))!=3:continue
        a2=-sum(raw);a4=sum(x*y for x,y in combinations(raw,2));a6=-prod(raw)
        # Exact root order in the original E model is fixed as in the GP section search.
        script=f'E=ellinit([0,{a2},0,{a4},{a6}]);r=ellrank(E);print([r[1],r[2],r[3],elltors(E)[1]]);\n'
        try:s=subprocess.run([gp,'-fq','-s','60000000'],input=script,text=True,capture_output=True,timeout=7)
        except subprocess.TimeoutExpired:continue
        if not s.stdout.strip():continue
        result=json.loads(s.stdout.strip());tested+=1
        if result[1]<=2 and result[2]==0 and result[3]==4:
            return dict(n=n,i=i,j=j,specialization=m,roots=raw,rank_result=result,injectivity=cert,tested=tested)
    return dict(n=n,i=i,j=j,tested=tested)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('n',type=int);a.add_argument('i',type=int);a.add_argument('j',type=int);a.add_argument('limit',type=int);q=a.parse_args()
    print(json.dumps(search(q.n,q.i,q.j,q.limit),separators=(',',':')),flush=True)

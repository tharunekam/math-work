"""Build full recursive Lucas certificates; n−1 is always factored completely."""
import argparse,gzip,json,subprocess,time
from collections import Counter
from functools import lru_cache
from math import prod
from pathlib import Path
from sympy import isprime, primerange

SMALL=tuple(primerange(2,5000))

def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))

def write(path,obj):
    b=gzip.compress((json.dumps(obj,separators=(',',':'))+'\n').encode(),mtime=0)
    tmp=path.with_suffix('.tmp');tmp.write_bytes(b);tmp.replace(path)

def main():
    par=argparse.ArgumentParser(description=__doc__)
    par.add_argument('candidates',type=Path);par.add_argument('output',type=Path)
    par.add_argument('--timeout',type=float,default=.02)
    par.add_argument('--factor-bits',type=int,default=72)
    par.add_argument('--from-n',type=int,default=2);par.add_argument('--to-n',type=int,default=1000)
    opt=par.parse_args();rows=read(opt.candidates)['rows']
    prev=read(opt.output) if opt.output.exists() else {'witnesses':[],'certificates':[]}
    W={n:(k,p) for n,k,p in prev['witnesses']};C={p:(a,fs) for p,a,fs in prev['certificates']}
    initial=len(W);bad=set();start=time.monotonic()
    def snapshot():
        data=dict(witnesses=[[n,*W[n]] for n in sorted(W)],
                  certificates=[[p,*C[p]] for p in sorted(C)])
        write(opt.output,data)
    @lru_cache(maxsize=60000)
    def factors(v):
        orig=v;fs=Counter()
        for q in SMALL:
            if q*q>v:break
            while v%q==0:
                fs[q]+=1;v//=q
        if v>1:
            if isprime(v):fs[v]+=1
            elif v.bit_length()<=opt.factor_bits:
                try:
                    a=subprocess.run(['factor',str(v)],timeout=opt.timeout,capture_output=True,text=True,check=True)
                except subprocess.TimeoutExpired:return
                rem=list(map(int,a.stdout.split(':')[1].split()))
                if prod(rem)!=v or not all(isprime(q) for q in rem):raise ArithmeticError(v)
                fs.update(rem)
            else:return
        assert prod(q**e for q,e in fs.items())==orig
        return sorted(fs.items())
    def certify(p):
        if p==2 or p in C:return True
        if p in bad:return False
        fs=factors(p-1)
        if fs is None or not all(certify(q) for q,e in fs):
            bad.add(p);return False
        for a in range(2,min(p,10002)):
            if pow(a,p-1,p)==1 and all(pow(a,(p-1)//q,p)!=1 for q,e in fs):
                C[p]=(a,fs);return True
        raise ArithmeticError(('no Lucas witness',p))
    for n,p,q,ks in rows:
        if n<opt.from_n or n>opt.to_n or n in W:continue
        M=p*q*(p-q)
        for k in ks:
            value=k*M-1
            if certify(value):W[n]=(k,value);break
        if n%60==0:snapshot()
    snapshot()
    print('certified',len(W),'new',len(W)-initial,'distinct certificates',len(C),'seconds',round(time.monotonic()-start,1),flush=True)
if __name__=='__main__':main()

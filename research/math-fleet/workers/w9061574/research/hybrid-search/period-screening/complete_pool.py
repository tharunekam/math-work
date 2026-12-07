"""Factor the entire common-root gcd and attach independently checkable Lucas certificates."""
import argparse, ctypes, hashlib, importlib.util, json, math, sys
from pathlib import Path
from sympy import factorint, primerange

def gmp_gcd(t):
    g = ctypes.CDLL('libgmp.so.10')
    class Integer(ctypes.Structure):
        _fields_ = [('allocated',ctypes.c_int),('size',ctypes.c_int),('limbs',ctypes.c_void_p)]
    init=getattr(g,'__gmpz_init');clear=getattr(g,'__gmpz_clear')
    power=getattr(g,'__gmpz_ui_pow_ui'); sub=getattr(g,'__gmpz_sub_ui')
    gcd=getattr(g,'__gmpz_gcd');length=getattr(g,'__gmpz_sizeinbase'); length.restype=ctypes.c_size_t
    to_string=getattr(g,'__gmpz_get_str')
    a,b,c=(Integer() for _ in range(3))
    for n in [a,b,c]: init(ctypes.byref(n))
    try:
        for n,base in [(a,2),(b,3)]:
            power(ctypes.byref(n),ctypes.c_ulong(base),ctypes.c_ulong(t))
            sub(ctypes.byref(n),ctypes.byref(n),ctypes.c_ulong(1))
        gcd(ctypes.byref(c),ctypes.byref(a),ctypes.byref(b))
        buf=ctypes.create_string_buffer(length(ctypes.byref(c),10)+3)
        to_string(buf,10,ctypes.byref(c))
        return int(buf.value)
    finally:
        for n in [a,b,c]: clear(ctypes.byref(n))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('period',type=int)
    parser.add_argument('projected_search',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    t=args.period
    spec=importlib.util.spec_from_file_location('projected',args.projected_search)
    projected=importlib.util.module_from_spec(spec);spec.loader.exec_module(projected)
    assert gmp_gcd(5040)==math.gcd((1<<5040)-1,3**5040-1)
    g=gmp_gcd(t)
    print('full gcd digits',len(str(g)),flush=True)
    reduced=g
    fac={}
    for p in primerange(2,min(2000000,t+2)):
        if reduced%p==0:
            e=0
            while reduced%p==0:
                reduced//=p;e+=1
            fac[int(p)]=e
    print('remaining digits',len(str(reduced)),flush=True)
    if reduced>1:
        for p,e in factorint(reduced).items():
            fac[int(p)]=int(e)
    assert math.prod(p**e for p,e in fac.items())==g
    certs={};pool=[]
    factors=list(factorint(t))
    for p,e in sorted(fac.items()):
        generator=projected.certify_prime(p,certs)
        oa=projected.base_order(2,p,t,factors); ob=projected.base_order(3,p,t,factors)
        joint=math.lcm(oa,ob);index=(p-1)//joint
        u=pow(generator,index,p)
        a=projected.discrete_log(p,u,joint,2)
        b=projected.discrete_log(p,u,joint,3)
        pool.append(dict(p=p,valuation=e,joint=joint,index=index,generator=u,
                         log_two=a,log_three=b))
    out=dict(period=t,gcd_decimal=str(g),gcd_sha256=hashlib.sha256(str(g).encode()).hexdigest(),
             prime_count=len(fac),pool=pool,primality_certificates=certs)
    args.output.write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print('verified',len(fac),'prime powers; gcd sha256',out['gcd_sha256'],flush=True)
if __name__=='__main__': main()

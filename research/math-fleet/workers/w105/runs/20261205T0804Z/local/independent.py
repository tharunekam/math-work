"""Independent local-fiber and order enumeration replay for the 85-prime bound.

Uses the verified gcd factors emitted by joint_gcd.c. Run after verify.py.
"""
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

from sympy import factorint, primitive_root

ROOT = Path(__file__).resolve().parent


def order(base,p,limit):
    v=1
    for k in range(1,limit+1):
        v=base*v%p
        if v==1:
            return k
    raise ValueError((p,base,limit))


def fibers(p,h,j):
    if min(h,j)==1:
        return 1
    g=int(primitive_root(p))
    log=[-1]*p
    x=1
    for t in range((p-1)//2):
        log[x]=t
        x=x*g*g%p
    # Divide the target and both variables by a nonzero square to reduce
    # the target to its square-class representative. Both cosets then vary.
    answer=0
    for n in (1,g):
        counts={}
        for a,la in enumerate(log):
            lb=log[(n-a)%p]
            if la>=0 and lb>=0:
                key=(la%((p-1)//(2*h)),lb%((p-1)//(2*j)))
                counts[key]=counts.get(key,0)+1
                answer=max(answer,counts[key])
    return answer


def main():
    receipt=json.loads((ROOT/'verification.json').read_text())
    with TemporaryDirectory(dir=ROOT) as tmp:
        binary=str(Path(tmp)/'gcd')
        subprocess.run([os.environ.get("CC","cc"),"-O2",str(ROOT/'joint_gcd.c'),"-lgmp","-o",binary],check=True)
        raw=subprocess.check_output([binary,'3001','10000000'],text=True)
    rows=[]
    for p in map(int,raw.split()):
        if p<=3 or p%4!=3:
            continue
        h,j=order(9,p,3001),order(25**9,p,3001)
        factors=factorint(h*j)
        q=int(max(factors))
        def part(v):
            result=1
            while v%q==0:
                result*=q
                v//=q
            return result
        H,J=part(h),part(j)
        rows.append((p,h,j,q,H,J,fibers(p,H,J)))
    digest=hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()
    assert digest==receipt['fiber_table_sha256']
    print(f"Independent orders and translated-coset counts agree on {len(rows)} rows; SHA-256 {digest}.")


if __name__=='__main__':
    main()

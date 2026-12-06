"""Find the first incompatible prime-cover prefix and its explicit previous cover."""

import importlib.util
import json
import subprocess
import sys
from pathlib import Path

src=Path(__file__).with_name("optimal-divisor-windows.py")
spec=importlib.util.spec_from_file_location("exact",src)
exact=importlib.util.module_from_spec(spec)
spec.loader.exec_module(exact)
solver,output,first,last=sys.argv[1],Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
shifts=exact.eligible_shifts(50000000)
out=json.loads(output.read_text()) if output.exists() else {}
for m in range(first,last+1):
    for parity in [0,1]:
        tag=f"{m}-{parity}"
        if tag in out:continue
        h=[x for x in shifts if x%2!=parity]
        memo={}
        def call(n):
            if n in memo:return memo[n]
            z=subprocess.check_output([solver],input=str(m)+" "+" ".join(map(str,h[:n]))+"\n",text=True).split()
            cls=[tuple(map(int,s.split(':'))) for s in z[2:]]
            yes=z[0]=="covered"
            if yes:
                assert len(cls)<=m and len({p for p,r in cls})==len(cls)
                assert all(exact.is_prime(p) and p!=2 for p,r in cls)
                assert all(any(x%p==r for p,r in cls) for x in h[:n])
            print(tag,n,h[n-1],z[0],z[1],flush=True)
            memo[n]=(yes,int(z[1]),cls)
            return memo[n]
        lo=max(m,50) if m<12 else 69
        while not call(lo)[0]:lo=lo*3//4
        hi=lo+1
        while call(hi)[0]:
            lo=hi;hi=min(len(h),hi+max(3,hi//6))
            assert hi>lo
        while hi>lo+1:
            mid=(lo+hi)//2
            if call(mid)[0]:lo=mid
            else:hi=mid
        _,lower_nodes,cls=call(lo);_,upper_nodes,_=call(hi)
        bound=h[hi-1]
        assert all(bound%p!=r for p,r in cls)
        out[tag]={"m":m,"parity":parity,"bound":bound,"points":hi,"classes":cls,
            "upper_nodes":upper_nodes,"lower_nodes":lower_nodes,"obstruction":exact.crt([(2,parity)]+cls)}
        tmp=output.with_suffix('.tmp');tmp.write_text(json.dumps(out,indent=2)+"\n");tmp.replace(output)
        print('CERTIFIED',tag,out[tag],flush=True)

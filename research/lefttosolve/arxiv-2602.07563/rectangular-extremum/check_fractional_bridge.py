"""Exact continuous pole-gap uniqueness on 0 <= m-k <= 1, including collisions."""
from check_real_ranks import taylor,bern,split,test
from check_finite_ranks import values
from fractions import Fraction as F
from pathlib import Path
import hashlib,sys,json

def row(k):
    b=bern(taylor(k,k),1)
    h=hashlib.sha256()
    # Stable integer digest without depending on decimal conversion limits.
    for v in b:
        for x in v:
            n=(abs(x).bit_length()+7)//8
            h.update(bytes([x<0])+n.to_bytes(4,'big')+abs(x).to_bytes(n,'big'))
    def visit(b,s,v):
        if test(b):v.append(s);return
        assert len(s)<30
        a,c=split(b);visit(a,s+'0',v);visit(c,s+'1',v)
    leaves=[];visit(b,'',leaves)
    assert sum(F(1,2**len(s)) for s in leaves)==1
    return dict(k=k,closed_surplus_interval=[0,1],mobius_degree=k*(k-1)//2,
        parameter_degree_bound=k*(k+1)//2,bernstein_tensor_sha256=h.hexdigest(),
        dyadic_leaves=leaves)

def main(lo,hi):
    out=Path(__file__).with_name('FRACTIONAL_BRIDGE_CHECK.json')
    data=json.loads(out.read_text()) if out.is_file() else {}
    for k in range(lo,hi+1):
        r=row(k);data[str(k)]=r
        out.write_text(json.dumps(data,indent=2)+'\n')
        print(k,len(r['dyadic_leaves']),max(map(len,r['dyadic_leaves'])),flush=True)
        values.cache_clear()
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]))

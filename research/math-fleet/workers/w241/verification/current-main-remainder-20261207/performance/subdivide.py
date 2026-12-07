"""Subdivide proof data tables without changing a single certificate entry."""
import re
import sys
from pathlib import Path
source=Path(sys.argv[1]).read_text();k=int(sys.argv[3])
assert k in {16,32,64}
for prefix in ['lit','reason']:
    arrays=re.findall(r'def '+prefix+r'(\d+) : Array Nat := #\[([^\]]+)\]',source)
    assert arrays and all(int(num)==i for i,(num,_) in enumerate(arrays))
    def replace(m):
        num=m.group(1);vals=m.group(2).split(',')
        chunks=[vals[i:i+k] for i in range(0,len(vals),k)]
        assert [v for chunk in chunks for v in chunk]==vals
        def tree(lo,hi):
            if hi-lo==1:return '#['+','.join(chunks[lo])+']'
            mid=(lo+hi)//2
            return '(if j < '+str(mid*k)+' then '+tree(lo,mid)+' else '+tree(mid,hi)+')'
        return 'def '+prefix+num+' (j : Nat) : Nat := '+tree(0,len(chunks))+'.getD (j % '+str(k)+') 0'
    source=re.sub(r'def '+prefix+r'(\d+) : Array Nat := #\[([^\]]+)\]',replace,source)
    # The old final block's .getD returned zero for any index past its length.
    # It accepts i%128; exclude non-real entries in the last block to keep that behavior.
    lastnum,lastvals=arrays[-1];end=(len(lastvals.split(','))+k-1)//k*k
    if end<128:
        tag='def '+prefix+lastnum+' (j : Nat) : Nat := '
        source=source.replace(tag,tag+'if j ≥ '+str(end)+' then 0 else ')
    source,n=re.subn(r'(^def '+prefix+r'Read .*)\.getD \(i % 128\) 0$',r'\1 (i % 128)',source,flags=re.M);assert n==1
Path(sys.argv[2]).write_text(source)

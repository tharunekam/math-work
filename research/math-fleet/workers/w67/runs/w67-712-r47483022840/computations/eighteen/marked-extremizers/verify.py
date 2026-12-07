"""Inspect finite ordinary extremal catalogues and validate explicit one-edge marked examples."""
from hashlib import sha256
from itertools import combinations
import gzip
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root=Path(__file__).resolve().parent
data = [
    (16,335,958,7,'ec447d0b19867edbc2cf6aa5b9477be04e78eaecd9935444c98eedb706d516e3'),
    (17,405,2028,7,'6b9b6eb3149dc5cb9a24c4f1f4e3bd8ae161d9ccf91d709d0c6c9a02b7c74024'),
    (18,485,823,8,'b7c3b749cfc9122f0dce5d07bb1e743afb64feb496b299a3ffeee21a0462d970'),
    (18,486,16,7,'7f343f5af2967787eb5a82d499597f5e7e617d7591147d4a6a42044a81b8fdc8'),
]
result={}
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    for name in ['marked_limits','one']:
        subprocess.run(['g++','-O3','-march=native','-std=c++20',root/(name+'.cpp'),'-o',d/name],check=True)
    for path,(n,e,count,p,digest) in zip(sys.argv[1:],data,strict=True):
        b=Path(path).read_bytes()
        if b.startswith(b'\x1f\x8b'):b=gzip.decompress(b)
        if sha256(b).hexdigest()!=digest:
            k=n*(n-1)*(n-2)//6;size=(k+7)//8
            assert len(b)==count*size
            b=''.join(format(int.from_bytes(b[i:i+size],'little'),f'0{k}b')[::-1]+'\n' for i in range(0,len(b),size)).encode()
        assert sha256(b).hexdigest()==digest and b.count(b'\n')==count
        def call(name,args):return subprocess.run([d/name,*list(map(str,args))],input=b,capture_output=True,check=True)
        s=call('marked_limits',[n,p,'/dev/stdin'])
        assert s.stdout==b''
        groups,local=s.stderr.decode().strip().split('; ')[1:]
        def counts(text):return {k:int(v)for k,v in re.findall(r'(\d+):(\d+)',text)}
        # E485 includes seven-sets, but none of the 823 models has an eight-set.
        record=dict(order=n,edges=e,sha256=digest,maximum_by_type=counts(groups),maximum_by_vertex=counts(local))
        if e!=486:
            t=call('one',[n,p])
            one={k:int(v)for k,v in re.findall(r'(\w+)=(\d+)',t.stderr.decode())}
            record['one_edge']=one
            if t.stdout:
                line=t.stdout.splitlines()[0].decode()
                ix,c,O,w=line.split();c=int(c);O=int(O)
                H={z for z,bit in zip(combinations(range(n),3),w,strict=True)if bit=='1'}
                Q=[z for z in H if c in z and all((O>>v&1)for v in z if v!=c)]
                assert len(Q)==1 and all(any(z not in H for z in combinations(t,3))for t in combinations(range(n),4))
                record['positive']={'ordinary_index':int(ix),'centre':c,'destinations':[v for v in range(n)if O>>v&1],
                                    'delete':Q[0],'source':w}
        result[str(e)]=record
assert result['335']['one_edge']['one_edge_flags']==1890 and result['405']['one_edge']['one_edge_flags']==21164
assert result['485']['one_edge']['one_edge_flags']==0 and result['486']['maximum_by_type']=={'6':16}
assert result['485']['maximum_by_type']=={'6':487,'7':336}
print(json.dumps(result,indent=2))

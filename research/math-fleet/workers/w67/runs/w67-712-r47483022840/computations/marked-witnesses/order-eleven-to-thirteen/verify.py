from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import gzip,json,re,subprocess,sys,tempfile

base=Path(__file__).resolve().parent
def read(p):
    b=Path(p).read_bytes();return gzip.decompress(b)if b.startswith(b'\x1f\x8b')else b
old10,old11,small12=map(read,sys.argv[1:])
hashes=[sha256(b).hexdigest()for b in [old10,old11]]
assert hashes==['43fc4e4f302348030cbe9d1b92a7661391e36fe5dd4c6c76d356fa406fbef003','96cd28cdb1fe2093422c3bd75f4f689fc7822d4f92a7177be09c5ed04d5bc2e8']
small=json.loads(small12)
# Preserve the original order of the 74/75 layers in the already pinned roster.
high10=b'\n'.join(w for w in old10.splitlines()if w.count(b'1')>=74)+b'\n'
results={}
with tempfile.TemporaryDirectory()as tmp:
    exe=Path(tmp)/'link'
    subprocess.run(['g++','-O3','-std=c++20','-march=native',base/'link.cpp','-o',exe],check=True)
    for n,p,inp,counts in [(10,7,old10,[72660,8719200,96,2400]),(10,8,high10,[1174,52830,91,900]),(11,8,old11,[164339,27115935,126,6600])]:
        r=subprocess.run([exe,str(n),str(p)],input=inp,capture_output=True,check=True)
        stats={k:int(v)for k,v in re.findall(r'(\w+)=(\d+)',r.stderr.decode())}
        assert list(stats.values())==counts
        results[f'F({n+1},{p})']=stats
models=small['s12e136']
assert len(models)==4
for w in models:
    H=[t for t,bit in zip(combinations(range(12),3),w,strict=True)if bit=='1']
    assert len(H)==136 and set(Counter(k for t in H for k in t).values())=={34}
assert 8*130+4*126+136==10*168
print(json.dumps(dict(input_sha256=hashes,computed=results,E136_regular_models=4,E168_bipartite_marked_choices=4*495),indent=2))

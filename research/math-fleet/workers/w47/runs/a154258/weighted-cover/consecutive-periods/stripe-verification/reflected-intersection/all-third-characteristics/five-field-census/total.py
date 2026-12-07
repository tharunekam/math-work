import gzip,hashlib,json
from pathlib import Path
record=json.loads(Path('results.json').read_text())
raw=Path('all-counts.tsv.gz').read_bytes()
assert hashlib.sha256(raw).hexdigest()==record['compressed_output_sha256']
plain=gzip.decompress(raw)
assert hashlib.sha256(plain).hexdigest()==record['plain_output_sha256']
u=[0,0]
rows=plain.decode().splitlines()
assert len(rows)==966
for i,line in enumerate(rows):
 k,s,delta,*v=map(int,line.split());assert (k,s)==divmod(i,483) and 0<=delta<1<<60 and len(v)==7 and v==sorted(v)
 u[k]+=v[-1]*((1<<60)-delta)
assert [str(n) for n in u]==record['numerators_by_parity'] and str(sum(u))==record['total_numerator']
print('966/966 exact rows and both parity fractions verified')

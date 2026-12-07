import gzip,hashlib,json
from pathlib import Path
j=json.loads(Path('results.json').read_text());enc=Path('final-counts.tsv.gz').read_bytes();assert hashlib.sha256(enc).hexdigest()==j['raw_sha256'];raw=gzip.decompress(enc);assert hashlib.sha256(raw).hexdigest()==j['plain_sha256']
u=[0,0];rows=raw.decode().splitlines();assert len(rows)==966
for i,row in enumerate(rows):
 k,s,d,*a=map(int,row.split());assert (k,s)==divmod(i,483) and len(a)==8 and a==sorted(a) and 0<=d<1<<60
 u[k]+=a[-1]*((1<<60)-d)
assert list(map(str,u))==j['numerators_by_parity'] and str(sum(u))==j['total_numerator']
print('966/966 signatures; exact even, odd, and combined lower fractions verified')

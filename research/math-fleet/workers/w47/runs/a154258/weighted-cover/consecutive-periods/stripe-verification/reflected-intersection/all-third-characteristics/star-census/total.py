import gzip,hashlib,json
from pathlib import Path
j=json.loads(Path('results.json').read_text())
encoded=Path('star-counts.tsv.gz').read_bytes();assert hashlib.sha256(encoded).hexdigest()==j['compressed_sha256']
plain=gzip.decompress(encoded);assert hashlib.sha256(plain).hexdigest()==j['uncompressed_sha256']
rows=plain.decode().splitlines();assert len(rows)==966
num=[0,0]
for i,row in enumerate(rows):
 k,s,d,*v=map(int,row.split());assert divmod(i,483)==(k,s) and len(v)==8 and v==sorted(v) and 0<=d<1<<60
 num[k]+=((1<<60)-d)*v[-1]
assert list(map(str,num))==j['numerators_by_parity'] and str(sum(num))==j['total_numerator']
print('966 exact CRT signatures and both parity fractions verified')

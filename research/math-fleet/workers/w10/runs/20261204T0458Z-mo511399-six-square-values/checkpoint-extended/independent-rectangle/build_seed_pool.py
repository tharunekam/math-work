from pathlib import Path
import hashlib,json
P=Path(__file__).resolve().parent
names=['family60-10k.tsv','sieve-a12-b160-X100000-C1e11.tsv','anchored-N120000-H64-X64.tsv','anchored-N50000-H24-X256.tsv','anchored-N17000-H12-X4096.tsv','smooth-C1e8-X1e8-S13.tsv','../elliptic-search/fresh-four-refinements.tsv']
A=set();X=set();files={}
for n in names:
 p=P/n;files[n]=hashlib.sha256(p.read_bytes()).hexdigest()
 for l in p.read_text().splitlines():a,b,c,k,*xx=map(int,l.split());assert len(xx)==k;A.update([a,b,c]);X.update(xx)
for n,vals in [('coeff',A),('input',X),('union',A|X)]:
 f=P/f'seed-pool-{n}.txt';f.write_text(''.join(f'{i}\n' for i in sorted(vals)));files[f.name]=hashlib.sha256(f.read_bytes()).hexdigest()
(P/'seed-pool-manifest.json').write_text(json.dumps({'files':files,'coefficients':len(A),'inputs':len(X),'union':len(A|X)},indent=2)+'\n')

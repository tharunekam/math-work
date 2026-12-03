"""Replay the numeric literals in the generated Lean package, independently of the generator."""
from pathlib import Path
from hashlib import sha256
import json, re, time
from math import prod
p = Path(__file__).resolve().parent
start = time.monotonic()
def leaves(file):
    numbers = re.findall(r'(?:0x[0-9a-f]+|\b0\b)',(p/file).read_text().split('\n\n')[0])
    return [int(x,0) for x in numbers]
qwords=leaves("Values.part")
rowLists=re.findall(r'\[([^\]]+)\]',(p/"Rows.part").read_text().split('\n\n')[0])
rows=[int(x,0) for r in rowLists for x in r.split(',')]
exLists=re.findall(r'\[([^\]]+)\]',(p/"Exceptions.part").read_text().split('\n\n')[0])
exs=[[int(x,0) for x in r.split(',')] for r in exLists]
def value(i):
    return (qwords[i//32]>>(40*(i%32)))%1099511627776
def small(n):
    return 2<=n<12544 and all(d==n or n%d!=0 for d in range(2,112))
def powResidue(n,a,k,e):
    if k==0:return a**e%n
    if e==0:return 1%n
    h=powResidue(n,a,k-1,e//2)
    sq=h*h%n
    return sq if e%2==0 else sq*a%n
ok=0; links=0
assert len(rows)==7565
for i,r in enumerate(rows):
    n=value(i)
    if i<168: assert small(n);continue
    a=r%256;k=r//256%16;z=r//4096
    fs=[]
    for _ in range(k):
        h=z%256; z//=256
        long=h%4>=2
        j=h//4+(64*(z%256) if long else 0)
        t=z//256 if long else z
        extra=h%2==1;e=t%256 if extra else 1
        z=t//256 if extra else t
        fs.append((j,e))
    assert z==0 and n>1 and prod(value(j)**e for j,e in fs)==n-1
    assert powResidue(n,a,40,n-1)==1
    assert all(j<i and powResidue(n,a,40,(n-1)//value(j))!=1 for j,e in fs)
    ok+=1;links+=k
indices=[]
for k,ws in enumerate(exs):
    for w in ws:
        i=k*65536+w%65536;l=w//65536%16384;j=w//1073741824
        assert j<7565 and small(l) and 2*i+1+2*value(j)==l**3
        indices.append(i)
assert len(set(indices))==len(indices)==3192 and len(exs)==39
out={'method':'independent Python replay of the numeric literals in Values.part, Rows.part and Exceptions.part using the arithmetic in the Lean definitions','primality_rows':ok,'base_primes':168,'factor_links':links,'exceptions':len(indices),'index_blocks':len(exs),'prime_value_table_sha256':sha256((p/'Values.part').read_bytes()).hexdigest(),'factor_table_sha256':sha256((p/'Rows.part').read_bytes()).hexdigest(),'exception_table_sha256':sha256((p/'Exceptions.part').read_bytes()).hexdigest(),'seconds':round(time.monotonic()-start,3),'lean_kernel_checked':False}
(p/'replay.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))

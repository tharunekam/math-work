"""Rebuild all original-offset equations on a clean Linux runner using integer arithmetic."""
import hashlib,json,os,subprocess,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
BASE=HERE.parent
OUT=Path('result');OUT.mkdir(exist_ok=True)
def sha(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def call(args,log):
    with (OUT/log).open('wb') as f:subprocess.run(args,stdout=f,stderr=subprocess.STDOUT,check=True)
def save(path,value):path.write_text(json.dumps(value,indent=2)+'\n',encoding='utf-8')
root=next(r for r in json.loads((BASE/'proth-simultaneous.json').read_bytes()) if r['B']==128)
m=int(root['m']);square=m*m;k=int(root['k']);a=int(root['a']);assert m==k*(1<<a)+1 and 0<k<(1<<a) and pow(root['w'],(m-1)//2,m)==m-1
for name in ['deduplicate-fourth-inputs','reuse-fourth-palette']:
    call(['g++','-O3','-std=c++17',str(HERE/(name+'.cpp')),'-lgmpxx','-lgmp','-o',str(OUT/name)],name+'-build.log')
source=OUT/'original-pairs.tsv'
call([str(OUT/'deduplicate-fourth-inputs'),str(m),str(source)],'deduplicate.log')
before=json.loads((HERE/'B128-through350-full-search.json').read_bytes());assert sha(source)==before['source_order_sha256']
def replay(tag,palette,expected=None):
    result=OUT/(tag+'-equations.tsv')
    call([str(OUT/'reuse-fourth-palette'),str(m),str(palette),str(source),str(result)],tag+'-equations.log')
    rec={'source_sha256':sha(source),'palette_sha256':sha(palette),'matches_sha256':sha(result),'positive_pairs':0,'distinct_originals':0,'prime_count':sum(1 for _ in palette.open()),'root':str(m),'run':os.environ.get('GITHUB_RUN_ID'),'exit':0}
    old_k=-1;old_n=-1
    with result.open() as stream:
        for line in stream:
            n,i,j,k,s,t=map(int,line.split())
            assert (n,k)>(old_n,old_k)
            rec['positive_pairs']+=1;rec['distinct_originals']+=n!=old_n;old_n,old_k=n,k
    if expected:
        assert rec['matches_sha256']==expected['matches_tsv_sha256'] and rec['distinct_originals']==expected['distinct_originals_covered'] and rec['positive_pairs']==expected['positive_exact_witness_pairs']
    save(OUT/(tag+'-receipt.json'),rec);return result,rec
step,receipt=replay('proved-through350',HERE/'B128-through350-primes.txt',before)
archive=OUT/'exact-archive'
call([sys.executable,str(HERE/'archive-shell-matches.py'),str(step),str(archive)],'archive.log')
manifest=json.loads((archive/'manifest.json').read_bytes())
assert manifest['entries']==346258 and manifest['original_tsv_sha256']==before['matches_tsv_sha256']
fib=[0,1]
while fib[-1]<=square+2*m:fib.append(fib[-1]+fib[-2])
plan=json.loads((BASE/'partial-B128-two-coordinate/complete-one-coordinate-screens.json').read_bytes())
palette=set()
for coord,e in [('ordinary',1),('squared',2)]:
    for i,j,_ in plan[coord]['rows']:
        if not j:continue
        assert i!=j and fib[i]%2==fib[j]%2
        p=square+fib[i]**e-fib[j]**e;assert p>2 and p%2 and p!=square;palette.add(p)
assert len(palette)==1800
full=OUT/'screened-1800-primes.txt';full.write_bytes(('\n'.join(map(str,sorted(palette)))+'\n').encode())
all_equations,screened=replay('screened-1800',full)
assert screened['distinct_originals']==881583
screened['primality']='complete exact Fibonacci equations for a screened palette; use independent prime certificate receipts'
save(OUT/'screened-1800-receipt.json',screened)
print(json.dumps([receipt,screened]),flush=True)

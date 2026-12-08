"""Deduplicate all original offsets exactly and test every certified palette value across all candidates."""
from pathlib import Path
from collections import Counter
import json,hashlib,subprocess
p=Path(__file__).resolve().parent/'out';d=next(Path(__file__).resolve().parent.joinpath('git').rglob('proth-simultaneous.json')).parent
root=next(row for row in json.loads((d/'proth-simultaneous.json').read_bytes()) if row['B']==128)
m=int(root['m']); f=[0,1]
while f[-1]<=m*m+2*m:f.append(f[-1]+f[-2])
v=[a*a for a in f];mask=(1<<64)-1
from array import array
source=p/'B128-all-distinct-original-pairs.tsv'
subprocess.run(['/dev/shm/w47-619c7e5ce9e8-deduplicate',str(m),str(source)],check=True)
ordinary=array('H');squared=array('H')
with source.open() as stream:
    for line in stream:
        i,j=map(int,line.split());ordinary.append(i);squared.append(j)
assert len(ordinary)==len(squared)==902023
supplied=902973
baseline={int(r['r']) for r in next(t for t in json.loads((d/'prime-residual-candidates.json').read_bytes())['roots'] if t['B']==128)['groups']}
assert len(baseline)==21
snapshot=p/'B128-axes-through350';snapshot.mkdir(exist_ok=True)
for z in sorted((p/'B128-new-axis-primes').glob('squared-*.json')):
    if int(z.stem.split('-')[1])<=350 and not (snapshot/z.name).exists():(snapshot/z.name).symlink_to(z.resolve())
ax={int(json.loads(z.read_bytes())['prime']) for z in snapshot.glob('*.json')}
assert not (ax&baseline)
known=sorted(baseline|ax);palette=p/'B128-through350-primes.txt';palette.write_text(''.join(str(x)+'\n' for x in known))
result=p/'B128-through350-all-matches.tsv';exe=Path('/dev/shm/w47-619c7e5ce9e8-palette-reuse')
with (p/'B128-through350-full-search.log').open('wb') as out:
    subprocess.run([str(exe),str(m),str(palette),str(source),str(result)],stdout=out,stderr=subprocess.STDOUT,check=True)
counts=array('H',[0])*len(ordinary);support=Counter();records=0;last=(-1,-1)
with result.open() as stream:
    for line in stream:
        idx,i,j,k,s,t=map(int,line.split())
        assert (ordinary[idx],squared[idx])==(i,j) and (idx,k)>last
        assert min(s,t)>=2 and (f[s]%2 or f[t]%2)
        n=m*m+f[i]+v[j];assert known[k]+f[s]+v[t]==n and known[k]!=m*m and known[k]>=3 and known[k]%2
        last=(idx,k);counts[idx]+=1;support[k]+=1;records+=1
hist=Counter(counts)
rec={'root':str(m),'distinct_original_offsets':len(ordinary),'original_pairs':supplied,'baseline_primes':len(baseline),'additional_axis_primes':len(ax),'total_palette':len(known),'positive_exact_witness_pairs':records,'distinct_originals_covered':len(ordinary)-hist[0],'number_of_distinct_prime_witnesses_histogram':dict(sorted(hist.items())),
     'source_order_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'palette_file_sha256':hashlib.sha256(palette.read_bytes()).hexdigest(),'matches_tsv_sha256':hashlib.sha256(result.read_bytes()).hexdigest(),'source_checker_sha256':hashlib.sha256((p.parent/'reuse-fourth-palette.cpp').read_bytes()).hexdigest(),'exit':0}
(p/'B128-through350-full-search.json').write_text(json.dumps(rec,indent=2)+'\n')
print(rec['total_palette'],rec['distinct_originals_covered'],records,flush=True)

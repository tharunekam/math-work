"""Audit the fifteen exact original rows and every retained local obstruction on the complete enumerated population."""
from pathlib import Path
import hashlib,json,sys
d=Path(__file__).resolve().parent
source=d/sys.argv[1]
spec=json.loads((d/'actual-15-rows-and-maxima.json').read_text())
blocks=json.loads((d/'split-25-orientations.json').read_text())['selected']
xs=[tuple(map(int,l.split())) for l in source.read_text().splitlines()]
assert len(xs)==len(set(xs))
rows=spec['progressions']
assert len(rows)==15 and all(t>0 and a+16*t<278 for a,t in rows)
assert all(len(x)==12 and list(x)==sorted(set(x)) and min(x)>=0 and max(x)<138 for x in xs)
positions=[[[z//2 for z in (a+i*t for i in range(17)) if z%2==side] for a,t in rows] for side in (0,1)]
def incidence(x,side):
 s=set(x)
 return sum(1<<i for i,r in enumerate(positions[side]) if any(p in s for p in r))
hits=[list(map(lambda x:incidence(x,side),xs)) for side in (0,1)]
distinct=list(map(set,hits))
# Count candidate odd masks by frequency. Zeta transform over subset containment.
freq=[0]*32768
for h in hits[1]:freq[h]+=1
for bit in range(15):
 for h in range(32768):
  if not h>>bit&1:freq[h]+=freq[h|1<<bit]
universe=32767
survivors=sum(freq[universe^e] for e in hits[0])
blocked_cases=[]
for b in blocks:
 s,m=b['side'],b['mask']
 compatible=[k for k,x in enumerate(hits[s]) if (x&m)==m]
 blocked_cases.append({'side':s,'mask':m,'matching_patterns':len(compatible),'first_pattern':list(xs[compatible[0]]) if compatible else None})
maxfail=[]
for side,k in enumerate(['even_maxima','odd_maxima']):
 maxima=spec[k]
 maxfail.append(sum(1 for h in hits[side] if not any((h&m)==h for m in maxima)))
bad=sorted(set((s,h) for s,r in enumerate(distinct) for h in r if not any((m&h)==h for m in spec[['even_maxima','odd_maxima'][s]])))
answer={'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'patterns':len(xs),'fifteen_row_even_odd_pairs':survivors,'original_15_rows':rows,'different_half_masks':list(map(len,distinct)),'out_of_sharp_families':maxfail,'out_of_sharp_examples':bad[:10],'blocked_cases':blocked_cases}
(d/'uniform-signature-receipt.json').write_text(json.dumps(answer,indent=2)+'\n')
print('patterns',len(xs),'pairs surviving original 15 rows',survivors,'out of maxima',maxfail,'positive single-side obstructions',sum(b['matching_patterns']==0 for b in blocked_cases),'of',len(blocked_cases),flush=True)

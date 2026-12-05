"""Build one encounter-frequency variable order and one indexed signed-mask catalogue for every retained LRAT row."""
from pathlib import Path
from collections import Counter,defaultdict
import argparse,hashlib,json
q=argparse.ArgumentParser()
q.add_argument('cnf',type=Path);q.add_argument('proof',type=Path);q.add_argument('out',type=Path);a=q.parse_args();a.out.mkdir(parents=True,exist_ok=True)
expected={'cnf':'fd9bbd541eb9ccb3e64a0ea1d92752d368761687d5efa8669eeec223ca42c088','lrat':'f51d6eb9fea155463af882b3eba55e3093e3d7b4d523fa24481fdee16ae8b669'}
for path,reference in [(a.cnf,expected['cnf']),(a.proof,expected['lrat'])]:
    with path.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==reference
with a.cnf.open() as f:
    next(f);original={i:tuple(map(int,l.split()))[:-1] for i,l in enumerate(f,1)}
base=len(original);freq=Counter();used=set();learnt={};stepids=[]
with a.proof.open() as f:
    for line in f:
        row=list(map(int,line.split()));g=row[0];split=row.index(0,1)
        c=tuple(row[1:split]);hints=row[split+1:-1]
        assert g>base and g not in learnt and all(0<h<g for h in hints)
        learnt[g]=c;freq.update({abs(x)-1 for x in c});stepids.append(g)
        used.update(h for h in hints if h<=base)
for h in sorted(used):freq.update({abs(x)-1 for x in original[h]})
variables=sorted(freq,key=lambda v:(-freq[v],v));rank={v:i for i,v in enumerate(variables)}
(a.out/'variables.json').write_text(json.dumps(variables,separators=(',',':'))+'\n')
def mask(c):return sum(1<<j for j in {2*rank[abs(x)-1]+int(x>0) for x in c})
rows={k:original[k] for k in sorted(used)};rows.update(learnt)
catalog=defaultdict(list)
widths=[]
for g,c in sorted(rows.items()):
    w=mask(c);widths.append(w.bit_length())
    catalog[g//1024].append(f'def m{g} : Nat := 0x{w:x}')
for k,ls in catalog.items():
    name='GMask'+str(k).zfill(3)
    (a.out/(name+'.lean')).write_text('\n'.join(['import Init','namespace Green17GlobalMasks']+ls+['end Green17GlobalMasks','']))
varsrc='''import DirectSupport
namespace Green17GlobalMasks
open Green17PackedRup Green17Renamed204 Green17Direct204 Green17Prefix204 Std.Sat
def vars : Array Nat := #[%s]
def emb (i : Nat) := vars[i]?.getD 0
def valuation (f : Nat → Bool) := truth (fun i => (assignment f) (emb i))
theorem opposite (f : Nat → Bool) (i : Nat) (pos : valuation f i=true) :
    valuation f (Green17PackedRup.opposite i)=false :=
  truth_opposite (fun j => (assignment f) (emb j)) i pos
end Green17GlobalMasks
'''%(','.join(map(str,variables)))
(a.out/'GlobalVars.lean').write_text(varsrc)
info={'inputs':len(used),'learned':len(learnt),'vars':len(variables),'largest_original_label':max(variables)+1,
      'original_and_derived_occurrences':freq.total(),'80_percent_occurrences_in_top':next(i for i in range(1,len(variables)+1) if sum(freq[v] for v in variables[:i])*5>=4*freq.total()),
      'objects':len(catalog),'source_bytes':sum((a.out/('GMask'+str(k).zfill(3)+'.lean')).stat().st_size for k in catalog),
      'variable_order_sha256':hashlib.sha256((a.out/'variables.json').read_bytes()).hexdigest(),'median_row_width':sorted(widths)[len(widths)//2],
      'max_row_width':max(widths),'input_hashes':expected}
(a.out/'catalogue-summary.json').write_text(json.dumps(info,indent=2)+'\n');print(info)

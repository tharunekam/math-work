"""All 21-site left halves containing a 19-site interval of length 33."""
from pathlib import Path
from itertools import combinations
import json,subprocess,sys
from decision_programs import forced
here=Path(__file__).resolve().parent
solver=Path(sys.argv[1]).resolve()
output=Path(sys.argv[2]).resolve()
seeds=[7350354871,7365648823,7969628599,7970144695,7970144731,7977791707]
allbits=(1<<45)-1
trees={};mates=set()
def visit(w,off):
    if w.bit_count()==21:
        mates.add(w);return 'hit'
    av=allbits&~(off|forced(w))
    if av.bit_count()<21:return 'reject'
    b=av&~w
    assert b
    j=(b&-b).bit_length()-1
    return [j,visit(w,off|1<<j),visit(w|1<<j,off)]
for a in range(13):
    for v in seeds:
        w=v<<a;off=(((1<<33)-1)^v)<<a
        trees[f'{a}:{v}']=visit(w,off)
cases=sorted(mates)
r=subprocess.run([str(solver)],input=''.join(f'{w} 19\n' for w in cases),capture_output=True,text=True,check=True)
rows={int(v):code for v,k,code in (line.split('\t') for line in r.stdout.splitlines())}
assert len(rows)==len(cases)
def stats(t):
    if isinstance(t,str):return (1,int(t=='hit'),int(t=='reject'))
    l=stats(t[1]);r=stats(t[2]);return 1+l[0]+r[0],l[1]+r[1],l[2]+r[2]
groups=[stats(t) for t in trees.values()]
meta={'windows':len(trees),'different_21_left_masks':len(cases),'discovery_nodes':sum(x[0] for x in groups),'support_hits':sum(x[1] for x in groups),'rejections':sum(x[2] for x in groups),'suffix_nodes':sum(len(s) for s in rows.values()),'max_suffix_nodes':max(map(len,rows.values()))}
output.write_text(json.dumps(dict(summary=meta,trees=trees,programs=rows),separators=(',',':'))+'\n')
print(meta)

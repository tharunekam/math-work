"""Measure how checkpoint cost changes with the number of real mid-run row visits."""
from pathlib import Path
import argparse,json,lzma
p=argparse.ArgumentParser(description=__doc__)
for name in ('plan','directions','source','out'):p.add_argument(name,type=Path)
a=p.parse_args();s=json.loads(lzma.decompress(a.plan.read_bytes()))[0];d=json.loads(lzma.decompress(a.directions.read_bytes()));ops=[(i,d) for w,v in zip(s,d,strict=True) for i,d in zip(w,v,strict=True)]
rank={x:i for i,x in enumerate(sorted({k for k,_ in ops}))};at=json.loads(a.source.read_bytes())['starting_visit']
for n in (0,512,1024):
    title=f'Scale{n}';v=','.join(str((rank[j]<<4)+m) for j,m in ops[at:at+n])
    (a.out/(title+'.lean')).write_text(f'''import Mid
namespace {title}
open W40Mid W40PackedBoard
set_option maxRecDepth 12000 in
def plan : List Nat := [{v}]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def normalized : {{b : Board // plan.foldl generic board = b}} := by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce
theorem checked : plan.foldl generic board = normalized.val := normalized.property
end {title}
#print axioms {title}.checked
''')

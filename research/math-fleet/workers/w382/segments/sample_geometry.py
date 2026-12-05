"""Exercise the same geometry and segment joins used by the full width-45 proof."""
import json
from pathlib import Path
import sys

from generate import sample
from geometry import wires,original,merged,finish
from annotate_cnf import build

def render(out):
    prefix="SegmentedTen";names=sample(out)
    tags,rows=build(10,8,[951]);names.append(wires(out,prefix,tags))
    inputs=[original(out,prefix,10,8,i,rows[i:i+24],i//24) for i in range(0,len(rows),24)]
    names.extend(r["module"] for r in inputs);src=merged(out,prefix,10,8,inputs,0,True)
    parts=[dict(module=prefix+f"Segment{i:04}",local="Part"+str(i),first=204+4*i,stop=min(204+4*(i+1),233)) for i in range(8)]
    result=merged(out,prefix,10,8,parts,0,False)
    names.extend([src["module"],result["module"],finish(out,prefix,10,8,src,result,[951])])
    return names

if __name__=="__main__":
    out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True);print(json.dumps(render(out)))

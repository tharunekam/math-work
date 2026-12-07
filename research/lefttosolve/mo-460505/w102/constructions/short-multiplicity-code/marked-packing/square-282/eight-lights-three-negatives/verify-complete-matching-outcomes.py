"""Require exact input coverage and check that every counted affine root terminates below its limit."""
from pathlib import Path
import hashlib,json,sys
p=sys.argv[1];input_path=Path(sys.argv[2]);outputs=[Path(v) for v in sys.argv[3:]]
records={}
for name in outputs:
 for line in name.read_text().splitlines():
  row=line.split();assert len(row)==13 and row[1::2]==['options','chosen-family','oriented-roots','nodes','terminals','found']
  idx=int(row[0]);assert idx not in records;v=list(map(int,row[2::2]));assert v[-1]==0 and 0<v[4]<=v[3]<2000000
  records[idx]=line
inp={int(line.split()[0]) for line in input_path.read_text().splitlines()};assert inp==set(records)
raw=''.join(records[k]+'\n' for k in sorted(records)).encode()
Path(p+'-all-affine-outcomes.tsv').write_bytes(raw)
v=[list(map(int,records[k].split()[2::2])) for k in sorted(records)]
rec=dict(complete_graphs=len(inp),total_initial_planes=sum(x[0] for x in v),first_choices=sum(x[2] for x in v),nodes=sum(x[3] for x in v),terminal_failures=sum(x[4] for x in v),maximum_nodes=max(x[3] for x in v),search_node_limit=2000000,affine_solutions=0,input_sha256=hashlib.sha256(input_path.read_bytes()).hexdigest(),sorted_outcomes_sha256=hashlib.sha256(raw).hexdigest())
Path(p+'-all-affine-receipt.json').write_text(json.dumps(rec,separators=(',',':'))+'\n');print(p,rec)

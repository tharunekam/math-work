"""Construct and retain every second-phase norm, including purely first-phase components."""
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
import json, subprocess,sys
libpath=Path(__file__).with_name('circle-host-factor-projection.py');spec=spec_from_file_location('proj',libpath);proj=module_from_spec(spec);spec.loader.exec_module(proj)
def norm(row):
    seed=proj.primitive_laurent(row['seed']);guard=[proj.primitive_laurent(q) for q in row['guards']]
    if not all(guard):return []
    if not seed:raise ValueError(('zero seed',row['id']))
    value=proj.ctx.constant(1)
    for f,_ in seed.factor()[1]:
        if all(g%f for g in guard):value*=f
    data=value.to_dict();return [[str(data.get((i,j),0)) for i in range(1+max((a for a,b in data if b==j),default=-1))] for j in range(1+value.degrees()[1])]
if __name__=='__main__':
    rows=[]
    for i in range(240):
        raw=json.loads(subprocess.check_output(['node',str(Path(__file__).with_name('mixed-axis-system-json.js')),str(i)]))
        rows.append(norm(raw))
    Path(sys.argv[1]).write_text(json.dumps(rows,separators=(',',':'))+'\n')

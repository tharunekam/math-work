"""Project an existing Laurent system in the opposite direction exactly."""
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import json,subprocess,sys
p=Path(__file__).with_name('circle-host-factor-projection.py');spec=spec_from_file_location('proj',p);proj=module_from_spec(spec);spec.loader.exec_module(proj)
def swap(row):
    s=lambda terms:[[b,a,c] for a,b,c in terms]
    return {**row,'seed':s(row['seed']),'guards':[s(g) for g in row['guards']],'groups':[[s(g) for g in group] for group in row['groups']]}
if __name__=='__main__':
    src,start,end,out=sys.argv[1:];rows=[]
    for i in range(int(start),int(end)):
        r=json.loads(subprocess.check_output(['node',str(Path(src).resolve()),str(i)]))
        rows.append(proj.solve(swap(r)))
    Path(out).write_text(json.dumps(rows,separators=(',',':'))+'\n')

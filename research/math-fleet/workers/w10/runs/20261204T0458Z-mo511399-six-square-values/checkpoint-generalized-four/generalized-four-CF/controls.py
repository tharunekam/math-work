"""Direct all-squareclasses controls. This code omits every Kummer condition."""
from pathlib import Path
import json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'elliptic-search'))
from cf_hybrid import scan
out=[]
for i in (1,7,14):
    native=json.loads((here/'results'/f'{i:03d}.json').read_text())
    a,b,c=native['abc']
    control=scan(a,b,c,[],120)
    assert control['all_positive']==native['all_x']
    out.append(dict(index=i,abc=[a,b,c],raw_k=control['num_k'],excluded_by_small_moduli=control['local_excluded'],classes=control['classes'],all_x=control['all_positive'],upper_bound=control['bounded_x']))
(here/'direct-controls.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print('Unprojected crosschecks',[(r['index'],r['raw_k'],len(r['classes']))for r in out])

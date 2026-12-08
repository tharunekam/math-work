from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import json,sys
from flint import fmpz_poly
def module(f,name):
 s=spec_from_file_location(name,Path(__file__).with_name(f));m=module_from_spec(s);s.loader.exec_module(m);return m
roots=module('circle-host-exact-radial-supports.py','roots');fields=module('circle-host-exact-phase-pairs.py','fields')
if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text());wanted=sorted(set(j for r in data['strong'] for j in r['pair']));rows={}
    for i in wanted:
        p=data['polys'][i];rows[str(i)]={'rootBoxes':roots.isolate(p),'torsionOrder':int(fields.lift(p).is_cyclotomic())}
    Path(sys.argv[2]).write_text(json.dumps(rows,separators=(',',':'))+'\n')

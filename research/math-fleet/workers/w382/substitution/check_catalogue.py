"""Check the exact width-23 catalogue and two physical 40-point witnesses."""
from hashlib import sha1,sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'extrema'))
from check import BASE,COMPILER,PIN,audit,kernel

def main(prior,out):
    out.mkdir(exist_ok=True,parents=True)
    compiler=subprocess.check_output(['lean','+'+PIN,'--version'],text=True).strip()
    assert COMPILER in compiler
    for name in ('IntervalSearch','SpanBounds','Extrema'):
        rel,sha=BASE[name];original=(prior/rel).read_bytes()
        assert sha1(b'blob '+str(len(original)).encode()+b'\0'+original).hexdigest()==sha
        (out/(name+'.lean')).write_bytes(original);kernel(out,name)
    names=['QuarterCatalogue','QuarterWitnesses']
    for name in names:
        shutil.copyfile(HERE/(name+'.lean'),out/(name+'.lean'))
        kernel(out,name)
    decl=[('QuarterCatalogue','Erdos142Interval90.QuarterCatalogue.classified')]
    decl.extend(('QuarterWitnesses',f'Erdos142Interval90.QuarterWitnesses.reaches{x}') for x in (7769799,7744967))
    result=dict(compiler=compiler,worker=os.environ['GITHUB_SHA'],width=23,population=14,classified_masks=12,
                physical_population=40,verified_witness_profiles=[7769799,7744967],axioms=audit(out,'AuditQuarter',decl),
                sources={f.name:sha256(f.read_bytes()).hexdigest() for f in sorted(out.glob('*.lean'))},exit_status=0)
    (out/'receipt.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':main(*(Path(s).resolve() for s in sys.argv[1:]))

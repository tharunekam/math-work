"""Rebuild the suffix reduction and three exact 85-site profiles using the pinned compiler."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'extrema'))
from check import COMPILER,PIN,audit,kernel

def main(prior,out,part):
    assert part in ("reduction","span85")
    out.mkdir(parents=True,exist_ok=True)
    version=subprocess.check_output(['lean','+'+PIN,'--version'],text=True).strip()
    assert COMPILER in version
    pinned={
        'IntervalSearch':'1bbbe429f44a6dda2b5e2012ffb5fef9845e069d',
        'SpanBounds':'c668dac475b0d8d28a563153d86c74aa5e26c02e',
        'EndpointReduction':'8b4a9f53d32faa50ff881fcb58d35bc3b971a08d',
        'IntervalMonotone':'0b9c300690d11d293cd8675eb836c66df7515be0'
    }
    for name,digest in pinned.items():
        src=prior/(name+'.lean')
        raw=src.read_bytes()
        assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==digest
        shutil.copyfile(src,out/src.name)
        kernel(out,name)
    selected=('Parity','Orientation','SpanReduction','SuffixReduction') if part=='reduction' else ('Survivors85',)
    for name in selected:
        src=(HERE.parent/'lean' if name in ('Parity','Orientation') else HERE)/(name+'.lean')
        shutil.copyfile(src,out/src.name)
        kernel(out,name)
    if part=='reduction':
        decls=[('SuffixReduction','Erdos142Interval90.SpanReduction.upper_of_suffix_bounds')]
    else:
        decls=[('Survivors85',f'Erdos142Interval90.Survivors85.profile{i}') for i in range(3)]
    checked=audit(out,'AuditSuffixReduction',decls)
    result=dict(part=part,compiler=version,worker=os.environ['GITHUB_SHA'],exit_status=0,axioms=checked,
                sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(out.glob('*.lean'))})
    (out/'receipt.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),sys.argv[3])

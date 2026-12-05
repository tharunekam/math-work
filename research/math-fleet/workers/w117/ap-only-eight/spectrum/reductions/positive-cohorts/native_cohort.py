"""Search one proposed positive cohort with the native producer and verify the full tape before it can count."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import subprocess
import sys
from verify_ordinal import source_verifier

exe,formula,proposals,out=map(Path,sys.argv[1:5])
cap=int(sys.argv[5]);indices=list(map(int,sys.argv[6:]))
cases=json.loads(proposals.read_bytes())["selected"];check=source_verifier(formula)
out.mkdir(exist_ok=True,parents=True)
for i in indices:
    path=out/(str(i)+'.json')
    if path.is_file(): continue
    target=cases[i];raw_file=out/(str(i)+'.working')
    r=subprocess.run([exe,formula,raw_file,str(cap),*map(str,target['g'])],capture_output=True,text=True)
    if r.returncode not in (0,10,20): raise RuntimeError(r.stderr)
    result={'status':'bounded','n':raw_file.stat().st_size//2,'cap':cap,'native_stdout':r.stdout}
    if r.returncode==20:
        raw=raw_file.read_bytes();proof=check(raw,target['g'])
        result.update(status='original-only-exclusion',replay=proof,sha=sha256(raw).hexdigest())
        assert result['n']==proof['nodes']
        (out/(str(i)+'.u16.gz')).write_bytes(gzip.compress(raw,compresslevel=5,mtime=0))
    elif r.returncode==10:
        model=set(map(int,r.stdout.splitlines()[1].split()))
        assert all((abs(v) in model)==(v>0) for v in target['g'])
        for line in formula.read_text().splitlines()[1:]:
            assert any((abs(v) in model)==(v>0) for v in map(int,line.split()[:-1]))
        result.update(status='original-satisfying-model',model=sorted(model))
    path.write_text(json.dumps({'index':i,'candidate':target,'result':result},indent=2)+'\n')
    raw_file.unlink()
    print(i,result['status'],result['n'],flush=True)

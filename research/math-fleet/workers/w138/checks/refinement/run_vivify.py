"""Check the C++ output against the unchanged full geometry using the independent Python RUP replayer."""
from pathlib import Path
import gzip
import json
import subprocess
import hashlib
import sys
from recore import SOURCE, SEED, RESULTS, metrics, replay

base=Path(__file__).resolve().parent
folder=RESULTS/('vivified-'+(sys.argv[2] if len(sys.argv)>2 else 'core'))
folder.mkdir(exist_ok=True)
src=base/'vivify.cpp'
exe=folder/'vivify'
parent=Path(sys.argv[1]) if len(sys.argv)>1 else SEED
inp=folder/'input.lrat'
inp.write_bytes(gzip.decompress(parent.read_bytes()))
subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra',str(src),'-o',str(exe)],check=True)
ids,_,_ = metrics(inp.read_text(),35751)
ids_path=folder/'used-input-ids'
ids_path.write_text(' '.join(map(str,ids))+'\n')
ratio=int(sys.argv[3]) if len(sys.argv)>3 else 100
cmd=[str(exe),str(SOURCE),str(inp),str(folder/'short.lrat'),str(ids_path),str(ratio)]
with (folder/'solver.log').open('w') as log:
    subprocess.run(cmd,stdout=log,stderr=log,check=True)
replay(SOURCE,folder/'short.lrat',folder/'verified.lrat')
verified=(folder/'verified.lrat').read_bytes()
used,refs,rows=metrics(verified.decode(),35751)
prior=inp.read_bytes();old_used,old_refs,old_rows=metrics(prior.decode(),35751)
enc=gzip.compress(verified,compresslevel=6,mtime=0)
(folder/'verified.lrat.gz').write_bytes(enc)
digest=lambda b:hashlib.sha256(b).hexdigest()
stats=dict(base_sha256=digest(SOURCE.read_bytes()),code_sha256=digest(src.read_bytes()),prior_sha256=digest(prior),
           prior_hints=old_refs,prior_rows=old_rows,prior_inputs=len(old_used),learned_rows=rows,hints=refs,used_inputs=len(used),
           fully_replayed=True,certificate_sha256=digest(verified),gzip_sha256=digest(enc),gzip_bytes=len(enc),command=cmd)
(folder/'receipt.json').write_text(json.dumps(stats,indent=2)+'\n')
print(json.dumps(stats),flush=True)
for name in ('input.lrat','short.lrat','verified.lrat','vivify'):
    (folder/name).unlink()

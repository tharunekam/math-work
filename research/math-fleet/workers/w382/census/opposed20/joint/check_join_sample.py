"""Match every pair count, all 29 witness counts and the pair checksum for three nonempty borders."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

root=Path(__file__).resolve().parent
population=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
out.mkdir(exist_ok=True,parents=True)
borders=[1587,738947,3266609]
manifest=json.loads((population/'manifest.json').read_bytes())
source=root/'verify_sample.cpp'
binary=out/'verify_sample'
compile_command=['c++','-std=c++20','-O3','-Wall','-Wextra','-Werror',str(source),'-o',str(binary)]
subprocess.run(compile_command,check=True)
cmd=[str(binary)]
for c in manifest['chunks']:
    path=population/c['name']
    if hashlib.sha256(path.read_bytes()).hexdigest()!=c['sha256']:raise ValueError(path)
    cmd.extend([str(path),str(c['prior'])])
cmd.extend(map(str,borders))
p=subprocess.run(cmd,capture_output=True,text=True,check=True)
if p.stderr:raise RuntimeError(p.stderr)
rows=[list(map(int,s.split())) for s in p.stdout.splitlines()]
if [r[0] for r in rows]!=borders:raise ValueError(rows)
for row in rows:
    border,physical,coupled,free,checksum,*counts=row
    original=json.loads((out/f'join-{border}-{border+1}.json').read_bytes())
    values=original['values']
    expected=[values[k] for k in ['physical_words','jointly_compatible_pairs','free_pairs','witness_sum_mod_2pow64']]
    if [physical,coupled,free,checksum]!=expected or counts!=original['witness_counts_by_positive_step']:
        raise ValueError((row,original))
record=dict(compile=compile_command,command=cmd,exit_status=p.returncode,stdout=p.stdout,stderr=p.stderr,
            source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),verified_borders=borders)
(out/'join-independent-sample.json').write_text(json.dumps(record,indent=2)+'\n')
print([(r[0],r[1],r[2]) for r in rows],flush=True)

"""Compile the archived sources with pinned Lean, then replay their compiled proofs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('archive',type=Path)
    ap.add_argument('build',type=Path)
    args=ap.parse_args()
    build=args.build.resolve()
    build.mkdir(parents=True,exist_ok=True)
    if any(build.iterdir()):
        raise SystemExit('Choose an empty build directory.')
    with tarfile.open(args.archive) as tar:
        for entry in tar.getmembers():
            if not entry.isfile() or Path(entry.name).name!=entry.name:
                raise ValueError(entry.name)
            (build/entry.name).write_bytes(tar.extractfile(entry).read())
    m=json.loads((build/'manifest.json').read_text())
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    if m['lean'] not in version or m['commit'][:12] not in version:
        raise RuntimeError(version)
    env={**os.environ,'LEAN_PATH':str(build)}
    records=[]
    for n in m['order']:
        name=n+'.lean'
        if hashlib.sha256((build/name).read_bytes()).hexdigest()!=m['sha256'][name]:
            raise ValueError(name)
        for cmd in (['lean','-j1','-s','65536','-DElab.async=false','-DwarningAsError=true','-o',n+'.olean',name],['leanchecker','-v',n]):
            result=subprocess.run(cmd,cwd=build,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            records.append(dict(argv=cmd,stdout_and_stderr=result.stdout,exit_code=result.returncode))
            (build/'replay.json').write_text(json.dumps({'lean':version,'commands':records},indent=2)+'\n')
            if result.returncode:
                raise RuntimeError(result.stdout)
    print(records[-2]['stdout_and_stderr'],end='')
if __name__=='__main__':
    main()

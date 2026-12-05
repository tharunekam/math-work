"""Bind sealed numerical root steps to their certified geometric groups, using exact archived sources."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('index',type=int);p.add_argument('packet',type=Path)
    p.add_argument('support',type=Path);p.add_argument('geometry',type=Path);p.add_argument('output',type=Path)
    a=p.parse_args();src=Path(__file__).resolve().parent
    meta=json.loads((a.packet/f'descending-manifest-{a.index}.json').read_text())
    archive=a.packet/f'descending-source-range-{a.index}.tar.xz'
    if meta['range']!=a.index or hashlib.sha256(archive.read_bytes()).hexdigest()!=meta['archive_sha256']:
        raise ValueError('wrong source archive for numerical range')
    out=a.output.resolve();out.mkdir(parents=True,exist_ok=True)
    folder=a.packet.resolve()/'objects'
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,folder,a.geometry.resolve(),a.support.resolve()])))
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    if '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:raise ValueError(version)
    print(version,flush=True)
    expected=[f'{prefix}{r}.lean' for r in meta['roots'] for prefix in ('DescentLightDischarge','DescentComplete')]
    with tarfile.open(archive) as tar:
        for name in expected:
            content=tar.extractfile('lean/'+name).read()
            if hashlib.sha256(content).hexdigest()!=meta['source_sha256'][name]:raise ValueError('source hash mismatch: '+name)
            (out/name).write_bytes(content)
    for name in expected:
        m=name.removesuffix('.lean')
        if m.startswith('DescentComplete') and not (folder/('DescentStep'+m[len('DescentComplete'):]+'.olean')).is_file():
            raise ValueError('certified numerical step missing for '+m)
        print(meta['source_sha256'][name],name,flush=True)
        cmd=['lean','-j1','-o',m+'.olean',name];print('+',' '.join(cmd),flush=True)
        run=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(run.stdout,end='',flush=True);log=out/(m+'.log');log.write_text(run.stdout);run.check_returncode()
        subprocess.run([sys.executable,str(src.parent/'checks/audit_lean_log.py'),str(out/name),str(log)],check=True)
    print(len(meta['roots']),'complete unconditional smaller-root steps; exit status 0',flush=True)


if __name__=='__main__':main()

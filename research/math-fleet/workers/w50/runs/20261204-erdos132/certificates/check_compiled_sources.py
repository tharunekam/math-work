"""Incrementally check a bounded source list against previously verified Lean imports."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def sha(file):
    with file.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def compile_files(compiler, sources, imports, output, manifest, targets):
    output.mkdir(parents=True,exist_ok=True)
    audit=Path(__file__).resolve().parent.parent/'checks/audit_lean_log.py'
    env=dict(os.environ, LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in [output]+imports))
    version=subprocess.check_output([compiler,'--version'],text=True).strip()
    print(version,flush=True)
    if '4.33.1' not in version or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
        raise ValueError('unexpected Lean toolchain')
    for name in targets:
        if not re.fullmatch('[A-Z][a-zA-Z0-9]*',name):
            raise ValueError('invalid module name')
        source=sources/(name+'.lean')
        digest=sha(source)
        if manifest.get(source.name)!=digest:
            raise ValueError('unexpected source digest for '+source.name)
        with TemporaryDirectory(dir=output) as directory:
            temp=Path(directory)
            command=[str(compiler),'-j1','-R',str(sources.resolve()),'-o',str(temp/(name+'.olean')),str(source.resolve())]
            print(digest,source.name,flush=True)
            print('+',' '.join(command),flush=True)
            result=subprocess.run(command,env=env,stderr=subprocess.STDOUT,stdout=subprocess.PIPE,text=True)
            (temp/(name+'.log')).write_text(result.stdout)
            print(result.stdout,end='',flush=True)
            result.check_returncode()
            audited=subprocess.check_output([sys.executable,str(audit),str(source),str(temp/(name+'.log'))],text=True)
            print(audited,end='',flush=True)
            if not (temp/(name+'.olean')).is_file():
                raise ValueError('missing compiled module')
            if '#print axioms' in source.read_text() and 'depends on axioms:' not in result.stdout and 'does not depend on any axioms' not in result.stdout:
                raise ValueError('missing axiom report after elaboration')
            receipt={'source_sha256':digest,'lean':version,'command':command,'exit':0,
                     'stdout':result.stdout,'audit':audited,'object_sha256':sha(temp/(name+'.olean'))}
            files=list(temp.iterdir())
            for f in files:
                os.replace(f,output/f.name)
            marker=temp/(name+'.checked.json');marker.write_text(json.dumps(receipt,indent=2)+'\n')
            os.replace(marker,output/marker.name)
    print(f'{len(targets)} source modules passed; exit status 0',flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sources',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('manifest',type=Path)
    parser.add_argument('modules',nargs='+')
    parser.add_argument('--compiler',default=shutil.which('lean') or 'lean')
    parser.add_argument('--imports',type=Path,nargs='+',default=[])
    a=parser.parse_args()
    data=json.loads(a.manifest.read_text())
    compile_files(a.compiler,a.sources,a.imports,a.output,data.get('source_sha256',data),a.modules)

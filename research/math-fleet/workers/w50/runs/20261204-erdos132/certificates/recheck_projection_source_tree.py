"""Compile the complete dependency graph of one or more published theorems from Lean source."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

IMPORT = re.compile(r'^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)',re.M)
PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'


def order(roots, modules):
    done=set();working=set();ordered=[]
    def visit(m):
        if m in done:return
        if m in working:raise ValueError('cyclic Lean source import '+m)
        working.add(m)
        for d in IMPORT.findall(modules[m].read_text()):
            if d in modules:visit(d)
            elif d.split('.')[0] not in {'Init','Lean','Std'}:raise FileNotFoundError('missing imported source '+d)
        working.remove(m);done.add(m);ordered.append(m)
    for r in roots:visit(r)
    return ordered


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sources',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--targets',nargs='+',default=['ProjectionExhaustive'])
    p.add_argument('--plan-only',action='store_true')
    args=p.parse_args()
    src=args.sources.resolve();out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    modules={}
    folders=sorted(d for d in src.glob('*/lean') if d.is_dir())
    if (src/'lean').is_dir():folders.append(src/'lean')
    if not folders:folders=[src]
    for f in (f for d in folders for f in d.glob('*.lean')):
        if f.stem in modules and f.read_bytes()!=modules[f.stem].read_bytes():
            raise ValueError('conflicting source revision for '+f.stem)
        modules[f.stem]=f
    ordered=order(args.targets,modules)
    (out/'order.txt').write_text('\n'.join(ordered)+'\n')
    (out/'source-sha256sums.txt').write_text(''.join(
        hashlib.sha256(modules[m].read_bytes()).hexdigest()+'  '+m+'.lean\n' for m in ordered))
    print(len(ordered),'source modules for',args.targets,flush=True)
    if args.plan_only:return
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    if PIN not in version:raise SystemExit('unexpected toolchain '+version)
    print(version,flush=True)
    env=dict(os.environ,LEAN_PATH=str(out))
    for m in ordered:
        # A fresh output directory is the only custom import path. The source archive contains no objects.
        f=modules[m];cmd=['lean','-j1','-R',str(f.parent),'-o',str(out/(m+'.olean')),str(f)]
        print('+',' '.join(cmd),flush=True)
        run=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        log=out/(m+'.log');log.write_text(run.stdout);print(run.stdout,end='',flush=True);run.check_returncode()
        if '#print axioms ' in f.read_text():
            auditor=Path(__file__).resolve().with_name('audit_lean_log.py')
            if not auditor.is_file():auditor=Path(__file__).resolve().parent.parent/'checks/audit_lean_log.py'
            subprocess.run([sys.executable,str(auditor),str(f),str(log)],check=True)
    print('exit status 0',flush=True)


if __name__=='__main__':
    main()

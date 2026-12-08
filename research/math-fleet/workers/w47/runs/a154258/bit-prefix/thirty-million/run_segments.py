"""Replay source modules and record genuine per-module kernel observations."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
from split_segment import split_segment
from public_modules import public_source

class KernelMemoryError(RuntimeError):
    pass

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run():
    parser=argparse.ArgumentParser()
    parser.add_argument('--generated',type=Path,required=True)
    parser.add_argument('--build',type=Path,required=True)
    parser.add_argument('--lean',type=Path,required=True)
    parser.add_argument('--base-modules',type=Path,required=True)
    parser.add_argument('--core-cache',type=Path,
                        help='Optional local mirror of the same compiler release for hot standard-library imports.')
    parser.add_argument('--start',type=int,nargs='*')
    parser.add_argument('--public-modules',action='store_true')
    args=parser.parse_args()
    src=args.generated.resolve()
    root=Path(__file__).resolve().parent
    build=args.build.resolve()
    build.mkdir(parents=True,exist_ok=True)
    receipt_dir=root/('public-receipts' if args.public_modules else 'receipts')
    receipt_dir.mkdir(exist_ok=True)
    search=[build,args.base_modules.resolve()]
    if args.core_cache:
        search.append(args.core_cache.resolve())
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,search)))
    records=json.loads((src/'segments.json').read_text())
    priorities=[4_004_001,29_904_001,17_504_001]
    if args.start:
        records=[r for r in records if r['start'] in args.start]
    records.sort(key=lambda r:(priorities.index(r['start']) if r['start'] in priorities else 3,
                               0 if r['start']>4_004_000 else 1,r['start']))
    version=subprocess.check_output([args.lean,'--version'],text=True).strip()
    def compile(name, path):
        dest=build/(name+'.lean')
        out=build/(name+'.olean')
        evidence=build/(name+'.json')
        source=path.read_text()
        if args.public_modules:
            source=public_source(source)
        source_sha=hashlib.sha256(source.encode()).hexdigest()
        imports=re.findall(r'^(?:public )?import ([.\w]+)',source,re.M)
        deps={}
        for dep in imports:
            ident=build/(dep+'.json')
            if ident.exists():
                deps[dep]=json.loads(ident.read_text()).get('identity')
            else:
                external=args.base_modules.resolve()/(dep.replace('.','/')+'.olean')
                if external.exists():
                    deps[dep]=digest(external)
        identity=hashlib.sha256(json.dumps([source_sha,deps,version],sort_keys=True).encode()).hexdigest()
        if out.exists() and evidence.exists():
            prior=json.loads(evidence.read_text())
            if prior.get('identity')==identity and prior['olean_sha256']==digest(out):
                return prior
        dest.write_bytes(source.encode("utf-8"))
        cmd=[str(args.lean),'-j1','-M800','-DwarningAsError=true','-o',out.name,dest.name]
        before=time.monotonic()
        proc=subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        entry=dict(module=name,source_sha256=source_sha,identity=identity,imports=deps,lean=version,command=cmd,
                   seconds=round(time.monotonic()-before,3),exit_code=proc.returncode,stdout=proc.stdout)
        if proc.returncode:
            print(json.dumps(entry),flush=True)
            if proc.returncode == -9 or "excessive memory consumption" in proc.stdout:
                raise KernelMemoryError(name)
            raise RuntimeError(name)
        for axioms in re.findall(r'depends on axioms: \[([^\]]*)\]',proc.stdout):
            if set(axioms.split(', '))-{'propext','Classical.choice','Quot.sound'}:
                raise ValueError(axioms)
        entry['olean_sha256']=digest(out)
        evidence.write_text(json.dumps(entry)+'\n')
        return entry
    prereqs=[(n,root) for n in ['SegmentSieveCore','DivisorPages','CertifiedRange']]
    prereqs += [(p.stem,src) for p in sorted(src.glob('TrialGroup*.lean'))]
    prereqs += [(n,src) for n in ['TrialDivisors','BudgetShiftRows']]
    common=[compile(n,p/(n+'.lean')) for n,p in prereqs]
    (receipt_dir/'common.json').write_text(json.dumps(common,indent=2)+'\n')
    for record in records:
        start=record['start']
        layout=build/f'layout-{start}.txt'
        group_limit=int(layout.read_text()) if layout.exists() else 4
        failures={}
        while True:
            modules=split_segment(src/f'Segment{start}.lean',record,group_limit)
            try:
                observations=[compile(n,src/(n+'.lean')) for n in modules]
                break
            except KernelMemoryError as err:
                module=str(err)
                key=(group_limit,module)
                failures[key]=failures.get(key,0)+1
                if 'Part' in module and group_limit>1:
                    group_limit//=2
                    layout.write_text(str(group_limit))
                elif failures[key]>=4:
                    raise
                time.sleep(min(30,3*2**(failures[key]-1)))

        assert 'covers_inputs' in observations[-1]['stdout']
        receipt=dict(interval=record,lean=version,page_group_limit=group_limit,modules=observations)
        (receipt_dir/f'{start}.json').write_text(json.dumps(receipt,indent=2)+'\n')
        print(f"verified [{start}, {record['end']}] in {len(modules)} modules",flush=True)

if __name__=='__main__':
    run()

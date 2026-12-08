"""Compile a balanced join of already checked adjacent closed intervals."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def balanced(records):
    if len(records)==1:
        return records[0][2]
    cut=len(records)//2
    pivot=records[cut-1][1]
    return f"(join (b := {pivot}) {balanced(records[:cut])} {balanced(records[cut:])})"

def run():
    parser=argparse.ArgumentParser()
    parser.add_argument('first',type=int)
    parser.add_argument('last',type=int)
    parser.add_argument('--receipts',type=Path,required=True)
    parser.add_argument('--private-imports',action='store_true')
    parser.add_argument('--build',type=Path,required=True)
    parser.add_argument('--lean',type=Path,required=True)
    parser.add_argument('--base-modules',type=Path,required=True)
    parser.add_argument('--core-cache',type=Path)
    args=parser.parse_args()
    build=args.build.resolve()
    receipts=args.receipts.resolve()
    records=[]
    cursor=args.first
    bound=args.last
    while cursor<=bound:
        src=receipts/f'{cursor}.json'
        doc=json.loads(src.read_text())
        assert doc['interval']['start']==cursor and doc['interval']['end']<=bound
        for module in doc['modules']:
            assert module['exit_code']==0
            assert sha(build/(module['module']+'.lean'))==module['source_sha256']
            assert sha(build/(module['module']+'.olean'))==module['olean_sha256']
        records.append((cursor,doc['interval']['end'],f'B{cursor}.covers_inputs',f'Checked{cursor}'))
        cursor=records[-1][1]+1
    assert cursor==bound+1
    version=subprocess.check_output([args.lean,'--version'],text=True).strip()
    search=[build,args.base_modules.resolve()]
    if args.core_cache:
        search.append(args.core_cache.resolve())
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,search)))
    outputs=[]
    while len(records)>1:
        parts=[]
        for i in range(0,len(records),8):
            group=records[i:i+8]
            if len(group)==1:
                parts+=group
                continue
            start,end=group[0][0],group[-1][1]
            stem='Range' if args.private_imports else 'Join'
            module=f'{stem}{start}To{end}'
            name=(f'range_{start}_{end}' if args.private_imports else f'covers_{start}_{end}')
            header='module\n\npublic import CertifiedRange\n' if args.private_imports else 'module\n\n'
            visibility='import ' if args.private_imports else 'public import '
            source=header+''.join(visibility+r[3]+'\n' for r in group)
            source+=f'\npublic section\nnamespace A154258.SegmentedPrimeCover\n'
            source+=f'theorem {name} : Covers 196443 {start} {end} :=\n  {balanced(group)}\n'
            source+=f'#print axioms {name}\nend A154258.SegmentedPrimeCover\n'
            path=build/(module+'.lean')
            path.write_bytes(source.encode("utf-8"))
            cmd=[str(args.lean),'-j1','-M900','-DwarningAsError=true','-o',module+'.olean',path.name]
            deps={row[3]:sha(build/(row[3]+'.olean')) for row in group}
            deps['CertifiedRange']=sha(build/'CertifiedRange.olean')
            out=build/(module+'.olean')
            cache=build/(module+'-join-check.json')
            if cache.exists() and out.exists():
                saved=json.loads(cache.read_bytes())
                if (saved['dependencies']==deps and saved['lean']==version and saved['source_sha256']==sha(path)
                        and saved['olean_sha256']==sha(out) and saved['exit_code']==0):
                    outputs.append(saved)
                    parts.append((start,end,name,module))
                    continue
            before=time.monotonic()
            cp=subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            if cp.returncode:
                raise RuntimeError((cmd,cp.returncode,cp.stdout))
            assert name in cp.stdout
            for names in re.findall(r'depends on axioms: \[([^\]]*)\]',cp.stdout):
                assert set(names.split(', '))<={'propext','Quot.sound','Classical.choice'}
            entry=dict(module=module,source_sha256=sha(path),olean_sha256=sha(out),dependencies=deps,lean=version,
                command=cmd,exit_code=cp.returncode,stdout=cp.stdout,seconds=round(time.monotonic()-before,3))
            cache.write_text(json.dumps(entry,indent=2)+'\n',encoding='utf-8')
            outputs.append(entry)
            parts.append((start,end,name,module))
        records=parts
    output=dict(lean=version,first=args.first,last=args.last,modules=outputs,endpoint=records[0][2])
    tag='range' if args.private_imports else 'join'
    (receipts/f'{tag}-{args.first}-{args.last}.json').write_text(json.dumps(output,indent=2)+'\n')
    print(output['endpoint'],len(outputs),flush=True)

if __name__=='__main__':
    run()

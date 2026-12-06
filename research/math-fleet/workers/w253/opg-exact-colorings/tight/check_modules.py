"""Check each packed Lean certificate in small modules using the pinned stock kernel."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--source',type=Path,required=True)
parser.add_argument('--output',type=Path,required=True)
parser.add_argument('--receipt',type=Path,required=True)
parser.add_argument('--lean',required=True)
args=parser.parse_args()
source=args.source.read_text()
out=args.output.resolve()
out.mkdir(exist_ok=True,parents=True)
receipt=args.receipt.resolve()
receipt.parent.mkdir(exist_ok=True,parents=True)
names=[3,5,7,11,13,17,19,23]
parsed=re.split(r'(?=^def codes(?:3|5|7|11|13|17|19|23) \(i : Nat\))',source,flags=re.M)
assert len(parsed)==9
namespace='OMA.EricksonBoundary'
parts=[]
def emit(name,imports,text):
    body='prelude\n' + ''.join('import '+module+'\n' for module in imports)
    body+='\nnamespace '+namespace+'\n\n'+text.strip()+'\n\nend '+namespace+'\n'
    (out/(name+'.lean')).write_text(body)
    parts.append(name)
core=parsed[0].split('namespace '+namespace,1)[1].replace('private ','')
emit('W253Core',['Init.Omega','Init.Data.Nat.Lemmas'],core)
# First check the small tables so partial receipts remain informative under memory pressure.
done=[]
for p in reversed(names):
    group=parsed[1+names.index(p)].split('\nend '+namespace)[0]
    start=group.index('set_option maxRecDepth')
    end=group.index(f'theorem small_prime_{p}')
    word='W253P'+str(p)+'Words'
    emit(word,['W253Core'],group[:start].replace('private ',''))
    block=re.findall(r'set_option maxRecDepth.*?(?=set_option maxRecDepth|\Z)',group[start:end],flags=re.S)
    assert block and all('verifyBlock' in part for part in block)
    imports=[]
    for j in range(0,len(block),3):
        name=f'W253P{p}Blocks{j//3}'
        emit(name,[word],''.join(block[j:j+3]).replace('private theorem','theorem'))
        imports.append(name)
    finish=f'W253P{p}Done'
    emit(finish,imports,group[end:])
    done.append(finish)
emit('W253All',done,'\n'.join(f'#print axioms small_prime_{p}' for p in names))
env=dict(os.environ)
env['LEAN_PATH']=str(out)
records={}
if receipt.is_file():
    old=json.loads(receipt.read_text())
    records=old['modules']
for name in parts:
    raw=(out/(name+'.lean')).read_bytes()
    digest=sha256(raw).hexdigest()
    if name in records and records[name]['exit']==0 and records[name]['source_sha256']==digest and (out/(name+'.olean')).exists():
        continue
    t=time.monotonic()
    r=subprocess.run([args.lean,'-j1','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],
        cwd=out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=r.stdout
    records[name]={'source_sha256':digest,'exit':r.returncode,'elapsed_seconds':round(time.monotonic()-t,2),'diagnostics':log}
    receipt.write_text(json.dumps({'certificate_sha256':sha256(args.source.read_bytes()).hexdigest(),
        'modules':records,'last':name},indent=2)+'\n')
    print(name,r.returncode,records[name]['elapsed_seconds'],log.strip(),flush=True)
    if r.returncode or 'sorryAx' in log:
        raise SystemExit(r.returncode or 1)

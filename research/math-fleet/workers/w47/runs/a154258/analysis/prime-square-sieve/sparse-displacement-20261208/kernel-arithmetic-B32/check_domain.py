"""Resume the complete finite second shell, separating expensive kernel reductions when necessary."""
from pathlib import Path
import subprocess,re,sys,time,json
p=Path(__file__).parent
def execute(name):
    out=subprocess.run([sys.executable,'-u',str(p/'run.py'),name],capture_output=True)
    if out.returncode:print(name,out.returncode,(out.stdout+out.stderr).decode()[-500:],flush=True)
    return out.returncode
def separate(part):
    src=p/(part+'.lean');s=src.read_text()
    head,body=s.split('namespace A154258.CoreShell32\n',1)
    decls,closing=body.split('end A154258.CoreShell32',1)
    sections=re.split(r'(?m)(?=^theorem )',decls)
    items=[x for x in sections if x.strip()]
    if len(items)<2:return False
    names=[]
    for k,decl in enumerate(items):
        name=part+'Leaf'+str(k); names.append(name)
        (p/(name+'.lean')).write_text(head+'namespace A154258.CoreShell32\n'+decl+'\nend A154258.CoreShell32\n')
    src.write_text('module\nprelude\n'+''.join('public import '+n+'\n' for n in names))
    return True
def row(i):
    name=f'CoreShell32Row{i:03d}'
    for attempt in range(12):
        if not execute(name):return
        failed=[]
        for f in sorted((p/'logs').glob(name+'Part[0-9].json')):
            try:record=json.loads(f.read_bytes())
            except ValueError:continue
            if record['exit']!=0:failed.append(f.stem)
        if not failed:continue
        for part in failed:separate(part)
    raise RuntimeError(name)
for i in range(355):
    row(i)
    if (i+1)%16==0 or i==354:
        name=f'CoreShell32Cover{i//16*16:03d}'
        if execute(name):raise RuntimeError(name)
        print(name,'proved through row',i,flush=True)
if execute('CoreShell32AllWitnesses'):raise RuntimeError('final dispatch')
print('All 355 rows and the unbounded index bridge kernel-checked.',flush=True)

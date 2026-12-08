"""Resume the complete finite second shell, separating expensive kernel reductions when necessary."""
from pathlib import Path
import subprocess,re,sys,time,json,hashlib
p=Path(__file__).parent
def execute(name):
    out=subprocess.run([sys.executable,'-u',str(p/'run.py'),name],capture_output=True)
    if out.returncode:print(name,out.returncode,(out.stdout+out.stderr).decode()[-500:],flush=True)
    return out.returncode
def separate(part):
    src=p/(part+'.lean');s=src.read_text()
    if 'namespace A154258.CoreShell32\n' not in s:return False
    head,body=s.split('namespace A154258.CoreShell32\n',1)
    decls,closing=body.split('end A154258.CoreShell32',1)
    sections=re.split(r'(?m)(?=^theorem )',decls)
    items=[x for x in sections if x.strip()]
    if len(items)==1:
        if 'interval_of_block' not in items[0]:return False
        m=re.search(r'theorem (\w+) : Interval (.+) (\d+) (\d+) :=',items[0])
        if not m:return False
        thm,pred,start,end=m.groups();start,end=int(start),int(end)
        if end-start<2:return False
        split=(start+end)//2;names=[]
        for idx,(lo,hi) in enumerate([(start,split),(split,end)]):
            name=part+'Q'+str(idx);local=thm+'Q'+str(idx);names.append((name,local))
            decl=f'theorem {local} : Interval {pred} {lo} {hi} :=\n  interval_of_block {lo} {hi-lo} (by decide +kernel)\n'
            (p/(name+'.lean')).write_text(head+'namespace A154258.CoreShell32\n'+decl+'end A154258.CoreShell32\n')
        imports=''.join('public import '+n+'\n' for n,l in names)
        src.write_text(head.replace('prelude\n','prelude\n'+imports,1)+'namespace A154258.CoreShell32\n'+f'theorem {thm} : Interval {pred} {start} {end} := interval_join {names[0][1]} {names[1][1]}\nend A154258.CoreShell32\n')
        return True
    if len(items)<2:return False
    names=[]
    for k,decl in enumerate(items):
        name=part+'Leaf'+str(k); names.append(name)
        (p/(name+'.lean')).write_text(head+'namespace A154258.CoreShell32\n'+decl+'\nend A154258.CoreShell32\n')
    src.write_text('module\nprelude\n'+''.join('public import '+n+'\n' for n in names))
    return True
def row(i):
    name=f'CoreShell32Row{i:03d}'
    for attempt in range(50):
        if not execute(name):return
        failed=[]
        for f in sorted((p/'logs').glob(name+'Part*.json')):
            try:record=json.loads(f.read_bytes())
            except ValueError:continue
            if record['exit']!=0 and record.get('source_sha256')==hashlib.sha256((p/(f.stem+'.lean')).read_bytes()).hexdigest():failed.append(f.stem)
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

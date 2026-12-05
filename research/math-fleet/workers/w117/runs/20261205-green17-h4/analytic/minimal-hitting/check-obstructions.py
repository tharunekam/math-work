"""Generate ordinary Lean decision certificates for every reported arithmetic exclusion."""
from pathlib import Path
import hashlib, json, shutil, subprocess, sys, time
code, work, results = map(lambda a: Path(a).resolve(), sys.argv[1:])
work.mkdir(parents=True,exist_ok=True)
results.mkdir(parents=True,exist_ok=True)
rows=json.loads((code/'obstruction-packets.json').read_text())
assert len(rows)==8541 and len({tuple(r[:4]) for r in rows})==len(rows)
assert rows==sorted(rows,key=lambda r:tuple(r[:4]))
for name in ['RayShape','RayCompatibility','RayWitness']:
    shutil.copy2(code/(name+'.lean'),work/(name+'.lean'))
records=[]
def build(n):
    source=work/(n+'.lean')
    command=['lean','-j1','-DElab.async=false','-o',n+'.olean',n+'.lean']
    tic=time.monotonic()
    out=subprocess.run(command,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (results/(n+'.log')).write_text(out.stdout)
    if out.returncode or any(x in out.stdout for x in ['warning:','error:','sorryAx','Lean.ofReduceBool']):
        raise RuntimeError(str((n,out.returncode,out.stdout)))
    rec={'module':n,'command':command,'exit':out.returncode,'seconds':round(time.monotonic()-tic,3),'sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [source,work/(n+'.olean')]}}
    records.append(rec)
    (results/'modules.json').write_text(json.dumps(records,indent=2)+'\n')
    print(n,rec['seconds'],flush=True)
for n in ['Embed12Rules','RayShape','RayCompatibility','RayWitness']:
    build(n)
keys=['','collision','redThree','blueSeventeen','endpoint']
groups=[]
for index,at in enumerate(range(0,len(rows),96)):
    sub=rows[at:at+96]
    name='RayPage'+str(index).zfill(3)
    data=[]
    for p,d,q,e,k,arg in sub:
        vals=arg if isinstance(arg,list) else [arg]
        entry='⟨%s,%s,%s,%s,.%s %s⟩'%(p,d,q,e,keys[k],' '.join(map(str,vals)))
        data.append(entry)
    stem='g'+str(index)
    content='import RayWitness\n\nnamespace Green17Private.Arithmetic\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    content+='def '+stem+' : List BoundaryCase := [\n'+',\n'.join(data)+']\n'
    content+='theorem '+stem+'_certifies : ∀ c∈'+stem+', ¬Compatible c.p c.d c.q c.e := certifies_page '+stem+' (by decide)\n'
    content+='theorem '+stem+'_length : '+stem+'.length='+str(len(sub))+' := by decide\n'
    content+='#print axioms '+stem+'_certifies\nend Green17Private.Arithmetic\n'
    (work/(name+'.lean')).write_text(content);build(name)
    groups.append((stem,len(sub)))
imports=''.join('import RayPage'+str(i).zfill(3)+'\n' for i in range(len(groups)))
ambient=imports+'\nnamespace Green17Private.Arithmetic\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
counter=0
while len(groups)>1:
    nxt=[]
    for pos in range(0,len(groups),2):
        if pos+1==len(groups):nxt.append(groups[pos]);continue
        (a,na),(b,nb)=groups[pos:pos+2]
        root='j'+str(counter);counter+=1
        ambient+='def '+root+' := '+a+' ++ '+b+'\n'
        ambient+='theorem '+root+'_certifies : ∀ c∈'+root+', ¬Compatible c.p c.d c.q c.e := by\n  intro c h\n  rcases List.mem_append.mp h with s|s\n  · exact '+a+'_certifies c s\n  · exact '+b+'_certifies c s\n'
        ambient+='theorem '+root+'_length : '+root+'.length='+str(na+nb)+' := by\n  change ('+a+' ++ '+b+').length = _\n  rw [List.length_append,'+a+'_length,'+b+'_length]\n'
        nxt.append((root,na+nb))
    groups=nxt
last=groups[0][0]
ambient+='def allObstructions := '+last+'\n'
ambient+='theorem all_8541 : ∀ c∈allObstructions, ¬Compatible c.p c.d c.q c.e := '+last+'_certifies\n'
ambient+='theorem count_8541 : allObstructions.length=8541 := '+last+'_length\n'
ambient+='#print axioms all_8541\n#print axioms count_8541\nend Green17Private.Arithmetic\n'
(work/'RayAll.lean').write_text(ambient);build('RayAll')
archive=results/'complete-ordinary-objects.tar.xz'
subprocess.run(['tar','-cJf',str(archive)]+[p.name for p in sorted([*work.glob('*.lean'),*work.glob('*.olean')])],cwd=work,check=True)
print('artifact',archive.stat().st_size,hashlib.sha256(archive.read_bytes()).hexdigest(),flush=True)

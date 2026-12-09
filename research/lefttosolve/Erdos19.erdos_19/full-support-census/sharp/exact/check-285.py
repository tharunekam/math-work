"""Generate and check the tight ten-color upper bound for all 285 cases."""
from pathlib import Path
import hashlib,json,os,subprocess,sys,time
base=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve();out.mkdir(exist_ok=True)
cmdlean=sys.argv[2]
helpers=Path(sys.argv[3]).resolve()
data=(base/'degree-ten-certificates.json').read_bytes()
assert hashlib.sha256(data).hexdigest()=='95e6f0716a9d9052536942de553b06a6de76ec4b6a82817b9dfb60bedc7bd331'
models=json.loads(data)['ten_colors'];assert len(models)==285
rows=[]
for key,digits in models.items():
    ms=list(map(int,key.split(',')))
    keys=ms+[b for i in range(13) for j in range(i) if all(((b:=1<<i|1<<j)&m)!=b for m in ms)]
    colors=dict(zip(sorted(keys),[int(x,16) for x in digits],strict=True))
    packed=sum(colors[m]<<(4*i) for i,m in enumerate(keys))
    rows.append('(['+key+'],'+hex(packed)+')')
docs=[]
for i in range(0,len(rows),32):
    group=rows[i:i+32]
    tag=f'OptimalTen{i:03d}'
    doc='import E19FastPacked\nnamespace E19Packed.Exact\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
    for j in range(0,len(group),8):
        name=f'cases{i+j}';part=group[j:j+8]
        doc+=f'def {name} : List (List Nat × Nat) := ['+',\n'.join(part)+']\n'
        doc+=f'theorem {name}_proper : {name}.all (good 10) = true := Fast.all_good 10 {name} (by decide +kernel)\n#print axioms {name}_proper\n'
    doc+='end E19Packed.Exact\n'
    (out/(tag+'.lean')).write_text(doc);docs.append(tag)
env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[helpers,out]))}
for n in docs:
    previous=out/(n+'.json')
    if previous.is_file() and previous.stat().st_size:
        earlier=json.loads(previous.read_text())
        messages=[json.loads(q) for q in earlier['out'].splitlines()]
        if (earlier['source_sha256']==hashlib.sha256((out/(n+'.lean')).read_bytes()).hexdigest()
            and earlier['exit']==0 and not earlier['err'] and messages
            and all(q['severity']=='information' and '[propext, Classical.choice, Quot.sound]' in q['data'] for q in messages)
            and (out/(n+'.olean')).is_file() and (out/(n+'.olean')).stat().st_size>0):
            continue
    cmd=[cmdlean,'-j1','-DElab.async=false','-DwarningAsError=true','--json','-o',n+'.olean',n+'.lean']
    start=time.monotonic();p=subprocess.run(cmd,cwd=out,env=env,capture_output=True,timeout=1500)
    receipt={'module':n,'command':cmd,'source_sha256':hashlib.sha256((out/(n+'.lean')).read_bytes()).hexdigest(),'elapsed':time.monotonic()-start,'exit':p.returncode,'out':p.stdout.decode(),'err':p.stderr.decode()}
    (out/(n+'.json')).write_text(json.dumps(receipt)+'\n');print(n,p.returncode,receipt['elapsed'],flush=True)
    assert p.returncode==0 and not p.stderr,receipt
    messages=[json.loads(q) for q in p.stdout.splitlines()]
    assert messages and all(q['severity']=='information' and '[propext, Classical.choice, Quot.sound]' in q['data'] for q in messages),receipt

from hashlib import sha256
from pathlib import Path
import json,os,subprocess,sys,time,re
q=Path(__file__).resolve().parent; graph=q.parent/'opt-upstream'
mode=sys.argv[1];work=q/(mode+'-flat'+sys.argv[2]);lean=Path(sys.argv[3]).resolve()
m=json.loads((work/'manifest.json').read_text())
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,q/(mode+'-ground'),q,graph/('lex-'+mode),graph/'lex-geometry',graph])))
receipt=work/'native.json';r={'mode':mode,'width':m['width'],'compiler':subprocess.check_output([str(lean),'--version'],text=True).strip(),'components':{},'probes':{}}
prior=json.loads(receipt.read_text()) if receipt.exists() else {}
if r['compiler']==prior.get('compiler'): r.update(prior)
def save():
    tmp=receipt.with_suffix('.tmp');tmp.write_text(json.dumps(r,indent=2)+'\n');tmp.replace(receipt)
for mod in ('FlatLearned','FlatHints','FlatBase'):
    file=work/(mod+'.lean'); h=sha256(file.read_bytes()).hexdigest();o=work/(mod+'.olean')
    assert h==m['components'][file.name]['sha256']
    if r['components'].get(mod,{}).get('sha256')==h and o.exists() and sha256(o.read_bytes()).hexdigest()==r['components'][mod].get('object'):continue
    start=time.monotonic()
    z=subprocess.run([str(lean),'-j1','-M','1200','-DmaxRecDepth=100000','-o',o.name,file.name],cwd=work,env=env,capture_output=True,text=True)
    print(mod,z.returncode,(z.stdout+z.stderr).strip(),flush=True);z.check_returncode()
    r['components'][mod]={'sha256':h,'object':sha256(o.read_bytes()).hexdigest(),'seconds':round(time.monotonic()-start,2)};save()
for j in m['probes']:
    key=str(j)
    if key in r['probes'] and r['probes'][key].get('exit')==0:continue
    src=f'import FlatBase\nopen W386Flat\ntheorem W386Test.sample{j} : good {j} = true := by decide +kernel\n#print axioms W386Test.sample{j}\n'
    f=work/(f'Probe{j}.lean');f.write_text(src);start=time.monotonic()
    try:
        z=subprocess.run([str(lean),'-j1','-M','1300','-DmaxRecDepth=100000','-DmaxHeartbeats=0',f.name],cwd=work,env=env,capture_output=True,text=True,timeout=150)
        stdout=z.stdout+z.stderr
        r['probes'][key]={'exit':z.returncode,'seconds':round(time.monotonic()-start,2),'stdout':stdout[-950:],'source_sha256':sha256(src.encode()).hexdigest()}
        if z.returncode==0:
            found=re.fullmatch(r"'W386Test\.sample\d+' depends on axioms: \[([^\]]*)\]\s*",stdout)
            assert found and set(found[1].split(', '))<={'propext','Classical.choice','Quot.sound'}
    except subprocess.TimeoutExpired:r['probes'][key]={'timeout':150}
    print('native probe',j,r['probes'][key],flush=True);save()

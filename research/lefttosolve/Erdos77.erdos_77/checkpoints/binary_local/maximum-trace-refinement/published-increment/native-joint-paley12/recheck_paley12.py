from pathlib import Path
import subprocess,sys,os,json,time,hashlib,re
root=Path(__file__).resolve().parent
src=root/'paley11-replay'/'stage';obj=root/'paley11-replay'/'objects';logs=root/'paley11-replay'/'logs'
for target in [src,obj,logs]:target.mkdir(parents=True,exist_ok=True)
pins={"RamseyPaleyBase":"e504a1848495efd980a096d856b34dcba8843a31","RamseyPaleyDuality":"65ade37bf6f27e26ec00fe2e24caf137ee6133f3","RamseyPaleyFourCores":"2c2e30c3fadd1cd06fc75a59a819eae7d66df0c6","RamseyTensorSums":"1c519370a1d341d2f2630339d13938f808ea5247","RamseyPaleyTensor":"3a77e12dde3519b4b073aa3a37a70b180ef13565","RamseyPaleyTensorPacking":"d9828307e07bad555a17f455328577abf5246449","RamseyPaleyIntegerCap":"a1533e65da4d0541cb74453282afc80edc92d090","RamseyPaleyRoundedTensor":"153b450d71cb146f48cafc5cb039eacc8936228e","RamseyPaleyCompression":"afff314e71d887061a9a92e88ace5cc752e73c27","RamseyPaleySquare":"4955fb000e64c9ec590420d48cf6bbf0caca2ad7","RamseyPaleyHandle":"760925f6b6a41df47762ae72434b316f9b2f5466","RamseyPaleySquareMaximum":"fcaa6eebceff5c8e0a41e272a8283c3d62988468"}
source_ref='04724f7e8d56ead15c385bba6f1fdeef7fe2887e';expected=[5,4,5,2,2,4,3,3,6,1,2,3]
def sha(data):return hashlib.sha256(data).hexdigest()
def gitsha(data):return hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()
def store(path,data):
    tmp=path.with_name(path.name+'.new');tmp.write_text(json.dumps(data,indent=2)+'\n');tmp.replace(path)
lean='/workspace/scratch/659b5f8257d7/lean-replay/lean-4.33.1-linux/bin/lean'
lib=Path('/dev/shm/w16-core-lib-4331/libleanshared.so')
with lib.open('rb') as f:libsha=hashlib.file_digest(f,'sha256').hexdigest()
assert libsha=='23d636cac1cadcba37beac30eff9b9b20d66cee726cf5defb4ae39f1284a3e5a'
version=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
env=dict(os.environ,LEAN_PATH=str(obj)+':/dev/shm/w16-lean-core-4331',LD_PRELOAD=str(lib))
entries={}
for (name,pin),count in zip(pins.items(),expected):
    s=src/(name+'.lean');d=(root/s.name).read_bytes();assert gitsha(d)==pin,name;s.write_bytes(d)
    o=obj/(name+'.olean');lg=logs/(name+'.log');vr=logs/(name+'.json')
    imports=re.findall(r'(?m)^import (\w+)\s*$',d.decode())
    deps={a:entries[a]['olean_sha256'] for a in imports if a in pins and entries.get(a,{}).get('accepted')}
    if any(a not in deps for a in imports if a in pins):
        entries[name]={'accepted':False,'blocked':[a for a in imports if a in pins and a not in deps]};continue
    if vr.exists():
        x=json.loads(vr.read_text())
        if x.get('accepted') and x.get('deps')==deps and x['source_blob']==pin and o.exists() and sha(o.read_bytes())==x['olean_sha256'] and lg.exists() and sha(lg.read_bytes())==x['stdout_sha256']:
            entries[name]=x;print(name,'authentic accepted prefix',flush=True);continue
    cmd=[lean,'-j1','-M420','-DElab.async=false','-DwarningAsError=true','--json','--root='+str(src),'-o',str(o),str(s)]
    start=time.monotonic()
    try:r=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=480);code=r.returncode;out=r.stdout
    except subprocess.TimeoutExpired as e:code=124;out=e.stdout or b''
    axioms={};diagnostics=[]
    for line in out.decode().splitlines():
        if not line.startswith('{'):continue
        v=json.loads(line)
        if v.get('severity') in ('error','warning'):diagnostics.append(v)
        a=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",v.get('data',''));b=re.fullmatch(r"'([^']+)' does not depend on any axioms",v.get('data',''))
        if a:axioms[a[1]]=[x.strip() for x in a[2].split(',') if x.strip()]
        if b:axioms[b[1]]=[]
    exp=re.findall(r'(?m)^#print axioms ([\w.]+)\s*$',d.decode());acc=code==0 and o.exists() and o.read_bytes()[:5]==b'olean' and not diagnostics and set(axioms)==set(exp) and len(exp)==count and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in axioms.values())
    row=dict(accepted=acc,exit=code,source_blob=pin,source_sha256=sha(d),stdout_sha256=sha(out),olean_sha256=sha(o.read_bytes()) if acc else None,command=cmd,seconds=round(time.monotonic()-start,3),axioms=axioms,diagnostics=diagnostics,deps=deps)
    lg.write_bytes(out);store(vr,row);entries[name]=row
    print(name,code,acc,len(axioms),row['seconds'],flush=True)
    if not acc and code in (-9,124):break
allpass=len(entries)==len(pins) and all(x.get('accepted') for x in entries.values());store(root/'paley11-replay'/'receipt.json',dict(source_ref=source_ref,lean=version,official_library_sha256=libsha,accepted=allpass,modules=entries,audits=sum(len(x.get('axioms',{})) for x in entries.values() if x.get('accepted'))))
sys.exit(0 if allpass else 1)

from pathlib import Path
import datetime,hashlib,json,os,re,struct,subprocess,time
base=Path(__file__).resolve().parents[1]
out=base/'endpoint'
lean=Path('toolchain/lean-4.33.1-linux/bin/lean').resolve()
standards={'propext','Classical.choice','Quot.sound'}
def digest(data):return hashlib.sha256(data).hexdigest()
def intact(data):
    return len(data)>96 and struct.unpack_from('<Q',data,88)[0]-struct.unpack_from('<Q',data,80)[0]+56==len(data)
parents=[
 ('TwinExchange',base/'ranked-advice',base/'ranked-advice/twin-exchange-receipt.json'),
 ('MarkedTwins',out,out/'MarkedTwins.kernel.json'),
 ('NeighborBundles',out,out/'NeighborBundles.json'),
 ('PlacedBundle',out,out/'PlacedBundle.kernel.json')]
imports={}
for name,folder,record in parents:
    receipt=json.loads(record.read_bytes())
    src=(folder/(name+'.lean')).read_bytes();obj=(folder/(name+'.olean')).read_bytes()
    assert receipt['exit']==0 and digest(src)==receipt.get('source',receipt.get('sha256')),name
    assert intact(obj) and digest(obj)==receipt['object'],name
    imports[name]=dict(source=digest(src),object=digest(obj),receipt=str(record),receipt_sha256=digest(record.read_bytes()))
for name in ['EndpointProgram','EndpointPlacement']:
    folder=base/'classes-check/receipts';receipt=json.loads((folder/(name+'.json')).read_bytes())
    obj=(folder/(name+'.olean')).read_bytes()
    assert receipt['passed'] and intact(obj) and digest(obj)==receipt['object']
    assert digest((out/(name+'.lean')).read_bytes())==receipt['source']
    imports[name]=dict(source=receipt['source'],object=receipt['object'],receipt=str(folder/(name+'.json')))
    (out/(name+'.olean')).write_bytes(obj)
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out.resolve(),(base/'ranked-advice').resolve()])))
version=subprocess.check_output([lean,'--version'],text=True).strip()
for name in ['TwinPrefix','MarkedPrefix','MarkedClasses','CanonicalBundle','SelectedChildren','RowClasses']:
    source=out/(name+'.lean');obj=out/(name+'.olean')
    expected=re.findall(r'^#print axioms (.+)$',source.read_text(),re.M)
    obj.unlink(missing_ok=True)
    command=[str(lean),'-j1','-M750','-DwarningAsError=true','-o',obj.name,source.name]
    started=time.monotonic()
    try:
        result=subprocess.run(command,cwd=out,env=env,capture_output=True,timeout=300)
        status=result.returncode;stdout=result.stdout;stderr=result.stderr
    except subprocess.TimeoutExpired as e:
        status=124;stdout=e.stdout or b'';stderr=e.stderr or b''
    payload=obj.read_bytes() if obj.is_file() else b''
    reports={}
    for decl,axioms in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",stdout.decode(errors='replace')):
        reports[decl]=[x.strip() for x in axioms.split(',') if x.strip()]
    for decl in re.findall(r"'([^']+)' does not depend on any axioms",stdout.decode(errors='replace')):
        reports[decl]=[]
    passed=status==0 and intact(payload) and set(reports)==set(expected) and all(set(xs)<=standards for xs in reports.values())
    record=dict(name=name,version=version,command=command,cwd=str(out.resolve()),seconds=round(time.monotonic()-started,3),exit=status,source=digest(source.read_bytes()),object=digest(payload) if intact(payload) else None,reports=reports,passed=passed,imports=imports,stdout=stdout.decode(errors='replace'),stderr=stderr.decode(errors='replace'))
    print(json.dumps(record),flush=True)
    (out/(name+'.original.json')).write_text(json.dumps(record,indent=2)+'\n')
    (out/(name+'.stdout')).write_bytes(stdout)
    (out/(name+'.stderr')).write_bytes(stderr)
    if not passed:break
    imports[name]=dict(source=record['source'],object=record['object'],receipt=str(out/(name+'.original.json')))

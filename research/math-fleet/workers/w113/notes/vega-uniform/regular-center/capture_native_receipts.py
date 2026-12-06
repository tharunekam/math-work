"""Read the small immutable native archives and retain their genuine receipts as Git blobs."""
import base64
import hashlib
import io
import json
from pathlib import Path
import subprocess
import zipfile

REPO='repos/tharunekam/math-work'
OUT=Path('original-minima-verdict/evidence')
def gh(path):
    return subprocess.check_output(['gh','api',REPO+path])
def tag(name,raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+bytes(1)+raw).hexdigest()
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def stage(name,raw):
    code=tag(name,raw)
    body=json.dumps({'content':base64.b64encode(raw).decode(),'encoding':'base64'}).encode()
    cmd=['gh','api','-X','POST',REPO+'/git/blobs','--input','-']
    result=json.loads(subprocess.check_output(cmd,input=body))
    assert result['sha']==code
    print('VERIFIED_NATIVE_EVIDENCE_BLOB',json.dumps({'name':name,'git_blob':code,'sha256':sha(raw),'bytes':len(raw)},sort_keys=True),flush=True)
def packet(run,head,artifact,expected,size):
    art=json.loads(gh('/actions/artifacts/'+str(artifact)))
    assert (art['workflow_run']['id'],art['workflow_run']['head_sha'],art['digest'],art['size_in_bytes'])==(run,head,'sha256:'+expected,size)
    raw=gh('/actions/artifacts/'+str(artifact)+'/zip')
    assert sha(raw)==expected and len(raw)==size
    z=zipfile.ZipFile(io.BytesIO(raw))
    assert len(set(z.namelist()))==len(z.namelist()) and z.testzip() is None
    return raw,z
def pick(z,suffix):
    names=[x for x in z.namelist() if x==suffix or x.endswith('/'+suffix)]
    assert len(names)==1,(suffix,names)
    return z.read(names[0])
def main():
    OUT.mkdir(exist_ok=True,parents=True)
    raw,z=packet(47513623053,'4557631c7c6fbfc186defb9ea86e2956fcac00be',15969735350,'03a379aa263575145917d5eb1232d770363f6d5c4b8e24323dec13439f982c95',234242)
    rec=pick(z,'sources/C00/receipt.json');row=json.loads(rec)
    assert row['region']==0 and row['run']==47513623053 and row['target']=='W113Vega13.C00.solved'
    assert len([k for k in row['verified_files'] if k.endswith('.olean')])==697
    z.close()
    for name,v in [('15969735350-integrated-original.zip',raw),('15969735350-C00-receipt.json',rec)]:
        (OUT/name).write_bytes(v);stage(name,v)
    raw,z=packet(47600833425,'76d92637c006df17be5bfdda8ff37c929c979bff',15974604508,'a3d10fc5b0825ca9cf207a4849f49034a09da4f1573ef6b7c0ce543c65e20c1a',174278)
    summ=pick(z,'verified-full-coefficient-family.json')
    row=json.loads(summ);assert row['coefficient_records']==6197 and row['coefficient_controls']==18591
    assert row['module']['olean_sha256']=='9f5a2b2796fdd914ec07615bd9e378dcc43a75457b32cad800876d1bcd3b3de0'
    z.close()
    for name,v in [('15974604508-control-original.zip',raw),('15974604508-native-coefficients.json',summ)]:
        (OUT/name).write_bytes(v);stage(name,v)
    raw,z=packet(47652758048,'e776dabdc1514a6eedde56f883d9e05407574498',15996190138,'92576bc05c29097cb325d74c2cf9ecd29c7c734f875928d07259a770fc8530de',5829894)
    vals={k:pick(z,k) for k in ('accepted-exact-original-minimum.json','accepted-global-minimum.json')}
    assert json.loads(vals['accepted-exact-original-minimum.json'])['distinct_policies']==53248
    assert json.loads(vals['accepted-global-minimum.json'])['attained_cost']=='1/82'
    z.close()
    for name,v in [('15996190138-ray-original.zip',raw),*vals.items()]:
        (OUT/name).write_bytes(v);stage(name,v)
if __name__=='__main__':main()

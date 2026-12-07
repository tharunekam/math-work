"""Authenticated, resumable finite closure for one frozen pair of native planes."""
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from urllib.error import HTTPError, URLError
import zlib

HERE = Path(__file__).resolve().parent
PAIRS = HERE.parent
REPO = Path.cwd().resolve()
AREA = HERE.relative_to(REPO)
SCOPE = 'specimen-323-native19-425-native33-870-complete-gluing-v1'
ROOT_SHA = '9f0ffadcca9ab56396f370b285e1fc6bb1fb7f21'
EXPECTED_SIGNED = '327b718a9e7428017b2710fdb657c01b27fae2b1a7f2219af49884c819480a64'
EXPECTED_GLUED = 'aa1d2f0eac5cf3065dc675bcfaa1df4958b3a40708e90e584c1f9fc9d797375b'

def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded

def encode(data):
    return (json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n').encode()

def sha(data):
    return hashlib.sha256(data).hexdigest()

def command(cwd, *cmd, accept=(0,)):
    result = subprocess.run(list(map(str, cmd)), cwd=cwd, text=True, capture_output=True)
    print(result.stdout, result.stderr, flush=True)
    if result.returncode not in accept:
        raise RuntimeError(f'{cmd[0]} exited {result.returncode}')
    return result.returncode, result.stdout

def equation_key(line):
    f,g,s=map(int,line.split()[:3])
    neg=sum((-(s//k)%3)*k for k in (1,3,9,27,81,243,729))
    return min((f,g,s),(g,f,neg))

def records(raw):
    result={}
    for line in raw.decode().splitlines():
        if line:
            key=equation_key(line)
            if key in result:raise ValueError('repeated normalized plane equation')
            result[key]=line
    return result

def serialize(lines):
    return ''.join(line+'\n' for line in lines.values()).encode()

def publish(api, path, data):
    assert path.is_relative_to(AREA/'checkpoints')
    rel=path.relative_to(AREA/'checkpoints')
    assert re.fullmatch(r'stage-[0-9]{3}/(result\.json|[a-f0-9]{64}-[0-9]{3}\.json)',str(rel))
    for attempt in range(12):
        old=api.remote(path)
        if old is not None:
            assert data==old
            return
        try:
            api.api(path,{'branch':api.BRANCH,'message':f'mo-460505: save native 425/870 closure {rel}', 'content':base64.b64encode(data).decode()})
        except HTTPError as exc:
            if exc.code not in (409,422,429,500,502,503,504):raise
        except (TimeoutError,URLError):pass
        old=api.remote(path)
        if old is not None:
            assert data==old
            return
        time.sleep(min(10,attempt+1))
    raise RuntimeError('unable to verify the scientific checkpoint')

def put_parts(api, folder, data):
    compressed=zlib.compress(data,9)
    h=sha(data);names=[]
    for offset in range(0,len(compressed),128000):
        chunk=compressed[offset:offset+128000]
        name=f'{h}-{len(names):03d}.json'
        publish(api,folder/name,encode({'decoded_sha256':h,'piece':len(names),'compressed_base64':base64.b64encode(chunk).decode()}))
        names.append(name)
    return {'sha256':h,'bytes':len(data),'parts':names}

def restore(api, folder, spec):
    compressed=[]
    for i,name in enumerate(spec['parts']):
        assert name==f"{spec['sha256']}-{i:03d}.json"
        q=json.loads(api.remote(folder/name))
        assert q['piece']==i and q['decoded_sha256']==spec['sha256']
        compressed.append(base64.b64decode(q['compressed_base64'],validate=True))
    data=zlib.decompress(b''.join(compressed))
    assert len(data)==spec['bytes'] and sha(data)==spec['sha256']
    return data

def main():
    assert os.environ['GITHUB_REPOSITORY']=='tharunekam/math-work'
    assert os.environ['GITHUB_REF']=='refs/heads/research/math-fleet/w102'
    request=Path(sys.argv[1]).resolve();temp=Path(sys.argv[2]).resolve()
    assert request.parent==HERE/'requests' and request.suffix=='.json'
    req=json.loads(request.read_text())
    assert req['scope']==SCOPE and req['base']==ROOT_SHA
    start,end=req['first_stage'],req['last_stage']
    assert 1<=start<=end<=128 and end-start<8
    for name,blob in req['frozen_blobs'].items():
        assert (REPO/name).resolve().is_relative_to(REPO)
        assert subprocess.check_output(['git','hash-object','--',name],text=True).strip()==blob
    bootstrap=module('w102_pair_bootstrap',PAIRS/'advance-native33-870.py')
    api=module('w102_native425_checkpoint',bootstrap.RUN/'advance.py')
    assert api.BRANCH=='research/math-fleet/w102'
    temp.mkdir(parents=True,exist_ok=True)
    remote=AREA/'checkpoints'
    prior=None;equations=None;prepared=False
    for step in range(start,end+1):
        folder=remote/f'stage-{step:03d}'
        previous_folder=remote/f'stage-{step-1:03d}'
        present=api.remote(folder/'result.json')
        if present is not None:
            q=json.loads(present);assert q['scope']==SCOPE and q['stage']==step
            if q['outcome']!='continue':return
            prior=equations=None
            continue
        if not prepared:
            command(REPO,sys.executable,bootstrap.MEM/'prepare-membership-ledger.py',REPO,temp)
            command(REPO,sys.executable,bootstrap.BANK/'decode-native-59984.py',bootstrap.BANK/'native-59984-physical.json',temp/'native.bin')
            for source,exe in [(PAIRS/'independent-fixed-point.c','initial'),(HERE/'signed-after-equations.c','glue'),(HERE/'verify-plane-equations.c','triangles')]:
                command(temp,'cc','-std=c11','-O2',source,'-o',temp/exe)
            prepared=True
        if prior is None:
            if step==1:
                command(temp,temp/'initial','425','870','raw.bin')
                raw=(temp/'raw.bin').read_bytes();assert sha(raw)==EXPECTED_SIGNED
                command(temp,temp/'glue','425','870','prior.bin','raw.bin',HERE/'plane-equations.txt')
                prior=(temp/'prior.bin').read_bytes();assert sha(prior)==EXPECTED_GLUED
                command(temp,temp/'triangles','425','870','prior.bin','initial-equations.txt')
                equations=(temp/'initial-equations.txt').read_bytes();assert len(records(equations))==206
            else:
                prev=json.loads(api.remote(previous_folder/'result.json'))
                assert prev['scope']==SCOPE and prev['stage']==step-1 and prev['outcome']=='continue'
                if step==start:assert sha(encode(prev))==req['previous_result_sha256']
                prior=restore(api,previous_folder,prev['ledger'])
                equations=restore(api,previous_folder,prev['next_equations'])
        if step==1:assert req['previous_result_sha256']==EXPECTED_GLUED
        (temp/'prior.bin').write_bytes(prior);(temp/'apply.txt').write_bytes(equations)
        status,log=command(temp,temp/'glue','425','870','current.bin','prior.bin','apply.txt',accept=(0,3,4))
        result={'scope':SCOPE,'scientific_source':ROOT_SHA,'stage':step,'prior_sha256':sha(prior),'input_equations_sha256':sha(equations),'signed_log':log,'signed_exit':status}
        if status:
            result['outcome']='signed contradiction for independent replay'
        else:
            cur=(temp/'current.bin').read_bytes()
            assert len(cur)==len(prior)==7612947 and all(x in (0,y) for x,y in zip(prior,cur))
            result['positive']=cur.count(1);result['exterior']=cur.count(2)
            result['ledger']=put_parts(api,folder,cur)
            _,log=command(temp,temp/'triangles','425','870','current.bin','next.txt','all')
            equations0=records(equations)
            found=(temp/'next.txt').read_bytes()
            discovered=records(found)
            bad=[s for s in discovered.values() if int(s.split('|')[1].split()[3])>=0 or int(s.split('|')[1].split()[4])>27]
            additions={k:v for k,v in discovered.items() if k not in equations0}
            result.update({'all_triangle_log':log,'witnesses':bad,'additional_plane_equations':len(additions),'all_triggered_equations':len(discovered),'discovered':put_parts(api,folder,found)})
            equations0.update(additions);equations=serialize(equations0)
            result['outcome']='geometric contradiction for independent replay' if bad else ('continue' if additions else 'conditional closure fixed point')
            result['next_equations']=put_parts(api,folder,equations)
            prior=cur
        publish(api,folder/'result.json',encode(result))
        if result['outcome']!='continue':return

if __name__=='__main__':main()

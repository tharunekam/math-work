"""Run and verify a nonoverlapping finite range of specimen-323 marked planes."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen

BRANCH='research/math-fleet/w102'
REPO='tharunekam/math-work'
HERE=Path(__file__).resolve().parent
CORPUS=HERE.parent
ROOT=Path.cwd().resolve()
SCOPE='mo-460505-w102-bare-joint-hulls-original-marks-65-192'
FRONTIER='be5e5021da4034a7a167e0ed5b0e0e53bcedba41'
BASE_SHA='536aec28be464bd77061cbf4e8fb31d0e8bc7eec85d62cbbe9bb8c0f46d210c5'
# These were fully screened or proved equal by a displayed translation to a screened mark.
ANCHORS=set(range(1,193))

def request(path, data=None):
    assert path.is_relative_to(HERE/'results')
    relative=path.relative_to(ROOT).as_posix()
    url='https://api.github.com/repos/'+REPO+'/contents/'+quote(relative,safe='/')
    if data is None:url+='?ref='+quote(BRANCH,safe='')
    headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json','User-Agent':'W102-coordinate-check'}
    req=Request(url,data=None if data is None else json.dumps(data).encode(),headers=headers,method='GET' if data is None else 'PUT')
    with urlopen(req,timeout=45) as response:return json.load(response)

def remote(path):
    try:obj=request(path)
    except HTTPError as error:
        if error.code==404:return None
        raise
    assert obj['encoding']=='base64' and obj['type']=='file'
    return base64.b64decode(obj['content'])

def canonical(o):return (json.dumps(o,separators=(',',':'),sort_keys=True)+'\n').encode()
def digest(a):return hashlib.sha256(a).hexdigest()
def save(path,data):
    assert re.fullmatch(r'mark-[0-9]{4}\.json',path.name)
    for attempt in range(12):
        try:
            old=remote(path)
            if old is not None:
                assert old==data, 'conflicting scientific result';return
            request(path,{'branch':BRANCH,'content':base64.b64encode(data).decode(),'message':'mo-460505: verify original translated-hull geometry at '+path.name})
            if remote(path)==data:return
        except HTTPError as e:
            if e.code not in (409,422,429,500,502,503,504):raise
        except (TimeoutError,URLError):pass
        time.sleep(min(attempt+1,8))
    raise RuntimeError('scoped write not confirmed')

def main():
    assert os.environ['GITHUB_REPOSITORY']==REPO and os.environ['GITHUB_REF']=='refs/heads/'+BRANCH
    frame=Path(sys.argv[1]).resolve();lane=int(sys.argv[2]);tmp=Path(sys.argv[3]).resolve()
    assert frame.parent==HERE/'requests' and 0<=lane<4
    q=json.loads(frame.read_bytes()); assert q['scope']==SCOPE and q['frontier']==FRONTIER and q['base_sha256']==BASE_SHA
    assert q['ranges']==[[65,96],[97,128],[129,160],[161,192]]
    for filepath,blob in q['frozen_blobs'].items():
        f=(ROOT/filepath).resolve()
        assert f.is_relative_to(ROOT) and re.fullmatch('[a-f0-9]{40}',blob)
        assert subprocess.check_output(['git','hash-object','--',str(f)],text=True).strip()==blob
    seed=json.loads((CORPUS/'absolute-654441.json').read_bytes())
    assert len(seed['new_keys'])==436 and seed['bitmask_sha256']==BASE_SHA
    known=set(seed['new_keys']);tmp.mkdir(parents=True,exist_ok=True)
    lo,hi=q['ranges'][lane]
    for mark in range(lo,hi+1):
        path=HERE/'results'/f'mark-{mark:04d}.json'
        prior=remote(path)
        if prior is not None:
            data=json.loads(prior)
            assert data['scope']==SCOPE and data['science_base']==q['scientific_base'] and data['mark']==mark and data['frontier']==FRONTIER
            old_keys=data['proof']['one_sided_audit']['normalized_keys']+data['proof']['two_sided_audit']['normalized_keys']
            assert len(old_keys)==data['audited']['unique_keys'] and known.isdisjoint(old_keys);known.update(old_keys)
            continue
        resume=tmp/'resume.json';proof=tmp/f'mark-{mark:04d}.json'
        # A simultaneous expansion of marked pair (i,j) is owned by min(i,j)
        # among all newly reserved anchor marks; (33,i) is pre-screened.
        owners=sorted(x for x in ANCHORS if x<mark)
        resume.write_bytes(canonical({'previous_global_keys':sorted(known),'previous_pair_anchors':owners}))
        subprocess.run(['node',str(CORPUS/'translated-singletons.mjs'),'combined',str(mark),str(resume),str(proof)],check=True)
        output=subprocess.check_output([sys.executable,str(CORPUS/'replay-translated-singletons.py'),str(proof)],text=True)
        result=json.loads(proof.read_bytes());audit=json.loads(output)
        keys=result['one_sided_audit']['normalized_keys']+result['two_sided_audit']['normalized_keys']
        assert result['mark']==mark and result['previous_pair_anchors']==owners
        assert audit['unique_keys']==audit['verified_proofs']==len(keys)==len(set(keys)) and known.isdisjoint(keys)
        data={'scope':SCOPE,'frontier':FRONTIER,'science_base':q['scientific_base'],'mark':mark,'audited':audit,'proof':result}
        save(path,canonical(data));known.update(keys);print(mark,audit,flush=True)
if __name__=='__main__':main()

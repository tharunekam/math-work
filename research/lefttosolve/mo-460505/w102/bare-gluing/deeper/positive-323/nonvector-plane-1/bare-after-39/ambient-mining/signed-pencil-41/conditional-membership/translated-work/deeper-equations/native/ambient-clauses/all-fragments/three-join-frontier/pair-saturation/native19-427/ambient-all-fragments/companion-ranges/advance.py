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
SCOPE='mo-460505-w102-positive323-D112-1637-single-companion'
FRONTIER='2783a74cd881763d3d98d322d3c27928e0f55428'
LEDGER='87eeb3df3490dadedd89f609e6fa4f305490bac291370d27f876ab9c3e128594'
# These were fully screened or proved equal by a displayed translation to a screened mark.
ALREADY={0,20,33,35,63,226,327,341,527,578,689,1137,1242,1305,1362,1620,2290,2347,2608,2629,2782,3164,3332,3352,3386}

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
    assert re.fullmatch(r'(marks-[0-9]{4}-[0-9]{4}\.json)',path.name)
    for attempt in range(12):
        try:
            old=remote(path)
            if old is not None:
                assert old==data, 'conflicting scientific result';return
            request(path,{'branch':BRANCH,'content':base64.b64encode(data).decode(),'message':'mo-460505: preserve new, independently checked companion-coordinate range '+path.name})
            if remote(path)==data:return
        except HTTPError as e:
            if e.code not in (409,422,429,500,502,503,504):raise
        except (TimeoutError,URLError):pass
        time.sleep(min(attempt+1,8))
    raise RuntimeError('scoped write not confirmed')

def main():
    assert os.environ['GITHUB_REPOSITORY']==REPO and os.environ['GITHUB_REF']=='refs/heads/'+BRANCH
    frame=Path(sys.argv[1]).resolve();lane=int(sys.argv[2]);work=Path(sys.argv[3]).resolve()
    assert frame.parent==HERE/'requests'
    q=json.loads(frame.read_bytes())
    assert q['scope']==SCOPE and q['frontier']==FRONTIER and q['ledger_sha256']==LEDGER
    assert q['ranges']==[[1,32],[34,65],[66,97],[98,129]] and 0<=lane<len(q['ranges'])
    for name,h in q['frozen_blobs'].items():
        f=(ROOT/name).resolve()
        assert f.is_relative_to(ROOT) and re.fullmatch('[a-f0-9]{40}',h)
        assert subprocess.check_output(['git','hash-object','--',str(f)],text=True).strip()==h
    start,end=q['ranges'][lane];work.mkdir(parents=True,exist_ok=True)
    ledger=work/'verified-ledger.bin';retained=0
    for left in range(start,end+1,4):
        right=min(left+3,end);ids=[n for n in range(left,right+1) if n not in ALREADY]
        if not ids:continue
        target=HERE/'results'/f'marks-{left:04d}-{right:04d}.json'
        old=remote(target)
        if old is not None:
            record=json.loads(old)
            assert record['scope']==SCOPE and record['frontier']==FRONTIER and record['marks']==ids
            assert record['scientific_base']==q['scientific_base'] and record['proof']['marks']==ids
            continue
        if not ledger.exists():
            subprocess.run(['node',str(CORPUS/'translated-closure.mjs'),'four-shorts',str(work/'ledger-waves.json'),str(ledger)],check=True)
        assert digest(ledger.read_bytes())==LEDGER
        proof=work/f'new-{left}.json'
        subprocess.run(['node',str(CORPUS/'check-reserved-extensions.mjs'),str(proof),*map(str,ids)],check=True)
        checked=subprocess.check_output([sys.executable,str(CORPUS/'replay-second-family.py'),str(ledger),str(proof)],text=True)
        packet=json.loads(proof.read_bytes());stats=json.loads(checked)
        assert packet['marks']==ids and packet['prior']==FRONTIER and [p['marked_plane'] for p in packet['packets']]==ids
        assert stats['unique_new']==sum(p['new_rejections'] for p in packet['packets'])
        record={'scope':SCOPE,'frontier':FRONTIER,'scientific_base':q['scientific_base'],'marks':ids,'audited':stats,'proof':packet}
        save(target,canonical(record));retained+=1
        print(target.name,stats,flush=True)
    print('new durable checked ranges',retained,flush=True)

if __name__=='__main__':main()

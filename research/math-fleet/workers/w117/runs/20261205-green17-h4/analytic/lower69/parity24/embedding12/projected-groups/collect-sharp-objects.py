"""Recover the four successful ordinary objects from this exact GitHub run."""
from pathlib import Path
import hashlib
import io
import json
import os
import sys
import tarfile
import urllib.request
import zipfile

def fetch(url):
    req=urllib.request.Request(url,headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json','User-Agent':'Green17W117'})
    with urllib.request.urlopen(req,timeout=120) as r:return r.read()

def sha(x):return hashlib.sha256(x).hexdigest()

out=Path(sys.argv[1]);results=Path(sys.argv[2])
run=os.environ['GITHUB_RUN_ID'];commit=os.environ['GITHUB_SHA'];repo=os.environ['GITHUB_REPOSITORY']
base='https://api.github.com/repos/'+repo
entries=json.loads(fetch(base+'/actions/runs/'+run+'/artifacts?per_page=100'))['artifacts']
sources=json.loads((Path(__file__).parent/'sharp-interval-receipts.json').read_text())
receipts=[]
for src in sources:
    width=src['n'];name=f'green17-bare-threshold-{width}'
    matches=[v for v in entries if v['name']==name and not v['expired'] and v['workflow_run']['head_sha']==commit]
    assert len(matches)==1, name
    info=matches[0];raw=fetch(info['archive_download_url'])
    assert 'sha256:'+sha(raw)==info['digest'] and len(raw)==info['size_in_bytes']
    names=[prefix+str(width)+suffix for prefix in ('InputExternalWidth','ProofExternalWidth') for suffix in ('.lean','.olean')]
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        obj=z.read('threshold-objects.tar.xz');native=json.loads(z.read('native.json'))
        assert all(native[key]==value for key,value in src.items())
        checked=z.read(f'ProofExternalWidth{width}.log').decode()
        assert f"'Green17FirstZero.External.ExternalWidth{width}.checked' depends on axioms:" in checked
        assert 'sorryAx' not in checked and 'Lean.ofReduceBool' not in checked
        signed=dict(reversed(line.split()) for line in z.read('source-object-sha256.txt').decode().splitlines())
        with tarfile.open(fileobj=io.BytesIO(obj),mode='r:xz') as t:
            assert sorted(t.getnames())==sorted(names)
            for f in names:
                data=t.extractfile(f).read();assert sha(data)==signed[f];(out/f).write_bytes(data)
    receipts.append({'run':run,'head':commit,'artifact':info['id'],'zipSHA256':sha(raw),'native':native,'objects':{q:signed[q] for q in names},'axioms':checked})
(results/'four-original-outputs.json').write_text(json.dumps(receipts,indent=2)+'\n')

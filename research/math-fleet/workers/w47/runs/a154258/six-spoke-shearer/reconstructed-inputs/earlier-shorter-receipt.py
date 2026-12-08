from io import BytesIO
import json
from pathlib import Path
import subprocess
import zipfile

repo='tharunekam/math-work'
run=47957838016
expected='369b02db9bef5ebf9da3d38e0c13d4d6be04a42f'
path='proofs/oeis-a390799.R1.H1.lean'
head='46f59dbb153337570da9faf83f455fb20d9530e6'
def api(suffix):
    return subprocess.check_output(['gh','api',f'repos/{repo}/'+suffix],timeout=40)
def passed():
    info=json.loads(api(f'actions/runs/{run}'))
    if info['head_sha']!=expected or info['conclusion']!='success':
        return False
    artifacts=json.loads(api(f'actions/runs/{run}/artifacts'))['artifacts']
    for art in artifacts:
        if art['name']!='a390799-current-stock' or art['expired']:
            continue
        with zipfile.ZipFile(BytesIO(api(f"actions/artifacts/{art['id']}/zip"))) as archive:
            def read(name):
                hits=[p for p in archive.namelist() if p.rsplit('/',1)[-1]==name]
                if len(hits)!=1:
                    raise ValueError(name)
                return archive.read(hits[0]).decode()
            verdict=json.loads(read('verdict.json'))
            if read('head.txt').split()[0]!=head or read('exit.txt').strip()!='0':
                continue
            if verdict.get('ok') and verdict.get('verdict')=='accepted' and verdict.get('file')==path and verdict.get('target')=='OMA.R_oeis_a390799_R1.H1' and verdict.get('errors')==[]:
                Path('result/earlier-stock.json').write_text(json.dumps({'run':run,'artifact':art['id'],'head':head,'verdict':verdict},indent=2))
                return True
    return False
try:
    accepted=passed()
except (OSError,ValueError,KeyError,subprocess.SubprocessError,zipfile.BadZipFile):
    accepted=False
import os
with open(os.environ['GITHUB_OUTPUT'],'a') as out:
    print('accepted='+str(accepted).lower(),file=out)

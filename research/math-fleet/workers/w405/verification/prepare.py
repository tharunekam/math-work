"""Bind the W405 source and the canonical import closure before Lean runs."""
from hashlib import sha1, sha256
from pathlib import Path
import json, os, re, shutil, subprocess

folder = Path('evidence/research/math-fleet/workers/w405')
request = json.loads((folder/'verification/request.json').read_bytes())
result = Path('result')
result.mkdir(exist_ok=True)
canonical = Path('canonical')
formal = Path('formal')
target = os.environ['TARGET']
root = os.environ['CANONICAL']

def git(directory, *args):
    return subprocess.check_output(['git','-C',str(directory),*args],text=True).strip()

def blob(data):
    return sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

assert git(canonical,'rev-parse','HEAD') == root
assert git(formal,'rev-parse','HEAD') == os.environ['FORMAL']
assert git('evidence','rev-parse','HEAD') == os.environ['GITHUB_SHA']
assert json.loads((canonical/'data/catalog.json').read_bytes())['meta']['upstreamCommit'] == os.environ['FORMAL']
pins = json.loads((folder/'verification/ancestry.json').read_bytes())
for path, oid in pins.items():
    assert git(canonical,'rev-parse',root+':'+path) == blob((canonical/path).read_bytes()) == oid
kind=request['kind'];assert kind in {'helpers','official'}
assert request['sources'] and (kind!='official' or list(request['sources'])==['Solution'])
for module,digest in request['sources'].items():
    assert re.fullmatch('[A-Z][A-Za-z0-9]*',module) and re.fullmatch('[0-9a-f]{64}',digest)
    data=(folder/'lean'/(module+'.lean')).read_bytes();assert sha256(data).hexdigest()==digest
    (result/'sources').mkdir(exist_ok=True);(result/'sources'/(module+'.lean')).write_bytes(data)
    if kind=='official':
        assert not git(canonical,'ls-tree',root,'--','proofs/'+target+'.lean')
        path=canonical/'proofs'/(target+'.lean');path.parent.mkdir(exist_ok=True);path.write_bytes(data)
        assert git(canonical,'hash-object','-w','proofs/'+target+'.lean')==blob(data)
        git(canonical,'update-index','--add','--cacheinfo','100644,'+blob(data)+',proofs/'+target+'.lean')
        assert git(canonical,'diff','--cached','--name-only').splitlines()==['proofs/'+target+'.lean']
if kind=='helpers':
    library=formal/'OMAReductions';library.mkdir(exist_ok=True)
    for path in pins:
        shutil.copyfile(canonical/path,library/('R_'+Path(path).stem.replace('.','_')+'.lean'))
    config=formal/'lakefile.toml';old=config.read_text();assert 'name = "OMAReductions"' not in old
    config.write_text(old+'\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
(result/'inputs.json').write_text(json.dumps({'request':request,'canonical':root,'ancestry':pins,'worker':os.environ['GITHUB_SHA'],'formal':os.environ['FORMAL']},indent=2)+'\n')
with open(os.environ['GITHUB_OUTPUT'],'a') as output:print('kind='+kind,file=output)

"""Bind the private adjacent theorem and its canonical ancestors to Git."""
from pathlib import Path
import hashlib,json,os,re,subprocess

worker=Path('evidence/research/math-fleet/workers/w842/adjacent')
out=Path('result')
out.mkdir(exist_ok=True)
req=json.loads((worker/'verification/request.json').read_bytes())
formal=Path('formal')
def git(path,*args):
    return subprocess.check_output(['git','-C',str(path),*args],text=True).strip()
assert git('evidence','rev-parse','HEAD')==os.environ['GITHUB_SHA']
assert git('canonical','rev-parse','HEAD')==os.environ['CANONICAL']==req['canonical']
assert git(formal,'rev-parse','HEAD')==os.environ['FORMAL']
assert json.loads(Path('canonical/data/catalog.json').read_bytes())['meta']['upstreamCommit']==os.environ['FORMAL']
assert git('canonical','rev-parse','HEAD:tools')==req['tools_tree']
assert git('canonical','rev-parse','HEAD:data/catalog.json')==req['catalog']
config=formal/'lakefile.toml'
cfg=config.read_text()
for name in ('OMAStatements','OMAReductions'):
    assert 'name = "'+name+'"' not in cfg
    cfg+=f'\n[[lean_lib]]\nname = "{name}"\nglobs = ["{name}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n'
    (formal/name).mkdir(exist_ok=True)
config.write_text(cfg)
for name,sha in req['ancestors'].items():
    assert git('canonical','rev-parse','HEAD:'+name)==git('canonical','hash-object',name)==sha
    assert name.endswith('.lean')
    lib,abbr=('OMAStatements','S_') if name.startswith('statements/') else ('OMAReductions','R_')
    module=abbr+re.sub('[^a-zA-Z0-9]','_',Path(name).stem)+'.lean'
    (formal/lib/module).write_bytes((Path('canonical')/name).read_bytes())
src=(worker/'Adjacent.lean').read_bytes()
assert hashlib.sha256(src).hexdigest()==req['proof_sha256']
assert git('evidence','hash-object','research/math-fleet/workers/w842/adjacent/Adjacent.lean')==req['proof_git_blob']
assert src.count(b'import ')>=1
(formal/'EricksonAdjacentCandidate.lean').write_bytes(src)
(out/'input.json').write_text(json.dumps({'worker':os.environ['GITHUB_SHA'],**req},indent=2)+'\n')
(out/'Adjacent.lean').write_bytes(src)
audit=(worker/'verification/Audit.lean').read_bytes()
(formal/'Audit.lean').write_bytes(audit)
(out/'Audit.lean').write_bytes(audit)

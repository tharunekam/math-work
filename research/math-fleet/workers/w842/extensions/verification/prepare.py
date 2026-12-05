"""Bind the 21-palette extension research theorem and its canonical ancestors to Git."""
from pathlib import Path
import hashlib,json,os,re,subprocess

worker=Path('evidence/research/math-fleet/workers/w842/extensions')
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
modules=req['modules']
assert len({q['name'] for q in modules})==len(modules)
assert modules[-1]['name']=='ExtensionTargets'
(out/'sources').mkdir(exist_ok=True)
names={q['name'] for q in modules}
seen=set()
for q in modules:
    name=q['name']
    assert re.fullmatch(r'[A-Z][a-zA-Z0-9]*',name)
    assert q['origin'] in ('extensions','palettes432')
    path=worker.parent/q['origin']/(name+'.lean')
    src=path.read_bytes()
    assert hashlib.sha256(src).hexdigest()==q['sha256']
    assert git('evidence','hash-object',str(path.relative_to('evidence')))==q['blob']
    assert git('evidence','rev-parse','HEAD:'+str(path.relative_to('evidence')))==q['blob']
    imports=[line.split()[1] for line in src.decode().splitlines() if line.startswith('import ')]
    assert set(imports)<=names|{'Mathlib','Std','Init','OMAReductions.R_opg_exact_colorings_of_graphs_R2','OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1'}
    assert q['dependencies']==[im for im in imports if im in names]
    assert set(q['dependencies'])<=seen
    seen.add(name)
    (formal/path.name).write_bytes(src)
    (out/'sources'/path.name).write_bytes(src)
assert hashlib.sha256((worker/'verification/Audit.lean').read_bytes()).hexdigest()==req['audit_sha256']
for name in ('Audit.lean','check_modules.py'):
    (formal/name).write_bytes((worker/'verification'/name).read_bytes())
(out/'sources/Audit.lean').write_bytes((formal/'Audit.lean').read_bytes())
(formal/'check_modules.json').write_text(json.dumps(modules))
(out/'input.json').write_text(json.dumps({'worker':os.environ['GITHUB_SHA'],**req},indent=2)+'\n')

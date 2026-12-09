"""Authenticate the original W9061633 two-file stock ZIP and retain its decisions."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import re
import sys
import zipfile

archive=Path(sys.argv[1]); out=Path(sys.argv[2]); out.mkdir(exist_ok=True,parents=True)
expected_digest=sys.argv[3].removeprefix('sha256:')
assert hashlib.sha256(archive.read_bytes()).hexdigest()==expected_digest
with zipfile.ZipFile(archive) as z:
    paths=[p for p in z.namelist() if not p.endswith('/')]
    names={}
    for p in paths:
        relative=PurePosixPath(p)
        assert not relative.is_absolute() and '..' not in relative.parts
        data=z.read(p)
        leaf=relative.name
        assert leaf not in names
        names[leaf]=data
        (out/leaf).write_bytes(data)
members={p:{'bytes':len(v),'sha256':hashlib.sha256(v).hexdigest()} for p,v in sorted(names.items())}
def body(name):return names[name].decode('utf-8-sig',errors='strict').replace('\r\n','\n')
def src_hash(path):
    hits=[s.split()[0] for s in body('source-sha256.txt').splitlines() if s.split()[-1].removeprefix('*')==path]
    assert len(hits)==1 and len(hits[0])==64
    return hits[0]
stem='Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1'
targets={'reduction':'reductions/'+stem+'.lean','h1':'proofs/'+stem+'.H1.lean'}
expected={'reduction':'4ba24d7b62ebe1187827af578fdc9c3e1ab7c7c4','h1':'6fe143b2ab5eee28cb1262a7eedaea33fce98cf9'}
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in body('lean-version.txt')
assert body('commits.txt').splitlines()[0]=='a522ff42a4c551a5a84be3eccc67b3a73285dc6e'
assert body('commits.txt').splitlines()[2]=='a10daeebf24f6bd16e2782074de8bca7a4c3baa5'
assert {s.split('\t')[1] for s in body('changed-files.txt').splitlines()}==set(targets.values())
reports={}
for kind,path in targets.items():
    exitcode=int(body(kind+'-exit.txt'))
    command=body(kind+'-command.txt').strip()
    verdict=json.loads(body(kind+'-verdict.json'))
    assert path==verdict['file'] and path in command and 'tools/check.sh' in command
    log=verdict.get('log','')
    audited=None
    warnings=[line for line in log.splitlines() if re.search(r'(^|:\s*)warning:',line,re.I)]
    if verdict.get('verdict')=='accepted':
        assert not verdict['errors'] and verdict['ok'] and exitcode==0
        if kind=='h1':assert verdict['theorem']=='OMA.solution'
        theorem=re.escape("'"+verdict['theorem']+"'")
        match=re.search(theorem+r'\s+depends on axioms:\s*\[([^\]]*)\]',log,re.S)
        if match:audited=[a.strip() for a in match.group(1).split(',') if a.strip()]
        elif re.search(theorem+r'\s+does not depend on any axioms',log):audited=[]
        else:raise ValueError('The original positive verdict omitted its expected theorem axiom report')
        assert all(x in {'propext','Quot.sound','Classical.choice'} for x in audited)
    reports[kind]={'path':path,'git_blob':expected[kind],'source_sha256':src_hash(path),
        'verdict':verdict['verdict'],'exit':exitcode,'command':command,'errors':verdict.get('errors'),
        'warnings':warnings,'axioms':audited,
        'verdict_bytes_sha256':members[kind+'-verdict.json']['sha256']}
result={'run':48188881113,'job':147911151848,'upstream_base':'55f5d163be18107c4473a4d5dcba3cb6179c567a',
        'fork_head':'a522ff42a4c551a5a84be3eccc67b3a73285dc6e','sha256':expected_digest,
        'zip_bytes':archive.stat().st_size,'lean_version':body('lean-version.txt').strip(),
        'target':reports,'original_members':members}
(out/'verified-manifest.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ('run','job','sha256','zip_bytes','target')},indent=2))

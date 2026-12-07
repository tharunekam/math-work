from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, tempfile
here=Path(__file__).resolve().parent
items={}
for file in ['finite-ring-passage/receipt.json','uniform-row-recurrence/receipt.json']:
    for m in json.loads((here.parent/file).read_text())['modules']:
        if m['name'] in items:
            assert m['source_sha256']==items[m['name']]['source_sha256']
        items[m['name']]=m
new={'ConeSensitivity':2,'SingletonFirstWrap':5,'FiniteRingCriterion':3,'RightFrontCriterion':6,'RingSignedPrefix':4,'PhaseHalving':2,'AdjacentDelay':5}
for n in new:
    p=here/(n+'.lean')
    items[n]=dict(name=n,path='first-wrap/'+n+'.lean',source_sha256=hashlib.sha256(p.read_bytes()).hexdigest())
lean=shutil.which('lean')
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in subprocess.check_output([lean,'--version'],text=True)
with tempfile.TemporaryDirectory() as objects:
    env=dict(os.environ,LEAN_PATH=objects+os.pathsep+os.environ.get('LEAN_PATH',''))
    done=set()
    def build(n):
        if n in done: return
        m=items[n]; p=here.parent/m['path']
        assert hashlib.sha256(p.read_bytes()).hexdigest()==m['source_sha256']
        for dep in re.findall(r'^import ([A-Za-z0-9_.]+)',p.read_text(),re.M):
            if dep!='Init' and not dep.startswith('Init.'): build(dep)
        args=[lean,'-j1','-M550','-DElab.async=false','-DwarningAsError=true','-o',objects+'/'+n+'.olean',p.name]
        r=subprocess.run(args,cwd=p.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(json.dumps(dict(name=n,source_sha256=m['source_sha256'],argv=args,stdout=r.stdout,exit=r.returncode)),flush=True)
        if r.returncode: raise SystemExit(r.returncode)
        if 'stdout' in m: assert r.stdout==m['stdout']
        else:
            records=[line for line in r.stdout.splitlines() if line]
            assert len(records)==new[n]
            for line in records:
                assert not re.search(r'(?i)sorryAx|admit|warning:|error:',line)
                if 'does not depend on any axioms' not in line:
                    assert 'depends on axioms:' in line
                    assert set(re.search(r'\[(.*)\]',line).group(1).split(', ')) <= {'propext','Classical.choice','Quot.sound'}
        done.add(n)
    for root in new: build(root)

"""Read immutable worker states for the current authorized public branch registry."""
from __future__ import annotations
import json, re, subprocess, sys, time
from pathlib import Path

repo=Path('/tmp/w104-fleet-refresh.git')
out=Path(__file__).resolve().parent
if not repo.exists():
    subprocess.run(['git','init','--bare','--quiet',str(repo)],check=True)
    for args in [['remote','add','origin','https://github.com/tharunekam/math-work.git'],['config','remote.origin.promisor','true'],['config','remote.origin.partialclonefilter','tree:0']]:
        subprocess.run(['git','-C',str(repo),*args],check=True)
def git(args,input=None,limit=150,required=True):
    r=subprocess.run(['git','-C',str(repo),*args],input=input,text=True,capture_output=True,timeout=limit)
    if required and r.returncode:raise RuntimeError(str(args[:4])+' '+r.stderr[-500:])
    return r.stdout
def grab(ids):
    ids=sorted(set(s for s in ids if s))
    if not ids:return
    checks=git(['--no-lazy-fetch','cat-file','--batch-check=%(objectname) %(objecttype)'],'\n'.join(ids)+'\n')
    missing=[line.split()[0] for line in checks.splitlines() if line.endswith(' missing')]
    print('object pass',len(ids),'missing',len(missing),flush=True)
    if missing:
        git(['-c','fetch.negotiationAlgorithm=noop','fetch','--quiet','--no-write-fetch-head','--no-tags','--filter=tree:0','--stdin','origin'],'\n'.join(missing)+'\n')
def ls(sha):
    if not sha:return {}
    lines=git(['--no-lazy-fetch','ls-tree',sha]).splitlines()
    return {line.split('\t')[1]:line.split()[2] for line in lines}
def descend(nodes,keys):
    grab(nodes.values())
    return {w:ls(s).get(keys[w] if isinstance(keys,dict) else keys) for w,s in nodes.items()}

heads={}
for line in git(['ls-remote','origin','refs/heads/research/math-fleet/w*']).splitlines():
    sha,ref=line.split();branch=ref.rsplit('/',1)[-1]
    if re.fullmatch(r'w[0-9]+',branch):heads[branch]=sha
changed=json.loads((out/'CURRENT-FLEET-TIPS.json').read_text())['changed_tips']
heads={w:sha for w,sha in heads.items() if w in changed}
print('current changed worker tips in delta',len(heads),flush=True)
branches='\n'.join(f'+refs/heads/research/math-fleet/{w}:refs/audit/{w}' for w in heads)+'\n'
git(['-c','fetch.negotiationAlgorithm=noop','fetch','--quiet','--no-tags','--filter=tree:0','--depth=1','--stdin','origin'],branches)
heads={w:git(['rev-parse','refs/audit/'+w]).strip() for w in heads}
roots={w:git(['--no-lazy-fetch','cat-file','-p',s]).splitlines()[0].split()[1] for w,s in heads.items()}
r=descend(roots,'research');fleet=descend(r,'math-fleet');workers=descend(fleet,'workers');own=descend(workers,{w:w for w in heads});claims=descend(fleet,'claims')
grab(own.values())
own_entries={w:ls(s) for w,s in own.items()}
outrows={w:{'head':heads[w],'worker_dir':own.get(w),'state':None,'claim':None,'markers':{}} for w in heads}
claims_by=descend(claims,{w:w+'.json' for w in heads})
files={}
for w,entries in own_entries.items():
    if entries.get('STATE.json'):files[w,'state']=entries['STATE.json']
    if claims_by.get(w):files[w,'claim']=claims_by[w]
    for nm in ['READY_FOR_PUBLISH.json','READY_FOR_PUBLISH.md','VERIFIED_PRIORITY.json']:
        if entries.get(nm):files[w,nm]=entries[nm]
for sub in ['publication','delivery','submission']:
    levels={w:entries.get(sub) for w,entries in own_entries.items()}
    grab(levels.values())
    for w,tree in levels.items():
        for nm,sha in ls(tree).items():
            if nm in ('READY_FOR_PUBLISH.json','READY_FOR_PUBLISH.md','READY.json','READY.md'):
                files[w,sub+'/'+nm]=sha
grab(files.values())
for (w,nm),sha in files.items():
    text=git(['--no-lazy-fetch','cat-file','-p',sha])
    if nm in ('state','claim'):
        try:record=json.loads(text)
        except ValueError:record={}
        fields=['status','stage','worker','updated_at','timestamp','problem_id','problem','target','publication_status','disposition','upstream_pr','site_receipt','claim_status','expires_at','publication_allowed','upstream_status','official_verdict','remaining']
        outrows[w][nm]={k:record[k] for k in fields if k in record}
    else:
        outrows[w]['markers'][nm]=sha
file=out/'FLEET-DELTA-1300.json'
file.write_text(json.dumps(outrows,indent=2)+'\n')
print('states',sum(r['state'] is not None for r in outrows.values()),'claims',sum(r['claim'] is not None for r in outrows.values()),'workers with markers',sum(bool(r['markers']) for r in outrows.values()),flush=True)
print('explicit markers',[(w,list(r['markers'])) for w,r in outrows.items() if r['markers']],flush=True)

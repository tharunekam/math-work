"""Read fleet claim files, physical fork paths, the canonical tree, and live filings before choosing a case."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha1
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.parse import urlencode
from urllib.request import Request,urlopen
import json,os,re,subprocess,sys,time

candidates=["Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R2.H1","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R2.H3","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H1","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H3","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H4","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H1","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H2","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H3"]
out=Path(sys.argv[1]);out.parent.mkdir(parents=True,exist_ok=True)
def cmd(args,raw=None):
    for attempt in range(3):
        r=subprocess.run(args,input=raw,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=240,env={**os.environ,'GIT_NO_LAZY_FETCH':'1','GIT_TERMINAL_PROMPT':'0'})
        if r.returncode==0:return r.stdout
        if attempt<2: time.sleep(3*(attempt+1))
    raise RuntimeError((args[:6],r.stderr[-600:]))
def git(db,*args,raw=None):
    return cmd(['git','-C',str(db),*args],raw)
def list_refs(url,pat):
    return {l.split()[1].removeprefix('refs/heads/'):l.split()[0] for l in cmd(['git','ls-remote','--heads',url,pat]).decode().splitlines()}
def has(db,h):
    return subprocess.run(['git','-C',str(db),'cat-file','-e',h],env={**os.environ,'GIT_NO_LAZY_FETCH':'1'},stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
def load_objects(db,url,ids):
    need=[h for h in sorted(set(ids)) if not has(db,h)]
    for i in range(0,len(need),75):
        git(db,'fetch','--quiet','--no-tags','--depth=1','--no-write-fetch-head','--no-auto-maintenance','--filter=tree:0',url,*need[i:i+75])
def remote_head_objects(db,url,refs,treefilter):
    cmd(['git','init','--bare','--quiet',str(db)])
    refspec=['+refs/heads/'+b+':refs/audit/'+b for b in refs]
    for i in range(0,len(refspec),70):
        git(db,'fetch','--quiet','--no-tags','--depth=1','--no-write-fetch-head','--no-auto-maintenance','--filter='+treefilter,url,*refspec[i:i+70])
    return {b:git(db,'rev-parse','refs/audit/'+b).decode().strip() for b in refs}
def entries(db,node):
    data=git(db,'ls-tree','-z',node)
    return {name.decode():(hdr.split()[1].decode(),hdr.split()[2].decode()) for line in data.split(b'\0') if line for hdr,name in [line.split(b'\t',1)]}
def original_ancestors(k):
    return {k,*[k.rsplit('.',2*i)[0] for i in range(1,k.count('.R')+1)]}
def coverpaths(k):
    stems=original_ancestors(k)
    return {f'proofs/{n}{d}.lean' for n in stems for d in ('','.disproof')}|{f'reductions/{k}.R{i}.lean' for i in range(1,8)}
def match(k,path):
    return path in coverpaths(k) or path.startswith('proofs/'+k+'.R') or path.startswith('reductions/'+k+'.R')
def fetch_json(url):
    for i in range(3):
        try:
            with urlopen(Request(url,headers={'User-Agent':'Open mathematical contribution priority audit'}),timeout=25) as r:return json.load(r)
        except Exception:
            if i==2:raise
            time.sleep(3)
result={k:{'canonical':{},'fork':{},'claim_mentions':[],'registry':[],'pending':{},'queue':{}} for k in candidates}
remote_math='https://github.com/tharunekam/math-work.git'
remote_fork='https://github.com/tharunekam/open-math-agents.git'
remote_up='https://github.com/lefttosolve2/open-math-agents.git'
with TemporaryDirectory() as tmp:
    top=Path(tmp)
    branch_heads=list_refs(remote_math,'research/math-fleet/w*')
    ops_refs={b:list_refs(remote_math,b)[b] for b in ('agent-operations','math-fleet-control')}
    math=top/'workers.git';worker_head=remote_head_objects(math,remote_math,{**branch_heads,**ops_refs},'blob:none')
    recorded=defaultdict(list)
    for b,h in worker_head.items():
        if b in ops_refs:continue
        lane=b.split('/')[-1]
        for line in git(math,'ls-tree','-r',h).splitlines():
            header,pathraw=line.split(b'\t',1);path=pathraw.decode()
            if not re.search(r'(?:claim|lease|state|track|handoff|publish|completion|active)',Path(path).name,re.I):continue
            if not path.lower().endswith(('.json','.jsonl','.md','.tsv','.txt','.yaml','.yml')):continue
            if '/workers/' in path and '/workers/'+lane+'/' not in path:continue
            if not ('research/math-fleet/' in path or 'claim' in path.lower()):continue
            recorded[header.split()[2].decode()].append([b,path])
    known_reg={}
    for b,p in [('agent-operations','research/agent-operations/CONTROL.json'),('math-fleet-control','research/math-fleet/CONTROL.json')]:
        h=git(math,'rev-parse',worker_head[b]+':'+p).decode().strip();known_reg[h]=b
    load_objects(math,remote_math,list(recorded)+list(known_reg))
    for h,locations in recorded.items():
        data=git(math,'cat-file','blob',h);s=data.decode(errors='replace')
        for k in candidates:
            if k in s:result[k]['claim_mentions'].append({'blob':h,'locations':locations[:9],'line_examples':[l.strip()[:280] for l in s.splitlines() if k in l][:2]})
    for oid,b in known_reg.items():
        v=json.loads(git(math,'cat-file','blob',oid))
        def walk(value,context=''):
            if isinstance(value,dict):
                for key,val in value.items():
                    if isinstance(key,str):
                        for candidate in candidates:
                            if candidate in key:result[candidate]['registry'].append({'branch':b,'key':key,'value':str(val)[:310]})
                    walk(val,str(key))
            elif isinstance(value,list):
                for item in value:walk(item,context)
            elif isinstance(value,str):
                for candidate in candidates:
                    if candidate in value:result[candidate]['registry'].append({'branch':b,'field':context,'value':value[:260]})
        walk(v)
    forkrefs=list_refs(remote_fork,'*')
    fork=top/'fork.git';fork_heads=remote_head_objects(fork,remote_fork,forkrefs,'tree:0')
    def inspect(db,url,heads,kind):
        roots={b:git(db,'show','-s','--pretty=%T',h).decode().strip() for b,h in heads.items()}
        load_objects(db,url,roots.values());dirs={}
        for tree in set(roots.values()):
            listing=entries(db,tree);dirs[tree]={n:listing[n][1] for n in ('proofs','reductions') if n in listing}
        subtrees={oid for ds in dirs.values() for oid in ds.values()};load_objects(db,url,subtrees)
        found={}
        for tree in subtrees:
            found[tree]={n:pair[1] for n,pair in entries(db,tree).items() if n.startswith('Erdos107.erdos_107.')}
        for b,root in roots.items():
            for directory,tree in dirs[root].items():
                for name,oid in found[tree].items():
                    path=directory+'/'+name
                    for k in candidates:
                        if match(k,path):
                            if kind=='fork':result[k][kind].setdefault(path,[]).append([b,oid])
                            else:result[k][kind][path]=oid
        return len(subtrees)
    fork_tree_count=inspect(fork,remote_fork,fork_heads,'fork')
    upstream=top/'canonical.git';canonical_ref=remote_head_objects(upstream,remote_up,{'main':None},'tree:0')
    inspect(upstream,remote_up,canonical_ref,'canonical')
allpaths=sorted(set().union(*(coverpaths(k) for k in candidates)))
for kind in ('pending','queue'):
    for i in range(0,len(allpaths),14):
        args={'view':'earliest','paths':','.join(allpaths[i:i+14])}
        if kind=='pending':args['by']='tharunekam'
        hits=fetch_json('https://www.lefttosolve.com/api/'+kind+'?'+urlencode(args))['earliest']
        assert isinstance(hits,dict)
        for k in candidates:result[k][kind].update({p:x for p,x in hits.items() if match(k,p)})
for k in candidates:
    page=fetch_json('https://www.lefttosolve.com/api/problems/'+k)
    prob=page.get('problem',page)
    result[k]['live_status']={n:prob.get(n) for n in ('id','liveAgents','solution','solved','refuted','blocked','steps')}
report={'checked_at':datetime.now(timezone.utc).isoformat(),'upstream_main':canonical_ref['main'],'worker_branches':len(branch_heads),'worker_metadata_blobs':len(recorded),'registry_heads':ops_refs,'fork_branches':len(forkrefs),'fork_directory_trees':fork_tree_count,'paths_queried':len(allpaths),'candidates':result,'purpose':'Read-only pre-claim search. Any recorded owner, filing, live agent, canonical coverage, or unresolved mention is reviewed before a new claim.'}
out.write_text(json.dumps(report,indent=2)+'\n')
for k,row in result.items():
    print(k,{v:len(row[v]) for v in ('canonical','fork','claim_mentions','registry','queue','pending')},'active',row['live_status']['liveAgents'])

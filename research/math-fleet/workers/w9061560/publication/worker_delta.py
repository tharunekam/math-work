"""Cover the entire current fleet by checking changed trees against the original hash-bound claim index."""
from datetime import datetime,timezone
from pathlib import Path
import gzip,hashlib,json,re,subprocess
W=Path(__file__).resolve().parents[1];R=W.parent/'dec6-registry';S=R/'next-leaf-reads';out=W/'publication'
baseline=json.load(gzip.open(S/'worker-claim-object-bindings-0150.json.gz'))
snapshot=S/'workers-final262982.tsv'
current={ref:h for h,ref in (l.split()for l in snapshot.read_text().splitlines())}
old=dict(baseline['references']);moved={r:h for r,h in current.items()if h!=old.get(r)}
changed={r.split('/')[-1]for r in moved};unchanged={r.split('/')[-1]for r in current if r not in moved}
paths={h:[a for a in bind if a[0]in unchanged]for h,bind in baseline['objects'].items()}
paths={h:b for h,b in paths.items()if b}
headlines={r:title for r,title in baseline['headers']if r in current and r not in moved}
gitdir=W/'clearance-0143'/'worker-audit.git'
subprocess.run(['git','init','-q','--bare',str(gitdir)],check=True)
(gitdir/'objects/info/alternates').write_text(str(R/'math.git/objects')+'\n'+str(W/'local.git/objects')+'\n')
git=['git','--no-lazy-fetch','-C',str(gitdir)]
def command(args,**kw):return subprocess.check_output(git+args,**kw)
def missing(ids):
    if not ids:return []
    rows=command(['cat-file','--batch-check=%(objectname) %(objecttype)'],input=('\n'.join(ids)+'\n').encode()).decode().splitlines()
    return [r.split()[0]for r in rows if r.endswith(' missing')]
def fetch(ids,filter):
    if not ids:return
    command(['-c','pack.threads=1','fetch','-q','--no-tags','--no-auto-gc','--no-write-fetch-head','--depth=1','--filter='+filter,'--stdin','https://github.com/tharunekam/math-work.git'],input=('\n'.join(ids)+'\n').encode(),timeout=160)
fetch(missing(list(moved.values())),'blob:none')
for ref,h in moved.items():
    worker=ref.split('/')[-1]
    folder='research/math-fleet/workers/'+worker.split('-')[0]
    def tree():return command(['ls-tree','-r','-z',h,'--',folder])
    try: raw=tree()
    except subprocess.CalledProcessError:fetch([h],'blob:none');raw=tree()
    for line in raw.split(b'\0'):
        if not line:continue
        modepath,name=line.split(b'\t',1);oid=modepath.split()[2].decode();path=name.decode();leaf=path.rsplit('/',1)[-1].lower()
        if re.search('claim|status|state|handoff|checkpoint|submitted|active|manifest|current|ready|target|assignment|overview|readme',leaf) and re.search(r'\.(md|txt|json|jsonl)$',leaf):
            paths.setdefault(oid,[]).append([worker,path])
    raw_commit=command(['cat-file','commit',h])
    assert hashlib.sha1(b'commit '+str(len(raw_commit)).encode()+b'\0'+raw_commit).hexdigest()==h
    headlines[ref]=raw_commit.split(b'\n\n',1)[1].decode(errors='replace').splitlines()[0]
fetch(missing(list(paths)),'tree:0')
target=json.loads((W/'partition/verification.json').read_bytes())['problem'];ps=target.split('.')
ancestors={'.'.join(ps[:i])for i in range(2,len(ps)+1)if i==2 or ps[i-1].startswith('H')}
pattern=re.compile(rb'(?<![A-Za-z0-9_])Green14\.W_3_15(?:\.(?:R|H)\d+)*')
def matching(b):return sorted({v.decode()for v in pattern.findall(b)if v.decode()in ancestors or v.decode().startswith(target+'.')})
hits=[];size=0
proc=subprocess.Popen(git+['cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
try:
    for oid,contexts in paths.items():
        proc.stdin.write((oid+'\n').encode());proc.stdin.flush()
        h,ty,sz=proc.stdout.readline().split();data=proc.stdout.read(int(sz));assert proc.stdout.read(1)==b'\n' and h.decode()==oid and ty==b'blob'and hashlib.sha1(b'blob '+sz+b'\0'+data).hexdigest()==oid
        size+=len(data);ids=matching(data)
        if ids:hits.append({'blob':oid,'bindings':contexts,'matched_ids':ids})
finally:
    proc.stdin.close();assert proc.wait()==0
a={'at':datetime.now(timezone.utc).isoformat(),'roster':str(snapshot.name),'roster_sha256':hashlib.sha256(snapshot.read_bytes()).hexdigest(),'refs':len(current),'changed_since_0150':moved,'objects':len(paths),'bytes_rehashed':size,'occurrences':sum(map(len,paths.values())),'target':target,'matches':hits,'title_matches':[[r,matching(b.encode())]for r,b in headlines.items()if matching(b.encode())]}
p=out/'worker-p110-0246.json';p.write_text(json.dumps(a,indent=2)+'\n')
print(a['refs'],len(moved),a['objects'],a['bytes_rehashed'],sorted({w for j in hits for w,path in j['bindings']}),a['title_matches'],flush=True)

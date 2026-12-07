"""Project the same target against complete immutable fork directory and fleet tracker objects."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from functools import lru_cache
from pathlib import Path
import json, os, re, subprocess

here = Path(__file__).resolve().parent
db = here.parent/'priority.git'
target = json.loads((here.parent.parent/'live-receipts/47710918683-1-prime127-h4.json').read_bytes())['target']
ident = target.split('/')[1][:-5]
exact = re.compile(r'(?<![A-Za-z0-9_])'+re.escape(ident)+r'(?![A-Za-z0-9_]|\.(?:R\d|H\d|variants\b))',re.I)
tracker = re.compile(r'claim|status|assignment|control|handoff|state|tracker|publish.intent',re.I)
ending=('.md','.json','.jsonl','.yaml','.yml','.tsv','.txt')
def now():return datetime.now(timezone.utc).isoformat()
def refs(path):return {r:h for h,r in (l.split() for l in path.read_text().splitlines())}
def section(name,reflist):
  rr=refs(reflist); started=now()
  proc=subprocess.Popen(['git','--no-lazy-fetch','--git-dir='+str(db),'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
  def obj(h):
    proc.stdin.write(h.encode()+b'\n');proc.stdin.flush()
    header=proc.stdout.readline().split()
    if len(header)!=3:raise ValueError('Missing Git object '+h)
    raw=proc.stdout.read(int(header[2]));assert proc.stdout.read(1)==b'\n'
    return raw
  @lru_cache(None)
  def tree(h):
    raw=obj(h);pos=0;out=[]
    while pos<len(raw):
      sep=raw.index(b' ',pos);end=raw.index(b'\0',sep);out.append((raw[pos:sep]==b'40000',raw[sep+1:end].decode(errors='replace'),raw[end+1:end+21].hex()));pos=end+21
    return out
  @lru_cache(None)
  def root(h):return obj(h).split(b'\n',1)[0].split()[1].decode()
  targetfn=target.split('/')[1]
  dkeys={};selected={}; byref={}; scanned=set(); expected={}
  if name=='fork':
    for h in sorted(set(rr.values())):
      e={n:s for isdir,n,s in tree(root(h)) if isdir and n=='proofs'}
      if 'proofs' in e:
        t=e['proofs'];scanned.add(t)
        if t not in dkeys:
          raw=obj(t)
          marker=b' '+targetfn.encode()+b'\0'
          off=raw.find(marker)
          dkeys[t]=[] if off<0 else [raw[off+len(marker):off+len(marker)+20].hex()]
        if dkeys[t]:selected[h]=dkeys[t]
  else:
    @lru_cache(None)
    def research(h):
      out=[]
      for isdir,n,s in tree(h):
        if isdir:
          out.extend((n+'/'+path,blob,kind) for path,blob,kind in research(s))
        elif exact.search(n):out.append((n,s,'filename'))
        elif n.lower().endswith(ending) and tracker.search(n):out.append((n,s,'tracker'))
      return out
    coords={}
    for h in sorted(set(rr.values())):
      rt=root(h); entries=tree(rt);items=[]
      for isdir,n,s in entries:
        if isdir and n=='research':
          items.extend((n+'/'+p,blob,k) for p,blob,k in research(s))
        if isdir and n=='verification':
          for subdir,sub,child in tree(s):
            if subdir and sub=='oma-publication':items.extend((n+'/'+sub+'/'+p,v,k) for p,v,k in research(child))
        if not isdir and (n.lower()=='control.json' or (tracker.search(n) and n.lower().endswith(ending))):items.append((n,s,'tracker'))
      for v,blob,kind in items:
        if '/checks/kernel' in v or '/checks/root-screen-' in v:continue
        if kind=='filename':selected.setdefault(h,[]).append(v)
        else:coords.setdefault(blob,[]).append((h,v))
    scheduled=sorted(coords)
    test=subprocess.run(['git','--no-lazy-fetch','--git-dir='+str(db),'cat-file','--batch-check=%(objectname) %(objecttype)'],input=('\n'.join(scheduled)+'\n').encode(),check=True,capture_output=True)
    missing=[l.split()[0].decode() for l in test.stdout.splitlines() if l.endswith(b' missing')]
    remote='https://github.com/tharunekam/math-work.git'
    for i in range(0,len(missing),120):
      subprocess.run(['git','--git-dir='+str(db),'-c','gc.auto=0','fetch','--quiet','--no-tags','--no-write-fetch-head',remote,*missing[i:i+120]],check=True,timeout=180)
    for blob in scheduled:
      body=obj(blob).decode(errors='replace');scanned.add(blob)
      if m:=exact.search(body):byref[blob]={'locations':coords[blob],'context':body[max(m.start()-60,0):m.end()+120]}
  result={'started':started,'finished':now(),'target':target,'refs':rr,'distinct_heads':len(set(rr.values())),'distinct_proof_trees' if name=='fork' else 'distinct_tracker_blobs':len(scanned),'filename_hits_by_head':selected,'tracker_hits':byref,'scanned_object_ids':sorted(scanned)}
  path=here/(name+'-exact-coverage.json');path.write_text(json.dumps(result,separators=(',',':'))+'\n')
  print(name,len(rr),len(scanned),len(selected),len(byref),flush=True);proc.stdin.close();proc.wait()
if __name__=='__main__':
  import sys
  if sys.argv[1]=='fork':section('fork',here/'fork-refs.txt')
  else:section('workers',here/'workers-refs-native.txt')

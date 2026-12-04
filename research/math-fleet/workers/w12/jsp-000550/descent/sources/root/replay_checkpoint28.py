#!/usr/bin/env python3
"""Replay frozen continuation packets; manifest paths may be anchored at a parent."""
from pathlib import Path
from datetime import datetime,timezone
from replay_ratio2 import LANE,ENV,GP,sha
import sys,json,subprocess,time
ENV=dict(ENV, PYTHONPATH="/tmp/w06-stackscout/pyvendor", PYTHONINTMAXSTRDIGITS="0")
mode=sys.argv[1];baseinfo=json.loads((LANE/'root/checkpoint28-tasks.json').read_text())[mode]
base=LANE/baseinfo['cwd'];target=base/baseinfo['target'];cmd=[str(GP) if x=='@GP' else sys.executable if x=='@PYTHON' else x for x in baseinfo['command']]
def pinned():
 seen={};visited=set()
 def rec(p,b):
  p=p.resolve()
  if p in visited:return
  visited.add(p);seen[str(p.relative_to(LANE))]=sha(p)
  for ln in p.read_text().splitlines():
   h,n=ln.split(maxsplit=1);q=(b/n).resolve();assert q.is_relative_to(LANE) and sha(q)==h,(p,n)
   if q.name.endswith(('SHA256SUMS','.sha256')):
    fields=[ln.split(maxsplit=1) for ln in q.read_text().splitlines()]
    bases=[bb for bb in dict.fromkeys([q.parent,b,q.parent.parent,q.parent.parent.parent]) if bb.is_relative_to(LANE) and all((bb/fn).is_file() and sha(bb/fn)==hh for hh,fn in fields)]
    assert bases,('no matching path anchoring',q)
    rec(q,bases[0])
   else:seen[str(q.relative_to(LANE))]=h
 for file,anchor in baseinfo['manifests']:rec(LANE/file,LANE/anchor)
 for s in baseinfo.get('extra',[]):seen[s]=sha(LANE/s)
 return seen
h=pinned();st=datetime.now(timezone.utc).isoformat();t=time.monotonic();r=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=1800)
d=LANE/'root/checkpoint28-replay';d.mkdir(exist_ok=True)
for n,b in [('stdout',r.stdout),('stderr',r.stderr)]:(d/(mode+'.'+n)).write_bytes(b)
assert r.returncode==0 and not r.stderr,(r.returncode,r.stderr[:670])
assert r.stdout==target.read_bytes() and pinned()==h
v=dict(mode=mode,command=cmd,cwd=str(base.relative_to(LANE)),started=st,seconds=time.monotonic()-t,source_sha256=h,stdout_sha256=sha(d/(mode+'.stdout')),stderr_empty=True,returncode=0,gp_sha256=sha(GP) if str(GP) in cmd else None,original_solved=False)
(d/(mode+'.receipt.json')).write_text(json.dumps(v,indent=2)+'\n');print(mode,v['seconds'])

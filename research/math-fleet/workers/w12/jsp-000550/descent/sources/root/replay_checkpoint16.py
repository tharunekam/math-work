#!/usr/bin/env python3
"""Re-run exact outputs from distinct claimed arithmetic subtasks."""
from replay_ratio2 import LANE,GP,ENV,sha
from pathlib import Path
from datetime import datetime,timezone
import subprocess,sys,time,json
mode=sys.argv[1]; sb=LANE/'search2/ratio2-steinberg-arithmetic'; ob=LANE/'c/ratio6/ct-conics/oriented'
tasks={'s-principals':(sb,[sys.executable,'verify.py'],'verified.json'),'s-norms':(sb,[str(GP),'-fq','-s','410M','norms.gp'],'norms.txt'),'s-orbits':(sb,[sys.executable,'orbits.py'],'orbits.json'),'s-analytic':(sb,[sys.executable,'analytic.py'],'analytic.json'),'s-split':(sb,[str(GP),'-fq','-s','410M','split.gp'],'split.jsonl'),'s-prime-data':(sb,[str(GP),'-fq','-s','410M','prime_data.gp'],'prime_data.jsonl'),'dyadic':(ob,[str(GP),'-fq','-s','405M','legendre.gp','dyadic/verify.gp'],'dyadic/receipt.txt')}
ib=sb/'ideal-descent'
for m,n,target0 in [('s-valuation','valuations.gp','valuation_rows.jsonl'),('s-orbit-label','orbit_labels.gp','orbit_labels.jsonl'),('s-graph','verify_graph.py','verified_graph.json')]:
 tasks[m]=(ib,([sys.executable,n] if n.endswith('.py') else [str(GP),'-fq','-s','128M',n]),target0)
rb=LANE/'general/ratio2/matching-points/rulings'
tasks['two-rulings']=(rb,[sys.executable,'verify_ruling.py','--gp',str(GP)],'ruling_replay.json')
base,cmd,target=tasks[mode]
def checked():
 seen={}
 def visit(m,baseoverride=None):
  if str(m.relative_to(LANE)) in seen:return
  seen[str(m.relative_to(LANE))]=sha(m)
  for ln in m.read_text().splitlines():
   h,n=ln.split(maxsplit=1);p=((baseoverride or m.parent)/n).resolve();assert p.is_relative_to(LANE) and sha(p)==h,(m,n)
   if p.name.endswith(('SHA256SUMS','.sha256')):visit(p)
   else:seen[str(p.relative_to(LANE))]=h
 if base==sb:visit(sb/'STEINBERG_RELATIONS_SHA256SUMS')
 elif base==ib:visit(ib/'DESCENT_SHA256SUMS');visit(sb/'STEINBERG_RELATIONS_SHA256SUMS')
 elif base==rb:
  visit(rb/'RULING_SHA256SUMS');visit(rb.parent/'INTEGRAL_QUARTICS_SHA256SUMS');visit(rb.parent/'SMALL_MODELS_SHA256SUMS')
  for p in [rb.parents[1]/'classes.gp',rb.parents[1]/'pair.gp',rb.parents[1]/'field36-work/halves.txt']:seen[str(p.relative_to(LANE))]=sha(p)
 else:visit(ob/'dyadic/DYADIC_SHA256SUMS',ob)
 return seen
h=checked();tm=datetime.now(timezone.utc).isoformat();t=time.monotonic()
r=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=1200)
out=LANE/'root/checkpoint16-replay';out.mkdir(exist_ok=True)
for n,b in [('stdout',r.stdout),('stderr',r.stderr)]: (out/(mode+'.'+n)).write_bytes(b)
assert r.returncode==0 and not r.stderr,(r.returncode,r.stderr[:700]);assert r.stdout==(base/target).read_bytes(),mode
assert checked()==h
v=dict(mode=mode,command=cmd,cwd=str(base.relative_to(LANE)),started=tm,seconds=time.monotonic()-t,source_sha256=h,stdout_sha256=sha(out/(mode+'.stdout')),stderr_empty=True,returncode=0,gp_sha256=sha(GP) if cmd[0]==str(GP) else None,original_solved=False)
(out/(mode+'.receipt.json')).write_text(json.dumps(v,indent=2)+'\n');print(mode,v['seconds'])

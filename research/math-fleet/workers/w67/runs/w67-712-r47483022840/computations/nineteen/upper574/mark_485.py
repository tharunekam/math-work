"""Normalize the marked 18→17 deletions of the complete 485-edge gluing roster."""
import argparse,gzip,hashlib,itertools,json,time
from pathlib import Path
from marked19 import tuples,pack,relabel
p=argparse.ArgumentParser()
p.add_argument("--from-glue",type=Path,required=True)
p.add_argument("--out",type=Path,default=Path("marked-485.jsonl.gz"))
p.add_argument("--roster",type=Path,default=Path("order18-485.json"))
args=p.parse_args()
parents={};done=set()
with gzip.open(args.from_glue,"rt") as fin:
 for line in fin:
  i,kind,rec=json.loads(line)
  if kind=="done":
   assert i not in done;done.add(i)
  if kind=="positive":
   mask=int(rec[0],16)
   assert mask.bit_count()==485
   parents[mask]=i
assert done==set(range(11119))
rows=sorted(parents)
args.roster.write_text(json.dumps([format(p,"x") for p in rows],separators=(",",":"))+"\n")
print(json.dumps({"parents":len(rows),"sorted_roster_sha256":hashlib.sha256(args.roster.read_bytes()).hexdigest()}),flush=True)
start=time.monotonic();seen=0
with args.out.open("wb") as dest,gzip.GzipFile(fileobj=dest,mode="wb",mtime=0) as gz:
 for row,base in enumerate(rows):
  edges=[t for j,t in enumerate(tuples(18,3)) if base>>j&1]
  for u in range(18):
   core=[tuple(v-(v>u) for v in t) for t in edges if u not in t]
   if not 395<=len(core)<=405:continue
   key,pi=relabel(17,core)
   link=pack(17,2,([pi[v-(v>u)] for v in t if v!=u] for t in edges if u in t))
   assert key.bit_count()+link.bit_count()==485
   gz.write((json.dumps([format(key,"x"),row,u,format(link,"x"),pi],separators=(",",":"))+"\n").encode())
   seen+=1
  if row%100==0:print(json.dumps({"through":row,"eligible_markings":seen,"seconds":round(time.monotonic()-start,2)}),flush=True)
print(json.dumps({"parents":len(rows),"eligible_markings":seen,"marked_sha256":hashlib.sha256(args.out.read_bytes()).hexdigest()}),flush=True)

"""Materialize the canonical four-case implication with all four exact proof bodies."""
import argparse
import hashlib
import time
import urllib.request
import json
import re
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent.parent
BASE='c0ed9200316ba1e5d59b4ce03192a1894ddf8a02'
PARENT='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1'
MODULE='OMA.R_'+PARENT.replace('.','_')
ANCESTOR=MODULE.removesuffix('_H1_R1')
args=argparse.ArgumentParser(description=__doc__)
args.add_argument('--from-remote',action='store_true',help='read immutable GitHub source paths instead of the local research workspace')
args.add_argument('--out-dir',type=Path,default=HERE)
opts=args.parse_args()
opts.out_dir.mkdir(parents=True,exist_ok=True)
UP='lefttosolve2/open-math-agents'
WORK='tharunekam/math-work'
locations={
 '6ee7e934cee53abdc36a93a639a413d5b4a1d15b':(UP,BASE,'reductions/'+PARENT.removesuffix('.H1.R1')+'.lean'),
 '74967d26e32a29e4d27f9740ee49e2b831827184':(UP,BASE,'reductions/'+PARENT+'.lean'),
}
case_work=[(867,'b1ae0dea256f654a7258aebc9c5134100572a779','proofs'),(874,'a88d967e91acff70640ff0501e5ba18cafbf6219','proofs'),(875,'1b97a415c46afb573d07794ad42009c043cdd85f','proofs'),(870,'659b5e9d24f63260ca882449d9ebd4e4d7a4645f','certificate/proofs')]
source_blobs=['24b1bfb22ae3af6477cc011007cffa2c5ac03429','6674c8aee27b0a9c9e9ec54b75d38c6aa31ff3b6','190c7e52101271ec1ff15f4e9aa55e2f92e9cf3f','06cd5d7ca774aca34962f06f7da8930c77329716']
for i,(w,commit,folder) in enumerate(case_work,start=1):
 locations[source_blobs[i-1]]=(WORK,commit,f'research/math-fleet/workers/w{w}/{folder}/{PARENT}.H{i}.lean')
def digest(raw):return hashlib.sha256(raw).hexdigest()
def read(path,blob,role):
 repo,commit,rel=locations[blob]
 if opts.from_remote:
  url=f'https://raw.githubusercontent.com/{repo}/{commit}/{rel}'
  for attempt in range(3):
   try:
    with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'Erdos107 pinned composition replay'}),timeout=45) as response:
     raw=response.read()
    break
   except OSError:
    if attempt==2:raise
    time.sleep(2**attempt)
 else:
  raw=path.read_bytes()
 assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\x00'+raw).hexdigest()==blob,(role,path)
 return raw.decode(),dict(role=role,repo=repo,commit=commit,path=rel,git_blob=blob,sha256=digest(raw),bytes=len(raw))
def split_imports(s):
 imports=re.match(r'(?:import [^\n]+\n)+\n',s)
 assert imports
 return s[imports.end():]
def cut(s,start,end):
 return s[s.index(start):s.index(end,s.index(start))]
def expose(s,case):
 assert s.count('theorem OMA.solution :')==1
 return s.replace('theorem OMA.solution :',f'theorem OMA.Integration.case{case} :')
rows=[]
top,record=read(HERE/'grandparent.lean','6ee7e934cee53abdc36a93a639a413d5b4a1d15b','parent target and reflection lemmas');rows.append(record)
one=top.index('def H1 : Prop :=')
h1=top[one:top.index('/--',one)].strip()
lemmas=cut(top,'lemma packet_rev ','theorem main :').rstrip()
parent,record=read(ROOT/'solve867/check/Parent.lean','74967d26e32a29e4d27f9740ee49e2b831827184','registered four-way reduction');rows.append(record)
parts=['import Mathlib',f'namespace {ANCESTOR}\n\n{h1}\n\n{lemmas}\n\nend {ANCESTOR}',split_imports(parent).rstrip()]
sources=[]
for i,w in enumerate((867,874,875,870),start=1):
 path=HERE/'h4.lean' if i==4 else ROOT/f'solve{w}/bridge/{PARENT}.H{i}.lean'
 s,record=read(path,source_blobs[i-1],f'case H{i}, w{w}');rows.append(record);sources.append(split_imports(s))
shared=[cut(s,'namespace W93Sem','end W93Rup')+'end W93Rup' for s in sources[:3]]
assert len(set(shared))==1
parts.append(shared[0])
for case,src in enumerate(sources,start=1):
 if case==1:
  proof=src.split(shared[0],1)[1].lstrip()
  casebody,sig=proof.split('theorem OMA.solution :',1)
  sig=expose('theorem OMA.solution :'+sig,1).replace(':= W93Bridge.eightAnchors',':= OMA.IntegrationCaseH1.W93Bridge.eightAnchors')
  parts.append('namespace OMA.IntegrationCaseH1\n\n'+casebody.strip()+'\n\nend OMA.IntegrationCaseH1\n\n'+sig.rstrip())
 elif case in (2,3):
  assert src.count(shared[0])==1
  parts.append(expose(src.replace(shared[0],''),case).rstrip())
 else:
  parts.append(expose(src,4).rstrip())
parts.append(f'theorem OMA.Integration.parentSolution : {ANCESTOR}.H1 :=\n  {MODULE}.main\n    OMA.Integration.case1 OMA.Integration.case2\n    OMA.Integration.case3 OMA.Integration.case4\n\n#print axioms OMA.Integration.parentSolution')
out='\n\n'.join(parts)+'\n'
assert len(re.findall(r'^import ',out,re.M))==1 and len(re.findall(r'^theorem OMA.Integration.case[1-4] :',out,re.M))==4
assert not re.search(r'(?m)^\s*(?:axiom |sorry\b|admit\b)|\bnative_decide\b',out)
assert not re.search(r'\b(?:sorry|admit)\b',out)
assert digest(out.encode())=='9b918ed39b3bc6b857b0c5dfa7768b51d2501e11fddf322f19eed15cbc60e7da'
dest=opts.out_dir/'integration.lean';dest.write_text(out)
audit=dict(upstream_base=BASE,target=f'{ANCESTOR}.H1',theorem='OMA.Integration.parentSolution',sources=rows,common_block=dict(start='namespace W93Sem',end='end W93Rup',sources=['H1','H2','H3'],sha256=digest(shared[0].encode()),bytes=len(shared[0].encode())),transformations=['Use a single import Mathlib for the standalone project.','Copy only the exact canonical ancestor H1 definition and four used reflection lemmas in their original namespace.','Include the entire registered H1-H4 reduction following its import declarations, including its original main proof.','Deduplicate the first three byte-identical global W40/W93 preambles. All encoded certificate arrays, checks, private helper proofs and target statements are unchanged.','Place H1 case-specific namespaces under OMA.IntegrationCaseH1 and update its outgoing qualified name. Keep W874, W875, W870 case-specific namespaces.','Rename each exported OMA.solution to OMA.Integration.caseN, then apply the original reduction main to the four proofs.'],bytes=len(out.encode()),sha256=digest(out.encode()))
(opts.out_dir/'provenance.json').write_text(json.dumps(audit,indent=2)+'\n')
print(audit['target'],audit['bytes'],audit['sha256'],flush=True)

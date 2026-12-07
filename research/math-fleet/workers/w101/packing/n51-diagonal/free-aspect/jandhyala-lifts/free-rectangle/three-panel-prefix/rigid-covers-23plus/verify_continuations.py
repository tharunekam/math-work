"""Verify complementary root intervals against an independent first-boundary count."""
import collections,json,re,sys
from pathlib import Path
from hashlib import sha256
p=Path(__file__).resolve().parent
base,continuation=sys.argv[1:3];pat=re.compile(r'^(\d+) (\d+) ([\w-]+) roots=(\d+) last=(-?\d+) interrupted=(-?\d+) profiles=(\d+) geometry=(\d+) cache=(\d+)$')
initial=(p/(base+'.log')).read_text().splitlines()
rows=[s.split() for s in (p/(base+'.in')).read_text().splitlines()]
extension=(p/(continuation+'.log')).read_text().splitlines();updated={}
extra=roots=finished=0;open_ends=[]
for line in extension:
 m=pat.fullmatch(line);assert m,line[:250]
 idx=int(m[1]);old=pat.fullmatch(initial[idx]);assert old and old[3]=='partial' and idx not in updated
 i,w,n,*fields=rows[idx];side=int(w);assert idx==int(i)
 pieces=sorted([(min(int(fields[i+1]),int(fields[i+2])),max(int(fields[i+1]),int(fields[i+2])),int(fields[i],16)) for i in range(0,len(fields),3)],key=lambda v:(-v[0],-v[1],v[2]))
 ways=[1]+[0]*side
 for i,(u,v,_) in enumerate(pieces):
  new=ways.copy()
  for wd in ((u,) if i==0 or u==v else (u,v)):
   for k in range(wd,side+1):new[k]+=ways[k-wd]
  ways=new
 begin=int(old[6]);end=int(m[5])+1
 assert 0<=begin<=end<=ways[-1] and int(old[5])+1==begin and int(m[7])==0 and int(m[8])==0
 if m[3]=='range-exhausted':assert end==ways[-1];finished+=1
 else:assert m[3]=='partial' and end==int(m[6]);open_ends.append([idx,end,ways[-1]])
 roots+=end-begin;extra+=int(m[2]);updated[idx]=True
prior=collections.Counter(pat.fullmatch(l)[3] for l in initial)
res={'inputs':base,'initial_cases':len(initial),'originally_exhausted':prior['exhausted'],'resumed':len(extension),'newly_exhausted':finished,'now_exhausted':prior['exhausted']+finished,'remaining_cases':len(initial)-prior['exhausted']-finished,'additional_1d_states':extra,'additional_disjoint_complete_boundary_roots':roots,'interrupted_resumed_cases':open_ends,'input_sha256':sha256((p/(base+'.in')).read_bytes()).hexdigest(),'initial_stdout_sha256':sha256((p/(base+'.log')).read_bytes()).hexdigest(),'extension_stdout_sha256':sha256((p/(continuation+'.log')).read_bytes()).hexdigest(),'controls':'Each finished final root equals an independent oriented subset dynamic program for the complete bottom row. Each continuation begins at the original interrupted root. The first and second intervals jointly cover every legal bottom row in each exhausted case.'}
(p/(continuation+'-receipt.json')).write_text(json.dumps(res,indent=2)+'\n');print(json.dumps(res)[:700])

"""Emit compact Lean coefficient and orientation records for all completed static-order cases."""
import argparse,csv,hashlib,json
from collections import defaultdict
from itertools import combinations
from pathlib import Path

def main():
 p=argparse.ArgumentParser()
 for key in ['ordinary','assignments','costs','out']:p.add_argument(key,type=Path)
 a=p.parse_args();a.out.mkdir(exist_ok=True)
 words=a.ordinary.read_text().splitlines();data=defaultdict(list)
 for line in a.assignments.read_text().splitlines():
  ix,*rows=map(int,line.split());data[ix].append(rows)
 costs={int(q['index']):q for q in csv.DictReader(a.costs.read_text().splitlines(),delimiter='\t') if q['complete']=='1'}
 nums=sorted(costs)
 def ls(it):return '['+','.join(map(str,it))+']'
 baseline='FleetHelpers.DirectedCensusData'
 modules=[];tot=0
 for page,at in enumerate(range(0,len(nums),12)):
  take=nums[at:at+12]
  name='DirectedCensusPage'+str(page).zfill(2)
  ns='FleetHelpers.'+name
  text=f'import {baseline}\n\nnamespace {ns}\nopen FleetHelpers.DirectedCensusData\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\n'
  for ix in take:
   q=costs[ix];order=list(map(int,q['order'].split(',')));word=words[ix]
   H={t for t,b in zip(combinations(range(13),3),word,strict=True) if b=='1'}
   links=[[sum(1<<k for k in range(13) if tuple(sorted((i,j,k))) in H) for j in range(13)]for i in range(13)]
   legal=[]
   for i in range(13):
    ds=[0]
    for j in range(13):
     if j!=i:ds.extend([m|1<<j for m in ds if not links[i][j]&m])
    legal.append(ds)
   F=lambda m:m.bit_count()*(m.bit_count()-1)//2
   cap=[max(map(F,b)) for b in legal];slack=sum(cap)-97
   assert slack==int(q['slack']) and int(q['found'])==len(data[ix])
   choices=[[s for s in b if c<=F(s)+slack]for c,b in zip(cap,legal)]
   records=[[r[i] for i in order]for r in data[ix]];tot+=len(records)
   text+=f'\ndef c{ix} : Case :=\n  ⟨{ix},{ls(order)},\n   '+ls(ls(row) for row in links)+',\n   '+ls(cap)+','+str(slack)+',\n   '+ls(ls(b) for b in choices)+',\n   '+ls(ls(b) for b in records)+'⟩\n'
   text+=f'theorem c{ix}_valid : c{ix}.Full := by decide +kernel\n'
  text+='\ndef cases : List Case := '+ls('c'+str(i) for i in take)+'\n'
  text+='theorem all_valid (s : Case) (h : s∈cases) : s.Full := by\n  simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at h\n  rcases h with '+(' | '.join('rfl' for i in take))+' <;> first\n'
  text+=''.join(f'  | exact c{i}_valid\n' for i in take)
  text+=f'\nend {ns}\n'
  f=a.out/(name+'.lean');f.write_text(text)
  modules.append({'module':ns,'git_blob':blob(f),'exports':[ns+'.all_valid']})
 out={'ordinary':str(a.ordinary),'ordinary_sha256':hashlib.sha256(a.ordinary.read_bytes()).hexdigest(),
      'classes':len(nums),'assignments':tot,'search_nodes':sum(int(costs[i]['nodes']) for i in nums),
      'max_search_nodes':max(int(costs[i]['nodes']) for i in nums),'indices':nums,'pages':modules}
 (a.out/'cohort.json').write_text(json.dumps(out,indent=2)+'\n')
def blob(f):
 data=f.read_bytes();return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
if __name__=='__main__':main()

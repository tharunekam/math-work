"""Construct all 36 native tables while avoiding the anchored signed clauses."""
import argparse,base64,hashlib,json,struct,zlib,itertools
from collections import defaultdict
from pathlib import Path
N=2187
small=[[sum(((a//j+b//j)%3)*j for j in (1,3,9,27)) for b in range(81)]for a in range(81)]
def add(a,b):return small[a%81][b%81]+81*small[a//81][b//81]
neg=[add(x,x) for x in range(N)]
def rep(d):return min(d,neg[d])
def family(d,t):return min(d,rep(add(d,t)),rep(add(neg[d],t)))*N+t
def main():
 p=argparse.ArgumentParser();p.add_argument("work",type=Path);p.add_argument("value",type=int);p.add_argument("out",type=Path);p.add_argument("--budget",type=int,default=10000);p.add_argument("--learned",type=Path);p.add_argument("--resume",type=Path);p.add_argument("--effects",type=Path,required=True);a=p.parse_args();w=a.work;t=a.value
 full=(w/f"projected-plane-{t}.bin").read_bytes();bank=(w/"native.bin").read_bytes()
 assert hashlib.sha256(bank).hexdigest()=="1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5"
 physical=[]
 for start in range(0,25011,5000):
  packed=json.loads((w/f'physical-{start:05d}-{min(start+5000,25011):05d}.json').read_text())
  bb=zlib.decompress(base64.b64decode(packed['zlib_base64'],validate=True));assert hashlib.sha256(bb).hexdigest()==packed['raw_sha256']
  for u,v,*_ in struct.iter_unpack('<3I12H',bb):physical.append((u,v))
 carrier=json.loads((w/'carrier-28955.json').read_text());rr=zlib.decompress(base64.b64decode(carrier['binary_zlib_base64'],validate=True))
 assert hashlib.sha256(rr).hexdigest()=='e964edbabc5792a5e409cd24b632e691d1300da589ee85300a9b26e05511b8b2'
 old=json.loads((w/'frozen-9314.json').read_text());other=[q[:2] for q in json.loads(rr)]
 more=json.loads(a.learned.read_text()) if a.learned and a.learned.exists() else []
 clauses=set(tuple(sorted(set(q))) for q in itertools.chain(old,other,physical,more))
 links=defaultdict(list)
 for q in clauses:
  for f in q:links[f].append(q)
 def conflict(chosen,extra):
  whole=chosen|extra
  return any(all(z in whole for z in q) for f in extra for q in links[f])
 given={int(d):int(v) for d,v in (l.split() for l in (w/'native-initial.txt').read_text().splitlines())}
 for d in (41,rep(add(41,t)),rep(add(neg[41],t))):assert given.setdefault(d,t)==t
 import mmap
 from functools import lru_cache
 effects_file=a.effects.open('rb');effects_raw=mmap.mmap(effects_file.fileno(),0,access=mmap.ACCESS_READ)
 locations={};last=None
 for j,(f,c,v) in enumerate(struct.iter_unpack('<III',effects_raw)):
  if f!=last:
   if last is not None:locations[last]=(begin,12*j)
   begin=12*j;last=f
 if last is not None:locations[last]=(begin,len(effects_raw))
 @lru_cache(maxsize=1500)
 def effect_for(f):
  bounds=locations.get(f)
  if bounds is None:return frozenset(),frozenset()
  inside=set();outside=set()
  for _,c,v in struct.iter_unpack('<III',effects_raw[bounds[0]:bounds[1]]):
   if v&1:inside.add(c)
   if v&2:outside.add(c)
  return frozenset(inside),frozenset(outside)
 def advance(classes,families):
  old_in,old_out=classes;added_in=set();added_out=set()
  for f in families:
   pos,neg=effect_for(f)
   if not(pos.isdisjoint(old_out) and neg.isdisjoint(old_in) and pos.isdisjoint(added_out)
          and neg.isdisjoint(added_in) and pos.isdisjoint(neg)):return None
   added_in.update(pos);added_out.update(neg)
  return old_in|added_in,old_out|added_out
 fixed=frozenset(family(d,s) for d,s in given.items())
 assert not conflict(frozenset(),fixed)
 poss=[[] for _ in range(36)]
 row_lookup={}
 for sup,idx,*v in struct.iter_unpack('<BH'+'HH'*13,bank):
  table=list(zip(v[::2],v[1::2]));cells=[d*N+s for d,s in table]
  if any(d in given and given[d]!=s for d,s in table) or any(full[k//8]>>(k%8)&1 for k in cells):continue
  extra=frozenset(family(d,s) for d,s in table)-fixed
  if conflict(fixed,extra):continue
  m=sum(1<<d for d,s in table);h=sum(1<<d for d,s in table if s==0)
  poss[sup].append((idx,m,h,extra));row_lookup[sup,idx]=table
 order=sorted(range(36),key=lambda i:(len(poss[i]),i))
 effect_hash=hashlib.sha256(effects_raw).hexdigest()
 clause_hash=hashlib.sha256(json.dumps(sorted(clauses),separators=(',',':')).encode()).hexdigest()
 fingerprint=[t,effect_hash,clause_hash,hashlib.sha256(full).hexdigest(),hashlib.sha256(bank).hexdigest()]
 initial=advance((set(),set()),fixed)
 assert initial is not None
 def extend(node,entry):
  signed,geometries,classes=node;row,m,h,extra=entry
  for q,z in geometries:
   common=m&q
   if common and (common&(common-1) or not common&h&z):return None
  if conflict(signed,extra):return None
  new_classes=advance(classes,extra-signed)
  if new_classes is None:return None
  return (signed|extra,geometries+[(m,h)],new_classes)
 stack=[(fixed,[],initial)];positions=[];cursors=[0];nodes=0;trials=0;best_path=[]
 if a.resume:
  old=json.loads(a.resume.read_text());assert old['status']=='bounded-open'
  checkpoint=old['continuation'];assert checkpoint['input_fingerprint']==fingerprint
  cursors=checkpoint['cursors'];positions=checkpoint['selected_indices']
  assert len(cursors)==len(positions)+1 and 0<=len(positions)<36
  for d,index in enumerate(positions):
   choices=poss[order[d]];assert 0<=index<len(choices) and cursors[d]==index+1
   child=extend(stack[-1],choices[index]);assert child is not None;stack.append(child)
  assert 0<=cursors[-1]<=len(poss[order[len(positions)]])
  nodes=old['search_nodes'];trials=old['row_trials'];best_path=old['deepest_native_rows']
 starting_nodes=nodes;result=None
 while stack:
  depth=len(positions)
  if depth==36:
   result=[(order[d],poss[order[d]][i][0]) for d,i in enumerate(positions)];break
  if nodes-starting_nodes>=a.budget:break
  choices=poss[order[depth]];cursor=cursors[-1]
  if cursor==len(choices):
   stack.pop();cursors.pop()
   if positions:positions.pop()
   continue
  cursors[-1]+=1;trials+=1
  child=extend(stack[-1],choices[cursor])
  if child is None:continue
  nodes+=1;stack.append(child);positions.append(cursor);cursors.append(0)
  if len(positions)>len(best_path):best_path=[(order[d],poss[order[d]][i][0]) for d,i in enumerate(positions)]
 status='clause-compatible-native-selection' if result else 'bounded-open' if stack else 'finite-necessary-domain-exhausted'
 checkpoint={'input_fingerprint':fingerprint,'selected_indices':positions,'cursors':cursors} if status=='bounded-open' else None
 best=len(best_path)
 union=dict(given)
 if result:
  geom=[]
  for s,i in result:
   table=row_lookup[s,i]
   for d,v in table:assert union.setdefault(d,v)==v
   dirs={d for d,v in table};short={d for d,v in table if v==0}
   for earlier_dirs,short2 in geom:
    x=dirs&earlier_dirs;assert len(x)<=1 and x<=(short&short2)
   geom.append((dirs,short))
  unit={family(d,v) for d,v in union.items()}
  assert not any(all(k in unit for k in clause) for clause in clauses)
  final_effects=advance((set(),set()),unit)
  assert final_effects is not None
 obj={'specimen':323,'assumption':[41,t],'status':status,'distinct_ambient_signed_clauses_checked':len(clauses),'earlier_raw':len(old),'carrier_pairs':len(other),'physical_two_join_pairs':len(physical),'extra_learned':len(more),'search_nodes':nodes,'row_trials':trials,'deepest_native_support_count':best,'physical_effects_sha256':hashlib.sha256(effects_raw).hexdigest(),'physical_effect_tuples':len(effects_raw)//12,'positive_classes_from_assignment':len(final_effects[0]) if result else None,'negative_classes_from_assignment':len(final_effects[1]) if result else None,'deepest_native_rows':best_path,'continuation':checkpoint,'source_native_bank_sha256':hashlib.sha256(bank).hexdigest(),'conditional_mask_sha256':hashlib.sha256(full).hexdigest(),'available_native_rows_per_support':[len(g) for g in poss],'native_rows':sorted(result or []),'total_assigned_ambient_directions':len(union) if result else None}
 a.out.write_text(json.dumps(obj,separators=(',',':'))+'\n');print(status,nodes,trials,best,len(clauses),obj['total_assigned_ambient_directions'],flush=True)
if __name__=='__main__':main()

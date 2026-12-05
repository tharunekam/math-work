"""Verify the immutable first point census of mandatory plane 1 and export valid consequences in original coordinates."""
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
from pathlib import Path
import argparse,sys
from base64 import b64decode
import zlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent
sp=spec_from_file_location('audit',H/'verify-implication-steps.py');a=module_from_spec(sp);sp.loader.exec_module(a)
g=a.g;add,sub,need=g.add,g.sub,g.check
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--p1',type=Path,required=True);p.add_argument('--output',type=Path,required=True);args=p.parse_args()
 doc=a.parent_record(args.p1);corpus=a.load('direct-census.json');facts=a.load('bare-unconditional-merged-planes.json')
 F=g.checked_rows(corpus,facts,a.load('nonvector-fragments.json'));D=g.relations.geometry(corpus['sample_record'])
 base=facts['facts'][1]['unconditionally_coplanar_points'];outside=set(doc['initial_excluded'])
 need(outside==set(a.load('merged-plane-1-outside.json')['excluded_points']),'changed original negative premises')
 ns=set(a.load('nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058}
 masks={}
 for f in ['nonvector-forbidden-sums','bose-forbidden-sums','pencil-forbidden-sums','symmetric-forbidden-sums']:
  j=a.load(f+'.json');m=zlib.decompress(b64decode(j['bitmask_zlib_base64']));need(sha256(m).hexdigest()==j['bitmask_sha256'],'damaged mask');masks[j['bitmask_sha256']]=m
 def nonlinear(T,reason):
  kind,d,t=reason;ds={min(sub(x,y),sub(y,x)) for x,y in combinations(T,2)}
  if d not in ds or t!=add(T[0],add(T[1],T[2])):return False
  if kind=='prescribed':return d in D and D[d]!=t
  if kind=='nonshort':return t==0 and d in ns
  k=d*2187+t;return kind in masks and bool(masks[kind][k//8]&(1<<(k%8)))
 rejected=[];arcs=[];trials=[]
 for row in doc['replay_all']:
  x=row['point'];trials.append(x);points=base+[x];S=set(points);terminal=None
  def put(z):
   nonlocal terminal
   if z in S:return
   S.add(z);points.append(z)
   if z in outside:terminal={'type':'known-outside','point':z}
   elif len(S)>=28:terminal={'type':'oversized'}
  for op,*fields in row['actions']:
   need(not terminal,'continued after conflict')
   if op=='join':
    u,v,z=fields;need(u!=v and {u,v}<=S and z not in S and D[sub(u,v)]==add(u,add(v,z)),'bad conditional join');put(z)
   elif op=='glue':
    idx,o,T,reason=fields;Y=[add(z,o) for z in F[idx][1]]
    need(set(T)<=S.intersection(Y) and len(T)==len(set(T)) and (len(T)==4 or len(T)==3 and nonlinear(T,reason)),'bad conditional gluing')
    for z in Y:
     put(z)
     if terminal:break
   else:raise ValueError('unexpected instruction')
  need(terminal==row['terminal'] and points==row['points'],'proof mismatch')
  if terminal:rejected.append(x)
  else:arcs.extend((x,z) for z in points if z not in base and z!=x)
 need(trials==sorted(set(range(2187))-set(base)-outside) and rejected==doc['new_excluded'],'incomplete P1 replay')
 with args.output.open('w') as file:
  file.write(f'{len(rejected)} {len(arcs)}\n');file.write(' '.join(map(str,rejected))+'\n')
  for x,z in arcs:file.write(f'{x} {z}\n')
 print('Verified',len(trials),'physical P1 trials,',len(rejected),'rejections and',len(arcs),'nontrivial implications.')
if __name__=='__main__':main()

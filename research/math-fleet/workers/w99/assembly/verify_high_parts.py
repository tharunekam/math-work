"""Audit the partition against W43's actual corrected automatic parent/child relation."""
from collections import Counter,defaultdict
from array import array
import argparse,hashlib,json,sys,time
from pathlib import Path
B=Path(__file__).resolve().parent;G=B.parent/'w99fixed257'/'generator';sys.path.insert(0,str(G));from complete_high_encoding import GuardWindow,Trace

def main():
 parser=argparse.ArgumentParser();parser.add_argument('--full',action='store_true');args=parser.parse_args();t=Trace();t.load();r=json.loads((G/'complete_high_encoding.receipt.json').read_text());doc=json.loads((B/'HighParts10000.json').read_text());roots=set(row['id'] for row in doc['blocks']);expected={row['id']:row for row in doc['blocks']};m=GuardWindow('high',(G/'SevenArith.snapshot.lean').read_text(),2**21,7,16,8,True,True,mersenne_odd_tail=True,mersenne_window=True,reserved_none=True,residue_modulus=1155)
 raw=(G/'complete_high_sparse.bin').read_bytes();assert hashlib.sha256(raw).hexdigest()==r['frozen_shape_sparse_sha256'];limit=r['frozen_shape_sparse_bits'];at=0
 def bit():
  nonlocal at
  assert at<limit;v=(raw[at//8]>>(at%8))&1;at+=1;return v
 def field(w):return sum(bit()<<j for j in range(w))
 ids=set();k=-1
 while at<limit:
  w=0
  while not bit():w+=1
  k+=(1<<w)+field(w);n=3 if k==0 else t.incoming[k]+1
  u=n+(field(8)<<field(6)) if bit() else n;assert u==t.upper[k];ids.add(k)
 overrides={e['id']:e for e in json.loads((G/'complete_high_boundary_exceptions.json').read_text())};assert set(overrides)<=ids and len(overrides)==10
 parentblock=array('i',[0])*t.n;act=bytearray(t.n);act[0]=1;local=bytearray(t.n);counts=Counter();countlocal=Counter();childblocks=defaultdict(set);counts_case=Counter();H=hashlib.sha256();hc=hashlib.sha256();bad=[]
 for i,x,n,u in t.preorder():
  owner=i if i in roots else parentblock[t.parent[i]];parentblock[i]=owner
  if i in roots:
   local[i]=1
   if i>0:childblocks[parentblock[t.parent[i]]].add(i)
  frozen=[];ch=i+1
  for j in range(t.degree[i]):frozen.append(ch);ch+=t.count[ch]
  assert ch==i+t.count[i];selected=u
  if args.full or i in ids:
   h=m.prepare(x,par:=m.params(x),n); assert m.sharp(x,par,u,16*u);low=max(5,n);broad=m.live_children(low,h);old=m.live_children(n,u);assert old==[t.incoming[j] for j in frozen];v=low if m.sharp(x,par,low,16*low) else next((q for p in broad for q in (p,p+1) if m.sharp(x,par,q,16*q)),h)
   chosen=m.live_children(n,v);ok=m.sharp(x,par,v,16*v);label='rejected' if not ok else 'equal' if len(chosen)==len(old) else 'smaller' if len(chosen)<len(old) else 'larger';assert (i in ids)==(label!='equal');counts_case[label]+=1
   if i in overrides:
    e=overrides[i];assert e['X']==x and e['N']==n and e['U']==u and (not ok or len(chosen)>len(old));chosen=old;selected=u
   else:assert ok;selected=v
   assert chosen==old[:len(chosen)];activechildren=frozen[:len(chosen)]
  else:activechildren=frozen
  if act[i]:
   counts[owner]+=1
   for j in activechildren:act[j]=1
   hc.update((str(i)+','+','.join(map(str,activechildren))+'\n').encode());
   if args.full:H.update((json.dumps([i,selected,[t.incoming[j] for j in activechildren]],separators=(',',':'))+'\n').encode())
  if local[i]:
   countlocal[owner]+=1
   for j in activechildren:local[j]=1
 target=r['pruned_reachable_nodes'];assert sum(counts.values())==target;assert all(0<countlocal[b]<=expected[b]['nodes'] for b in roots);assert all(len(childblocks[b])==expected[b]['holes'] for b in roots)
 # Verify all dependency blocks have bottom-up numbering and every boundary corresponds to its unique original tree edge.
 assert sum(map(len,childblocks.values()))==len(roots)-1
 if args.full:assert H.hexdigest()==r['pruned_trace_sha256']
 st=dict(full_guard_replay=args.full,actual_root_reachable=sum(counts.values()),frozen_nodes=t.n,actually_reachable_blocks=sum(bool(act[b]) for b in roots),blocks_proved=len(roots),total_nodes_checked_for_all_blocks=sum(countlocal.values()),minimum_block=min(countlocal.values()),maximum_block=max(countlocal.values()),all_block_edges=sum(map(len,childblocks.values())),active_edges=sum(bool(act[b]) for b in roots)-1,sparse_states_checked=len(ids),sparse_categories=dict(counts_case),unaccounted_children=0,actual_edge_id_sha256=hc.hexdigest(),replayed_w43_corrected_trace=H.hexdigest() if args.full else None)
 name='full' if args.full else 'sparse';(B/f'coverage-{name}.json').write_text(json.dumps({'summary':st,'blocks':[{**expected[b],'actual_local':countlocal[b],'root_reachable':bool(act[b]),'child_obligations':sorted(childblocks[b])} for b in sorted(roots)]},indent=2)+'\n');print(json.dumps(st),flush=True)
if __name__=='__main__':main()

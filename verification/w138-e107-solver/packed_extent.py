"""Measure all actual LRAT batches using one width-four slot for each original dense literal."""
from sweep_orders import batches
from pathlib import Path
from collections import Counter
import time,json,hashlib
rows,B,V,traces=batches()
res=[]
for stride,block in [(4,4),(1,8),(8,4)]:
 caps=Counter();events=visits=pages=bytes_hex=distinct=covered=0;max_state=max_event=max_rows=maxbytes=max_events_chunk=0
 begin=time.monotonic()
 for offset in range(0,len(traces),stride):
  a=B+offset;n=min(stride,len(traces)-offset);full=(1<<n)-1;ss=traces[offset:offset+n];target=rows[a:a+n]
  s=bad=0
  for k,c in enumerate(target):
   for v in c:s|=1<<(stride*v+k)
  seed=s
  seen=set(j for t in ss for j in t)|set(range(a,a+n));distinct+=len(seen);max_rows=max(max_rows,len(seen))
  cap=max(map(len,ss));events_i=cut=0;check_bytes=len(hex(seed))
  for step in range(cap):
   for t in ss:
    if step>=len(t):continue
    j=t[step];visits+=1;gate=full<<max(0,j+1-a);c=rows[j];z=s;prev=bad;parts=[(s>>(stride*v))&((1<<stride)-1) for v in c]
    allbit=gate
    for h in parts:allbit&=h
    bad|=allbit
    for pos,v in enumerate(c):
     bits=gate
     for ix,w in enumerate(parts):
      if ix!=pos:bits&=w
     s|=(bits&((1<<stride)-1))<<(stride*(v^1))
    if (z,prev)!=(s,bad):
     cut+=1;events_i+=1
     if cut==block or bad&full==full:
      pages+=1;check_bytes+=len(hex(s));max_events_chunk=max(max_events_chunk,cut);cut=0
    if bad&full==full:break
   if bad&full==full:break
  assert bad&full==full and s.bit_length()<=stride*V and bad==full and cut==0
  assert all(j<a+n for j in seen)
  max_state=max(max_state,s.bit_length());covered+=n;events+=events_i;max_event=max(max_event,events_i);bytes_hex+=check_bytes;maxbytes=max(maxbytes,check_bytes);caps[n]+=1
 res.append(dict(stride=stride,checkpoint_events=block,closed=covered,batches=sum(caps.values()),batches_by_width=dict(caps),literal_positions=V,first=B,after_last=B+len(traces),initial_and_checkpoint_hex_bytes=bytes_hex,max_hex_bytes_one_batch=maxbytes,
 source_rows_counted_per_batch=distinct,maximum_sparse_rows_one_batch=max_rows,events=events,before_effect_filter_visits=visits,checkpoints=pages,max_actual_events_one_batch=max_event,maximum_payload_bits=max_state,proven_payload_bit_bound=stride*V,observed_bad_bits_are_exactly_live_targets=True,seconds=round(time.monotonic()-begin,2)))
 print(res[-1],flush=True)
 Path('PACKED_FULL_STATS.json').write_text(json.dumps(res,indent=2)+'\n')

assert [(d['events'],d['maximum_payload_bits'],d['initial_and_checkpoint_hex_bytes']) for d in res] == [(249922,5336,85579637),(280608,1334,15116453),(232725,10672,157156034)]

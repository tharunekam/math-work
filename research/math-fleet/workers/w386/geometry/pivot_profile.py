"""Measure how predictable each ordered resolution pivot is from its incoming clause."""
from pathlib import Path
from collections import Counter,defaultdict
import gzip, struct,sys,json,math
Q=Path(__file__).resolve().parent;N=Q.parent/'native';sys.path.insert(0,str(N))
from reason_codec import trace
def main(mode):
 rows,n,ng,orig=trace(mode);raw=gzip.decompress((N/(mode+'-topo-order.bin.gz')).read_bytes());view=memoryview(raw);at=0;hist=defaultdict(Counter);events=[];lengths=[]
 while at<len(raw):
  m=int.from_bytes(view[at:at+2],'little');at+=2;h=struct.unpack_from('<'+'H'*m,view,at);at+=2*m;cl=set(rows[h[-1]]);ev=[]
  for j in reversed(h[:-1]):
   p=[x for x in rows[j] if x^1 in cl];assert len(p)==1;p=p[0];hist[j][p]+=1;ev.append((j,p));cl=(cl|set(rows[j]))-{p,p^1}
  assert cl==set(rows[n+len(events)]);events.append(ev);lengths.append(len(h))
 freq=Counter();miss=Counter();choices={};total=0
 for j,c in hist.items():
  p,cnt=c.most_common(1)[0];choices[j]=p;freq[len(rows[j])]+=c.total();miss[len(rows[j])]+=c.total()-cnt;total+=c.total()
 def ent(c):return sum(v*math.log2(c.total()/v) for v in c.values())
 globalc=Counter();idx=Counter();changes=0;perrow=[];st={}
 for ev in events:
  bad=[]
  for k,(j,p) in enumerate(ev):
   idx[sorted(rows[j]).index(p)]+=1;globalc[p]+=1
   if p!=choices[j]:bad.append((k,p));changes+=1
  perrow.append(len(bad))
 rec=dict(mode=mode,total=total,parents=len(hist),mean_bits_with_known_parent_model=round(sum(ent(c) for c in hist.values())/total,3),exceptions=changes,most_common_rank=idx.most_common(12),matched_per_ar=sorted((i,freq[i],miss[i]) for i in freq)[:16],max_arity=max(map(len,rows)),learned_visits=sum(c.total() for j,c in hist.items() if j>=n),narrow_rows=sum(len(e)<=8 for e in events))
 print(rec,flush=True);(Q/(mode+'-pivot-profile.json')).write_text(json.dumps(rec,indent=2)+'\n')
if __name__=='__main__':main(sys.argv[1])


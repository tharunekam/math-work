"""Render and round-trip bounded-depth XOR compression of H2 learned masks and compact prior-row indices."""
from collections import Counter,defaultdict
from pathlib import Path
from hashlib import sha256
import gzip,json,sys,time
from h2_yes5 import Q
from render_endpoints import N
from render import table
from memo_cut import rice
tag='mask-geom';q=Q/(tag+'-tables');core=json.loads((Q/(tag+'-core.json')).read_text());rr=[];orig=[];learn_ids=core['learned_ids'];inv={s:i for i,s in enumerate(learn_ids)}
for l in gzip.open(Q/(tag+'-core.lrat.gz'),'rt'):
 a=list(map(int,l.split()));z=a.index(0);rr.append({2*(abs(x)-1)+int(x>0) for x in a[1:z]});orig.append([inv[x] for x in a[z+1:-1] if x>35750])
f=Counter(x for c in rr for x in c);order=sorted(f,key=lambda x:(-f[x],x));rank={x:i for i,x in enumerate(order)};ranks=[{rank[x] for x in c} for c in rr]
def word(r):
 if not r:return 16
 return min(((rice(r,k)<<4)|k for k in range(2,8)),key=int.bit_length)
def variable(w):
 k=max(0,(w.bit_length()-1)//3);return (w<<(k+1)) | ((1<<k)-1)
def candidate(depthmax):
 posts=defaultdict(list);levels=[];dec=[];encoded=[];sums=[]
 for i,c in enumerate(ranks):
  primary=word(sorted(c))<<1;best=(primary.bit_length(),primary,-1);hits=Counter()
  for k in sorted(c,key=lambda t:-t)[:6]:
   for j in posts[k][-100:]:hits[j]+=1
  proposed=[j for j,count in hits.most_common(8) if count>=2]+list(range(max(0,i-8),i))+orig[i]
  for j in set(proposed):
   if levels[j]>=depthmax:continue
   diff=c^ranks[j]
   if len(diff)>=len(c):continue
   zig=variable(i-1-j);bits=zig.bit_length()
   # prefix encodes the number of 3-bit digits and the distance itself
   dist=i-1-j;digits=max(1,(dist.bit_length()+2)//3)
   hdr=(1<<(digits-1))-1 | (dist<<digits)
   v=(word(sorted(diff))<<(4*digits+1)) | (hdr<<1) | 1
   if v.bit_length()<best[0]:best=(v.bit_length(),v,j)
  bits,v,j=best;levels.append(levels[j]+1 if j>=0 else 0);encoded.append(v)
  if levels[-1]<depthmax:
   for k in c:posts[k].append(i)
  if v%2:
   w=v>>1;digits=(w^(w+1)).bit_length();dist=(w>>digits)&((1<<(3*digits))-1);base=i-dist-1;assert base==j;w>>=4*digits;c0=set(dec[base])
  else:w=v>>1;c0=set()
  k=w%16;w>>=4;last=0
  while w>1:
   a=(w^(w+1)).bit_length()-1;w>>=a+1;last+=a*(1<<k)+(w&((1<<k)-1));c0.symmetric_difference_update([last]);w>>=k
  assert c0==c;dec.append(c0)
 out=table('delta',encoded);(q/f'Delta{depthmax}.lean.part').write_text(out);print('delta',depthmax,len(out),Counter(levels),flush=True)
def human_prior():
 # Sequential bit stream for each page. In-row clauses keep their original order.
 opts=[]
 for page in [8,16,32]:
  for variant in ['raw','gamma','rice4','rice6','rice8','rice10','mixed']:
   wds=[];headers=[]
   for st in range(0,len(orig),page):
    lens=[];words=[]
    for i in range(st,min(st+page,len(orig))):
     raw=orig[i];bits=0;v=0
     for ref in raw:
      d=i-1-ref
      def varint(x,k):return ((1<<(x>>k))-1) | ((x&((1<<k)-1))<<((x>>k)+1)),(x>>k)+1+k
      if variant=='raw':token,size=ref,14
      elif variant=='gamma':
       n=d+1;k=n.bit_length()-1;token=(1<<k)-1 | ((n^(1<<k))<<(k+1));size=2*k+1
      elif variant.startswith('rice'):
       k=int(variant[4:]);z,s=varint(d,k);token,size=(z<<1 | 1,s+1) if s<14 else (ref<<1,15)
      else:
       k=(d+1).bit_length()-1;token,size=(((1<<k)-1 | (((d+1)^(1<<k))<<(k+1)))<<1|1,2*k+2) if 2*k+1<14 else (ref<<1,15)
      v|=token<<bits;bits+=size
     lens.append(bits);words.append(v)
    off=0;full=0;idx=0;stride=max(1,sum(lens).bit_length())
    for a,b in zip(lens,words):idx|=off<<(stride*len([])) if False else 0;full|=b<<off;off+=a
    off=0
    for j,a in enumerate(lens):idx|=off<<(stride*j);off+=a
    idx|=off<<(stride*len(lens));wds.append(full);headers.append((idx<<4)|stride)
   t=table('priorBits',wds)+table('priorIndex',headers);opts.append((len(t),variant,page,t))
 n,variant,page,t=min(opts,key=lambda a:a[0]);(q/'PriorDense.lean.part').write_text(t);print('prior',n,variant,page,flush=True)
if __name__=='__main__':
 if 'prior' in sys.argv:human_prior()
 for a in sys.argv[1:]:
  if a.isdigit():candidate(int(a))


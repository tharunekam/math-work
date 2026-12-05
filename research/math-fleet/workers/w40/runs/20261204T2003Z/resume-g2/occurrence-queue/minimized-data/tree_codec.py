"""Compress signed parse trees with fixed-width canonical subtree references and a prefix code for pivots."""
from pathlib import Path
from collections import Counter
import heapq,json,sys
def prepare(rows):
 nodes=[None];intern={};count=Counter();freq=Counter();roots=[]
 def read(it):
  p=next(it)
  if p==0:return 0
  a=read(it);b=read(it);t=(p,a,b)
  if t not in intern:intern[t]=len(nodes);nodes.append(t)
  j=intern[t];count[j]+=1;freq[p]+=1;return j
 for row in rows:roots.append(read(iter(row)))
 return nodes,count,freq,roots
def codes(freq):
 nodes=[];hp=[]
 for p,n in sorted(freq.items()):
  nodes.append(p);hp.append((n,len(nodes)-1))
 heapq.heapify(hp)
 while len(hp)>1:
  x,a=heapq.heappop(hp);y,b=heapq.heappop(hp);nodes.append((a,b));heapq.heappush(hp,(x+y,len(nodes)-1))
 code={}
 def walk(i,v,w):
  n=nodes[i]
  if isinstance(n,int):code[n]=(v,w)
  else:walk(n[0],v,w+1);walk(n[1],v|(1<<w),w+1)
 walk(hp[0][1],0,0)
 return code,nodes
def treecodec(trees,w):
 nodes,count,pf,roots=prepare(trees);pc,hn=codes(pf)
 sizes=[1];shape=[0]
 for p,a,b in nodes[1:]:sizes.append(sizes[a]+sizes[b]+2+pc[p][1]);shape.append(1+shape[a]+shape[b])
 n=1<<w
 # Recalculate true benefit after each batch; ancestors need not pay a symbol already replaced.
 used=set()
 for _ in range(8):
  actual=[0]*len(nodes)
  for j in roots:actual[j]+=1
  for j in range(len(nodes)-1,0,-1):
   _,a,b=nodes[j];t=(1 if j in used else actual[j]);actual[a]+=t;actual[b]+=t
  cost=[1];gain=[]
  for j,(p,a,b) in enumerate(nodes[1:],1):
   full=2+pc[p][1]+cost[a]+cost[b];gain.append(((actual[j]-1)*(full-(w+2))-w-4,j));cost.append(min(w+2,full) if j in used else full)
  add=[j for score,j in sorted(gain,reverse=True) if j not in used and score>0][:(n+7)//8];used.update(add)
  if not add:break
 keys=sorted(used);ids={j:i for i,j in enumerate(keys)}
 def pack(x,y):a,na=x;b,nb=y;return a|(b<<na),na+nb
 zero=(0,1);x={0:zero};fulls={};refs=0
 for j,(p,a,b) in enumerate(nodes[1:],1):
  cv,cw=pc[p];full=pack(pack((3,2),(cv,cw)),pack(x[a],x[b]));fulls[j]=full
  x[j]=(1+(ids[j]<<2),2+w) if j in ids and 2+w < full[1] else full
 words=[(1<<x[j][1])|x[j][0] for j in roots]
 defs=[(1<<fulls[j][1])|fulls[j][0] for j in keys]
 # Encode the binary Huffman decision table in a single array of small numeric node codes.
 # Leaves: even payload is the zigzag signed pivot; internal nodes odd with 10-bit child references.
 hnums=[2*(2*abs(v)+(v<0)) if isinstance(v,int) else 1+2*(v[0]+(v[1]<<10)) for v in hn]
 return words,defs,hnums,w
def lean(xs):return '#['+','.join(min(hex(x),str(x),key=len) for x in xs)+']'
if __name__=='__main__':
 trs=[list(map(int,l.split()[4:])) for l in Path(sys.argv[1]).read_text().splitlines()]
 for width in [4,5,6,7,8,9]:
  words,defs,h,w=treecodec(trs,width);cost=sum(len(lean(x)) for x in [words,defs,h]);print(width,len(defs),cost)

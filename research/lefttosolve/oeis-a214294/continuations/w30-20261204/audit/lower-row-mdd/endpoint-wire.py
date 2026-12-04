import hashlib,struct,zlib,lzma
def varint(n):
 out=bytearray()
 while n>=128:out.append(128|(n&127));n>>=7
 out.append(n);return bytes(out)
def zig(n):return 2*n if n>=0 else -2*n-1
def unzig(n):return n//2 if n%2==0 else -(n//2)-1
class Reader:
 def __init__(self,b):self.b=b;self.i=0
 def byte(self):
  k=self.b[self.i];self.i+=1;return k
 def nat(self):
  y=p=0
  while True:
   x=self.byte();y|=(x&127)<<p
   if x<128:return y
   p+=7
def raw_graph(b):
 n,nr=struct.unpack_from('<II',b);words=list(struct.iter_unpack('<IIIII',b[8:8+20*n]))
 return [w[1:] for w in words],[w[0] for w in words],list(struct.unpack_from('<'+'I'*nr,b,8+20*n))
def pack(nodes,levels,roots):
 ids={0:0,1:1};wire=bytearray(b'EVP1'+varint(max(levels)))
 for lev in range(1,max(levels)+1):
  cats=[[] for _ in range(16)]
  for i,(ls,h) in enumerate(zip(nodes,levels)):
   if h!=lev:continue
   mask=sum((1<<j) for j,v in enumerate(ls) if v)
   cats[mask].append((tuple((ids[x//32],x%32) for x in ls if x),i))
  lastid=0
  for mask,ls in enumerate(cats[1:],1):
   ls.sort();wire.extend(varint(len(ls)))
   for _,n in ls:lastid+=1;ids[n]=lastid
   for j in range(mask.bit_count()):
    prev=0;costs=[]
    for row,_ in ls:
     idx,c=row[j];wire.extend(varint(zig(idx-prev)));prev=idx;costs.append(c)
    if not costs:continue
    dense=bytes(costs[k]|((costs[k+1] if k+1<len(costs) else 0)<<4) for k in range(0,len(costs),2))
    sparse=bytearray();last=-1
    for k,c in enumerate(costs):
     if c:sparse.extend(varint(16*(k-last-1)+c));last=k
    sparse.extend(varint(0))
    if len(dense)<=len(sparse):wire.append(0);wire.extend(dense)
    else:wire.append(1);wire.extend(sparse)
 wire.extend(varint(len(roots)))
 for v in roots:wire.extend(varint(levels[v//32]));wire.extend(varint(ids[v//32]));wire.append(v%32)
 return bytes(wire)
def unpack(wire):
 assert wire[:4]==b'EVP1';r=Reader(wire[4:]);levels=[[0,1]];nodes=[(0,)*4,(0,)*4]
 for lev in range(1,r.nat()+1):
  prior=levels[-1];cur=[0]
  for mask in range(1,16):
   n=r.nat()
   if not n:continue
   cs=[[0]*4 for _ in range(n)]
   for j in range(4):
    if not mask&(1<<j):continue
    last=0
    for row in cs:last+=unzig(r.nat());row[j]=32*prior[last]
    flag=r.byte()
    if flag==0:
     for k in range(0,n,2):
      x=r.byte();cs[k][j]+=x&15
      if k+1<n:cs[k+1][j]+=x>>4
    else:
     k=-1
     while True:
      y=r.nat()
      if not y:break
      k+=1+(y>>4);cs[k][j]+=y&15
   for x in cs:cur.append(len(nodes));nodes.append(tuple(x))
  levels.append(cur)
 roots=[32*levels[r.nat()][r.nat()]+r.byte() for _ in range(r.nat())];assert r.i==len(r.b);return nodes,roots
def names(nodes,roots):
 h=[bytes(32),bytes([1])*32]
 for x in nodes[2:]:h.append(hashlib.sha256(b''.join(h[v//32]+bytes([v%32]) for v in x)).digest())
 return [h[r//32]+bytes([r%32]) for r in roots]
def wire_of(raw):
 nodes,lev,roots=raw_graph(raw);w=pack(nodes,lev,roots);N,R=unpack(w);assert names(nodes,roots)==names(N,R)
 return w
if __name__=='__main__':
 from pathlib import Path
 import sys
 w=wire_of(Path(sys.argv[1]).read_bytes());Path(sys.argv[2]).write_bytes(w)
 print('EVP1',len(w),len(zlib.compress(w,9)),len(lzma.compress(w,preset=6)),hashlib.sha256(w).hexdigest())

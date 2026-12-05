"""One-deletion extension of the full order9 band to order10.
Every H10 with M>=72 has a maximum deletion of size at least ceil(7M/10)>=51.
Each chosen source is identified with that maximum deletion, giving the
minimum-degree constraints used by the portable C++ cover enumerator.
"""
import argparse,collections,ctypes,gzip,hashlib,itertools,json,math,time
from pathlib import Path
from marked19 import relabel,tuples
import pynauty
L=ctypes.CDLL(str(Path('minimum_links.so').resolve()))
U=ctypes.c_uint64
L.minimum_links.argtypes=[ctypes.c_int,ctypes.POINTER(ctypes.c_ubyte),ctypes.c_int,ctypes.c_int,ctypes.POINTER(U),ctypes.c_uint,ctypes.POINTER(U),ctypes.c_int]
L.minimum_links.restype=ctypes.c_int
def masks(n,old,M,prior,minimal=False):
    flags=(ctypes.c_ubyte*math.comb(n,3))(*[(old>>i)&1 for i in range(math.comb(n,3))])
    limit=2048;nodes=U()
    while True:
        results=(U*limit)();cnt=L.minimum_links(n,flags,M,prior,results,limit,ctypes.byref(nodes),int(minimal))
        if cnt>=0:return [int(results[i]) for i in range(cnt)],nodes.value
        if cnt!=-1:raise ValueError(cnt)
        limit*=4
def audit_small():
    # Independently exhaust all 1024 possible 5-point link assignments.
    n=5;ts=tuples(n,3);ps=tuples(n,2);ids={p:i for i,p in enumerate(ps)}
    for old in [0,31,203,689,440]:
     edges=[t for j,t in enumerate(ts) if old>>j&1]
     for M in range(len(edges)+1,len(edges)+8):
      got,_=masks(n,old,M,3)
      want=[]
      for a in range(1<<len(ps)):
       if a.bit_count()+len(edges)!=M:continue
       if any(all(a>>ids[p]&1 for p in itertools.combinations(t,2)) for t in edges):continue
       full=edges+[(*p,n) for j,p in enumerate(ps) if a>>j&1]
       if any(sum(v in t for t in full)<a.bit_count() for v in range(n)):continue
       if any(sum(i not in t and j not in t for t in full)>3 for i,j in ps):continue
       want.append(a)
      assert len(set(got))==len(got) and sorted(got)==want
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--input',type=Path,default=Path('near-narrow/n9-51-54.bin.gz'))
 p.add_argument('--out',type=Path,required=True);p.add_argument('--first',type=int,default=0);p.add_argument('--past-last',type=int)
 p.add_argument('--shard',type=int,default=0);p.add_argument('--shards',type=int,default=1)
 args=p.parse_args();audit_small()
 n=9;ts=tuples(n,3);ps=tuples(n,2)
 raw=gzip.decompress(args.input.read_bytes())
 assert hashlib.sha256(raw).hexdigest()=='4025f5cfab145ca792d35f70c6637daeee65e93916299ff1d63919ace74c502d'
 # Store each new family once in its first owned row. The same class may
 # still appear in other disjoint source shards and is deduplicated on merge.
 seen=set();parents=nodes=labelled=0;start=time.monotonic()
 with args.out.open('wb') as dest,gzip.GzipFile(fileobj=dest,mode='wb',mtime=0) as out:
  for i in range(args.first,min(args.past_last or 95046,95046)):
    if i%args.shards!=args.shard:continue
    h=int.from_bytes(raw[i*11:i*11+11],'little');old=[t for j,t in enumerate(ts) if h>>j&1]
    for M in range(72,76):
      if 10*len(old)<7*M:continue
      links,work=masks(n,h,M,36,True);nodes+=work
      for a in links:
        full=old+[(*p,n) for j,p in enumerate(ps) if a>>j&1]
        key,perm=relabel(n+1,full);labelled+=1
        if key not in seen:
            seen.add(key);out.write((json.dumps([i,M,format(a,'x'),perm,format(key,'x')],separators=(',',':'))+'\n').encode())
    parents+=1
    if parents%100==1:
       out.flush();print(json.dumps({'last':i,'parents':parents,'nodes':nodes,'labelled':labelled,'classes':len(seen),'elapsed':round(time.monotonic()-start,2)}),flush=True)
 print(json.dumps({'profile_rule':'lexicographically least sorted degree sequence of a maximum deletion','complete':True,'parents':parents,'nodes':nodes,'labelled':labelled,'classes':len(seen),'elapsed':round(time.monotonic()-start,2),'output_sha256':hashlib.sha256(args.out.read_bytes()).hexdigest()}),flush=True)

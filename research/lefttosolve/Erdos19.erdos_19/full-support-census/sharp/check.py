from pathlib import Path
import gzip,itertools,collections,json,hashlib,sys
root=Path(__file__).parent
reference=root.parent/'all-colorings.tsv.gz'
if len(sys.argv)>1:reference=Path(sys.argv[1])
subject=root/'sharp-colorings.tsv.gz'
if len(sys.argv)>2:subject=Path(sys.argv[2])
assert hashlib.sha256(reference.read_bytes()).hexdigest()=='ebb62e3f178d577240ed8acbda4c98ccce0da9d569ef0f74f4b07dec79bbd21f'
assert hashlib.sha256(subject.read_bytes()).hexdigest()=='c693303ee64e2a74dcce5390bc8d426e499ce4df3a8335801529a3591f5bb9ff'
counts=collections.Counter();incidences=0;oddSizes=[]
with gzip.open(reference,'rt') as full,gzip.open(subject,'rt') as sharp:
 for old,new in itertools.zip_longest(full,sharp):
  assert old and new
  a,num,code=new.split()
  assert a==old.split()[0]
  large=list(map(int,a.split(',')));num=int(num)
  edges=list(large)
  for i,j in itertools.combinations(range(13),2):
   m=1<<i|1<<j
   if all((b&m)!=m for b in large):edges.append(m)
  edges.sort();assert len(edges)==len(code)
  seen=[0]*num
  for m,hexcolor in zip(edges,code):
   c=int(hexcolor,16);assert c<num and (seen[c]&m)==0
   seen[c]|=m
  if num==12:
   hub,= [x for x in range(13) if sum((b>>x)&1 for b in large)==6]
   B,=[b for b in large if not (b>>hub)&1]
   T=8191^(1<<hub)
   assert (B&T).bit_count()%2==1
   assert all((s&T).bit_count()==2 for s in edges if s!=B)
   assert all(sum((s>>x)&1 for s in edges)==11 for x in range(13) if T&(1<<x) and not B&(1<<x))
   oddSizes.append(B.bit_count())
  counts[num]+=1;incidences+=len(edges)
assert counts=={11:19746,12:2} and sorted(oddSizes)==[3,5] and incidences==1099828
print(json.dumps({'color_limits':counts,'lines_checked':incidences,'odd_transversal_sizes':sorted(oddSizes)}))

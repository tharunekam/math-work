"""Independent exact audit of W39 g12 shards and all fallback prime witnesses."""
import hashlib,json,math,pathlib,subprocess,collections
P=pathlib.Path('.')
LO=50013421772801;N=1<<29;HI=LO+N-1;SH=1<<24
F=[1,2]
while F[-1]+F[-2]<=HI-3:F.append(F[-1]+F[-2])
C=[]
for t in range(1,100):
    c=math.comb(2*t,t)//(t+1)
    if c>HI-3:break
    C.append(c)
assert F[-1]+F[-2]>HI-3 and math.comb(2*t,t)//(t+1)>HI-3
assert len(F)+1<=LO+1 and len(C)<=LO
H={f+c for f in F for c in C if f+c<=HI-3}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def audit(name,w):
    lines=(P/(name+'.log')).read_text().splitlines();header=dict(x.split('=') for x in lines[0].split())
    assert [int(header[k]) for k in ('lo','hi','N','window','f','c','shifts')]==[LO,HI,N,w,len(F),len(C),len(H)]
    assert int(header['fast_odd'])==sum(h<=w and h%2==0 for h in H)
    assert int(header['fast_even'])==sum(h<=w and h%2==1 for h in H)
    assert len(lines)==N//SH+2
    counts={}
    for i,line in enumerate(lines[1:-1]):
        k,x,y,r,m,g,l=map(int,line.split());assert k==i and x==LO+k*SH and y==x+SH-1 and r==SH and m==g and l==0
        counts[k]=m
    records={};files={}
    for tid in range(4):
        f=P/(name+'-fallback-'+str(tid)+'.tsv');files[f.name]=sha(f)
        for line in f.read_text().splitlines():
            n,count,*ds=map(int,line.split());k=(n-LO)//SH
            assert LO<=n<=HI and k%4==tid and n not in records and count==len(ds)==len(set(ds))==3
            assert ds==sorted(ds) and sum(d<=w for d in ds)<3
            assert all(d in H and n-d>=3 and (n-d)%2==1 for d in ds)
            records[n]=ds
    actual=collections.Counter((n-LO)//SH for n in records)
    assert all(actual[k]==m for k,m in counts.items())
    assert lines[-1]==f'three_or_more={N} fallback={len(records)} low=0'
    primes=''.join(f'{n-d}\n' for n,ds in records.items() for d in ds)
    result=subprocess.run(['./trial'],input=primes,text=True,capture_output=True,check=True)
    assert result.stdout==f'{3*len(records)} exact trial divisions verified\n'
    normal=''.join('\t'.join(map(str,[n,*ds]))+'\n' for n,ds in sorted(records.items())).encode()
    return {'window':w,'shard_fallback_counts':list(counts.values()),'fallback_targets':len(records),'trial_verified_primes':3*len(records),'normalized_fallback_sha256':hashlib.sha256(normal).hexdigest(),'file_sha256':files,'log_sha256':sha(P/(name+'.log')),'represented_at_least_three_distinct':N,'low':0}
print(json.dumps({'lower':LO,'upper':HI,'targets':N,'shard_size':SH,'shards':N//SH,'fibonacci_values':len(F),'catalan_values':len(C),'distinct_shifts':len(H),'primary':audit('primary',1<<27),'independent':audit('independent',1<<26)},sort_keys=True,indent=2))

"""Independent exact range, shift, and fallback audit of W39 generation 13."""
import collections,hashlib,json,math,pathlib,subprocess
LO=50013958643713; N=1<<27; HI=LO+N-1; SH=1<<24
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
def sha(name):return hashlib.sha256(pathlib.Path(name).read_bytes()).hexdigest()
def audit(mode,w):
    lines=pathlib.Path(mode+'.log').read_text().splitlines(); h=dict(x.split('=') for x in lines[0].split())
    assert [int(h[k]) for k in ('lo','hi','N','W','f','c','shifts')]==[LO,HI,N,w,len(F),len(C),len(H)]
    assert int(h['fast0'])==sum(d<=w and d%2==0 for d in H)
    assert int(h['fast1'])==sum(d<=w and d%2==1 for d in H)
    assert len(lines)==N//SH+2
    counts={}
    for i,line in enumerate(lines[1:-1]):
        k,x,y,r,m,g,l=map(int,line.split());assert k==i and x==LO+k*SH and y==x+SH-1 and r==SH and m==g and l==0
        counts[k]=m
    records={};files={}
    for tid in range(4):
        name=f'{mode}-fallback-{tid}.tsv';files[name]=sha(name)
        for line in pathlib.Path(name).read_text().splitlines():
            n,count,*ds=map(int,line.split());k=(n-LO)//SH
            assert LO<=n<=HI and k%4==tid and n not in records and count==len(ds)==len(set(ds))==4
            assert ds==sorted(ds) and sum(d<=w for d in ds)<4
            assert all(d in H and n-d>=3 and (n-d)%2==1 for d in ds)
            records[n]=ds
    actual=collections.Counter((n-LO)//SH for n in records)
    assert all(actual[k]==m for k,m in counts.items())
    assert lines[-1]==f'four_or_more={N} fallback={len(records)} low=0'
    primes=''.join(f'{n-d}\n' for n,ds in records.items() for d in ds)
    result=subprocess.run(['./trial'],input=primes,text=True,capture_output=True,check=True)
    assert result.stdout==f'{4*len(records)} exact trial divisions verified\n'
    normal=''.join('\t'.join(map(str,[n,*ds]))+'\n' for n,ds in sorted(records.items())).encode()
    return {'window':w,'shard_fallback_counts':list(counts.values()),'fallback_targets':len(records),'trial_verified_primes':4*len(records),'normalized_fallback_sha256':hashlib.sha256(normal).hexdigest(),'file_sha256':files,'log_sha256':sha(mode+'.log'),'represented_at_least_four_distinct':N,'low':0}
print(json.dumps({'lower':LO,'upper':HI,'targets':N,'shard_size':SH,'shards':N//SH,'fibonacci_values':len(F),'catalan_values':len(C),'distinct_shifts':len(H),'planes':audit('planes',1<<27),'direct':audit('direct',1<<26)},sort_keys=True,indent=2))

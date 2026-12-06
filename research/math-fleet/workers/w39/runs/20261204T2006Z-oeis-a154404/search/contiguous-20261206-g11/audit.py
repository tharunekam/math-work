"""Audit all accepted shards and every exact fallback; also supports clean replay."""
import hashlib, json, math, pathlib, subprocess, sys
P=pathlib.Path('.')
LO=50004831838209; N=1<<33; HI=LO+N-1; SH=1<<25
F=[1,2]
while F[-1]+F[-2]<=HI-3:F.append(F[-1]+F[-2])
C=[]
for t in range(1,100):
    c=math.comb(2*t,t)//(t+1)
    if c>HI-3:break
    C.append(c)
assert F[-1]+F[-2]>HI-3 and math.comb(2*(t),t)//(t+1)>HI-3
assert len(F)+1<LO and len(C)<LO
H={f+c for f in F for c in C if f+c<=HI-3}

def sha(b):return hashlib.sha256(b).hexdigest()
def audit(parts):
    records={}; counts={}; windows=set(); files=[]
    for name,a,b,w in parts:
        lines=(P/(name+'.log')).read_text().splitlines()
        header=dict(x.split('=') for x in lines[0].split())
        assert [int(header[k]) for k in ('lo','hi','N','window','f','c','shifts')]==[LO,HI,N,w,len(F),len(C),len(H)]
        assert int(header['fast_odd'])==sum(h<=w and h%2==0 for h in H)
        assert int(header['fast_even'])==sum(h<=w and h%2==1 for h in H)
        windows.add(w); local={}; localcounts={}
        for l in lines[1:]:
            if l.startswith('represented='):continue
            k,x,y,r,m,g,z=map(int,l.split())
            if not a<=k<b:continue
            assert k not in localcounts and k not in counts and x==LO+k*SH and y==x+SH-1 and r==SH and m==g and z==0
            localcounts[k]=m
        assert set(localcounts)==set(range(a,b))
        for tid in range(4):
            file=P/(name+'-fallback-'+str(tid)+'.tsv')
            for line in file.read_text().splitlines():
                fields=line.split(); assert fields
                n=int(fields[0]);k=(n-LO)//SH
                if not a<=k<b:continue
                assert len(fields)==3
                n,d,p=map(int,fields)
                assert LO<=n<=HI and k%4==tid and n not in local and n not in records and d in H and d>w and p>=3 and p%2==1 and p+d==n
                local[n]=(d,p)
        from collections import Counter
        actual=Counter((n-LO)//SH for n in local)
        assert all(actual[k]==m for k,m in localcounts.items())
        records.update(local);counts.update(localcounts);files.append([name,a,b])
    assert sorted(counts)==list(range(N//SH))
    canonical=''.join(f'{n}\t{d}\t{p}\n' for n,(d,p) in sorted(records.items())).encode()
    primes=''.join(f'{p}\n' for _,p in records.values())
    result=subprocess.run(['./trial'],input=primes,text=True,capture_output=True,check=True)
    assert result.stdout==f'{len(records)} exact trial divisions verified\n'
    return {'windows':sorted(windows),'shard_fallback_counts':[counts[k] for k in range(N//SH)],'fallback_total':len(records),'trial_verified':len(records),'normalized_fallback_sha256':sha(canonical),'parts':files,'represented':N,'zeros':0}

primary=audit([('primary',0,256,1<<25)])
if '--replay' in sys.argv:
    names=[('independent-0',0,64,1<<24),('independent-8',64,112,1<<24),('independent-14',112,160,1<<24),('independent-20',160,208,1<<24),('independent-26',208,232,1<<24),('independent-29',232,256,1<<24)]
else:
    names=[('interrupted/independent',0,64,1<<24),('independent-8',64,112,1<<24),('independent-14',112,160,1<<24),('independent-20',160,208,1<<24),('independent-26',208,232,1<<24),('independent-29',232,256,1<<24)]
independent=audit(names)
print(json.dumps({'lower':LO,'upper':HI,'targets':N,'shard_size':SH,'shards':N//SH,'fibonacci_values':len(F),'catalan_values':len(C),'distinct_shifts':len(H),'primary':primary,'independent':independent},indent=2,sort_keys=True))

from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha1,sha256
import json,subprocess,sys
here=Path(__file__).resolve().parent
roster,pairs,receipt=map(lambda p:Path(p).resolve(),sys.argv[1:4])
source=here/'verify.cpp'
def blob(p):
    b=p.read_bytes()
    return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def digest(p):return sha256(p.read_bytes()).hexdigest()
words=roster.read_text().splitlines()
assert len(words)==823 and all(len(w)==816 and set(w)<={'0','1'} and w.count('1')==485 for w in words)
assert digest(roster)=='b7c3b749cfc9122f0dce5d07bb1e743afb64feb496b299a3ffeee21a0462d970'
items=[tuple(map(int,s.split()))for s in pairs.read_text().splitlines()]
assert len(set(items))==len(items) and items
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'verify'
    build=['g++','-pipe','-O2','-std=c++20',str(source),'-o',str(exe)]
    c=subprocess.run(build,capture_output=True,text=True)
    assert c.returncode==0,(c.stdout,c.stderr)
    cmd=[str(exe),str(roster),'4']
    r=subprocess.run(cmd,input=pairs.read_text(),text=True,capture_output=True)
    assert r.returncode==0,(r.returncode,r.stderr)
rows=[s.split()for s in r.stdout.splitlines()]
assert [tuple(map(int,x[1:4]))for x in rows]==items and all(x[0]=='closed' and len(x)==9 for x in rows)
from itertools import combinations_with_replacement
from collections import Counter
keys=list(combinations_with_replacement(range(3),3))
trace=[list(map(int,s.split()))for s in r.stderr.splitlines()]
assert all(len(line)==23 for line in trace)
counts=Counter();envelopes=Counter()
for line in trace:
    model,i,j,w,*rest=line
    triangle=rest[:9];coeff=rest[9:];v=dict(zip(keys,coeff,strict=True))
    assert (model,i,j) in items and 0<=w<3 and all(q>=0 for q in triangle)
    assert sum(t<0 for t in coeff)==1 and v[(0,1,2)]<0
    a,b=(w+1)%3,(w+2)%3
    x=v[tuple(sorted((w,a,a)))];y=v[tuple(sorted((w,b,b)))];z=v[(0,1,2)]
    assert x*y>=z*z and x>=0 and y>=0
    counts[model,i,j]+=1
    envelopes[tuple(coeff)]+=1
assert all(counts[tuple(map(int,s[1:4]))]==int(s[8])for s in rows)
data=dict(distinct_skeletons=len(set(q[0]for q in items)),exceptional_envelopes={' '.join(map(str,c)):n for c,n in sorted(envelopes.items())},source_git_blob=blob(source),catalogue_git_blob=blob(roster),catalogue_sha256=digest(roster),pair_list_git_blob=blob(pairs),build_command=build,build_stdout=c.stdout,build_stderr=c.stderr,build_exit_status=c.returncode,command=cmd,stdin_git_blob=blob(pairs),stdout=r.stdout,stderr=r.stderr,exit_status=r.returncode,certified_pairs=len(rows),triangles=sum(int(x[4])for x in rows),quick_polar_calls=sum(int(x[5])for x in rows),row_search_nodes=sum(int(x[6])for x in rows),positive_price_certificates=sum(int(x[7])for x in rows),lower_envelope_certificates=sum(int(x[8])for x in rows))
receipt.write_text(json.dumps(data,indent=2)+'\n')
print(sha256(receipt.read_bytes()).hexdigest(),len(rows),data['lower_envelope_certificates'],flush=True)

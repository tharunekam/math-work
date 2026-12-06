"""Exhaust ordinary links through a bounded-memory pipe into an exact orientation test."""
import argparse,concurrent.futures,gzip,hashlib,json,os,re,subprocess,tempfile
from pathlib import Path
R=Path(__file__).resolve().parent

def setup():
    source=(R/'enumerate.c').read_text()
    assert source.count('printf("n=%d target=')==1
    (R/'enumerate-stream.c').write_text(source.replace('printf("n=%d target=','fprintf(stderr,"n=%d target='))
    emit=(R/'emit.c').read_text()
    assert emit.count('destination = fopen(path, "w");')==1
    (R/'emit-stream.c').write_text(emit.replace('destination = fopen(path, "w");','destination = strcmp(path, "-") == 0 ? stdout : fopen(path, "w");'))
    subprocess.run([os.getenv('CC','cc'),'-std=c11','-O3','-mpopcnt',R/'enumerate-stream.c',R/'emit-stream.c','-o',R/'enumerate-stream'],check=True)

def run(spec):
    n,target,threshold,a,parents=spec
    with tempfile.TemporaryDirectory() as tmp:
        folder=Path(tmp);src=folder/'in';src.write_text(''.join(w+'\n' for w in parents))
        # The positive-orientation output may exceed a pipe buffer, so put
        # this typically tiny output in a file while streaming every ordinary link.
        positives=folder/'qualifying'
        with positives.open('wb') as outf:
            ordinary=subprocess.Popen([str(R/'enumerate-stream'),str(n),str(target),str(2**64-1),str(src),'-','-'],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            oriented=subprocess.Popen([str(R/'arc-filter'),str(n+1),str(threshold)],stdin=subprocess.PIPE,stdout=outf,stderr=subprocess.PIPE)
            sha=hashlib.sha256();tot=0
            for chunk in iter(lambda:ordinary.stdout.read(524288),b''):
                sha.update(chunk);tot+=len(chunk);oriented.stdin.write(chunk)
            oriented.stdin.close()
            ordinary.stdout.close();s1=ordinary.stderr.read().decode();s2=oriented.stderr.read().decode()
            assert ordinary.wait()==0 and oriented.wait()==0
        m=re.search(r'n=(\d+) target=(\d+) parents=(\d+) nodes=(\d+) pruned=(\d+) links=(\d+) complete=1\n',s1)
        u=re.fullmatch(r'parents=(\d+) feasible=(\d+) calls=(\d+)\n',s2)
        assert m and u and int(m[3])==len(parents) and int(m[6])==int(u[1])
        assert tot==(1+(n+1)*n*(n-1)//6)*int(m[6])
        keep=positives.read_bytes();assert keep.count(b'\n')==int(u[2])
        return dict(a=a,count=len(parents),e=target,links=int(m[6]),nodes=int(m[4]),arc78=int(u[2]),arc_nodes=int(u[3]),feasible_sha256=hashlib.sha256(keep).hexdigest(),sha256=sha.hexdigest()),keep

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--via',type=int,choices=[219,220],required=True);ap.add_argument('--jobs',type=int,default=3);args=ap.parse_args()
    setup()
    via=args.via;file=R/f'272via{via}arc.jsonl'
    old=[json.loads(l) for l in file.read_text().splitlines()]
    batch=40 if via==219 else 1
    done=sum(r.get('count',1) for r in old);words=(R/f'ordinary{via}.txt').read_text().splitlines()
    assert all(r.get('a',r.get('i'))==i*batch for i,r in enumerate(old))
    print(f'complete prefix {done}/{len(words)}',file=__import__('sys').stderr)
    jobs=[(14,272,78,i,words[i:i+batch]) for i in range(done,len(words),batch)]
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool,file.open('a') as log:
        for rec,keep in pool.map(run,jobs):
            a=rec['a']
            if via==220:
                rec.pop('a');rec.pop('count');rec['i']=a
            (R/f'e272from{via}arc'/f'{a:0{7 if via==219 else 3}}.gz').write_bytes(gzip.compress(keep,mtime=0))
            print(json.dumps(rec,separators=(',',':')),file=log,flush=True)

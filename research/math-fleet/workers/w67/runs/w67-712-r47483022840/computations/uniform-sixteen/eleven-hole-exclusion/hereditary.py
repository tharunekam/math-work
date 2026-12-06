"""Enumerate an ordinary maximum-deletion layer retaining exactly those children allowing <=11 holes."""
import argparse,concurrent.futures,gzip,hashlib,json,os,re,subprocess,tempfile
from pathlib import Path
R=Path(__file__).resolve().parent
def one(spec):
    n,target,start,words=spec
    with tempfile.TemporaryDirectory() as d:
        p=Path(d); inp=p/'seed'; inp.write_text(''.join(w+'\n' for w in words))
        out=p/'accepted.gz'
        # Drain the filtered stdout incrementally so both sides can use bounded buffers.
        raw_hash=hashlib.sha256(); keep_hash=hashlib.sha256()
        gen=subprocess.Popen([str(R/'enumerate-stream'),str(n),str(target),str(2**64-1),str(inp),'-','-'],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        test=subprocess.Popen([str(R/'joint-filter'),str(n+1),'0','11'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        kept=[0]
        import threading
        def sink():
            with open(out,'wb') as fo,gzip.GzipFile(filename='',fileobj=fo,mode='wb',compresslevel=1,mtime=0) as gf:
                for b in iter(lambda:test.stdout.read(524288),b''):
                    gf.write(b);keep_hash.update(b);kept[0]+=len(b)
        thread=threading.Thread(target=sink);thread.start();raw_size=0
        for chunk in iter(lambda:gen.stdout.read(524288),b''):
            raw_hash.update(chunk);raw_size+=len(chunk);test.stdin.write(chunk)
        test.stdin.close();gen.stdout.close()
        ge=gen.stderr.read().decode();ae=test.stderr.read().decode()
        assert gen.wait()==0 and test.wait()==0;thread.join()
        m=re.search(r'n=(\d+) target=(\d+) parents=(\d+) nodes=(\d+) pruned=(\d+) links=(\d+) complete=1',ge)
        f=re.fullmatch(r'parents=(\d+) feasible=(\d+) calls=(\d+)\n',ae)
        assert m and f and int(m[3])==len(words) and int(m[6])==int(f[1])
        size=(n+1)*n*(n-1)//6+1
        assert raw_size==size*int(m[6]) and kept[0]==size*int(f[2])
        target_dir=R/f'h{n+1}e{target}'
        out.replace(target_dir/f'{start:07}.gz')
        return dict(start=start,count=len(words),nodes=int(m[4]),links=int(m[6]),accepted=int(f[2]),arc_nodes=int(f[3]),raw_sha256=raw_hash.hexdigest(),accepted_sha256=keep_hash.hexdigest())
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('order',type=int);ap.add_argument('target',type=int);ap.add_argument('input');ap.add_argument('--batch',type=int,default=100);ap.add_argument('--jobs',type=int,default=2);args=ap.parse_args()
    n,e=args.order,args.target;words=(R/args.input).read_text().splitlines()
    folder=R/f'h{n+1}e{e}';folder.mkdir(exist_ok=True);log=folder/'census.jsonl'
    done=0
    if log.exists():
        for l in log.read_text().splitlines():
            old=json.loads(l);assert old['start']==done;done+=old['count']
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool,log.open('a') as stream:
        jobs=[(n,e,i,words[i:i+args.batch]) for i in range(done,len(words),args.batch)]
        for r in pool.map(one,jobs):print(json.dumps(r,separators=(',',':')),file=stream,flush=True)

"""Enumerate an ordinary maximum-deletion layer retaining exactly those children allowing <=21 holes."""
import argparse,concurrent.futures,errno,gzip,hashlib,io,json,os,re,subprocess,tempfile,time
from pathlib import Path
R=Path(__file__).resolve().parent
def one(spec):
    n,target,start,words=spec
    with tempfile.TemporaryDirectory() as d:
        p=Path(d); inp=p/'seed'; inp.write_text(''.join(w+'\n' for w in words))
        out=io.BytesIO()
        # Drain the filtered stdout incrementally so both sides can use bounded buffers.
        raw_hash=hashlib.sha256(); keep_hash=hashlib.sha256()
        gen=subprocess.Popen([str(R/'enumerate-stream'),str(n),str(target),str(2**64-1),str(inp),'-','-'],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        test=subprocess.Popen([str(R/'joint-filter'),str(n+1),str(max(0,n*(n+1)//2-31)),'21'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        kept=[0]
        import threading
        def sink():
            with gzip.GzipFile(filename='',fileobj=out,mode='wb',compresslevel=1,mtime=0) as gf:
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
        destination=target_dir/f'{start:07}.gz'
        while True:
            try:
                destination.write_bytes(out.getbuffer());break
            except OSError as failure:
                if failure.errno!=errno.ENOSPC: raise
                time.sleep(2)
        return dict(start=start,count=len(words),nodes=int(m[4]),links=int(m[6]),accepted=int(f[2]),arc_nodes=int(f[3]),raw_sha256=raw_hash.hexdigest(),accepted_sha256=keep_hash.hexdigest())


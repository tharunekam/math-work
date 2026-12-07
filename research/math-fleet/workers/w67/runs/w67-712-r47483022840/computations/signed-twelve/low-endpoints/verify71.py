"""Rebuild the complete nine-vertex maximal-deletion inputs and the E71/H2 cut."""
import argparse, gzip, hashlib, json, os, subprocess, tempfile
from pathlib import Path

ROOT=Path(__file__).resolve().parent
SHA=lambda b:hashlib.sha256(b).hexdigest()
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--rebuild',action='store_true')
    args=ap.parse_args()
    with tempfile.TemporaryDirectory() as t:
        d=Path(t);records=[]
        def run(cmd,**kw):return subprocess.run(cmd,capture_output=True,check=True,**kw)
        for out,files,cc in [('enum',['enumerate-stream.c','emit-stream.c'],'cc'),('joint',['joint-filter.c'],'cc'),('unique',['unique.cpp'],'c++')]:
            run([cc,'-O3','-std=c++17' if cc=='c++' else '-std=c11',*[ROOT/f for f in files],'-o',d/out])
        def cut(n,h,data):return run([d/'joint',str(n),'0',str(h)],input=data).stdout
        def step(n,e,h,data):
            p=d/'seeds';p.write_bytes(data)
            g=subprocess.Popen([d/'enum',str(n),str(e),str(2**64-1),p,'-','-'],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            f=subprocess.Popen([d/'joint',str(n+1),'0',str(h)],stdin=g.stdout,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            g.stdout.close();u=run([d/'unique',str(n+1)],stdin=f.stdout);f.stdout.close()
            err=f.stderr.read();raw=g.stderr.read();assert f.wait()==g.wait()==0
            records.append(dict(order=n+1,edges=e,holes=h,parents=data.count(b'\n'),source_sha256=SHA(data),
                                growth=raw.decode().strip(),directions=err.decode().strip(),normalization=u.stderr.decode().strip(),
                                classes=u.stdout.count(b'\n'),roster_sha256=SHA(u.stdout)))
            return u.stdout
        if args.rebuild:
            with gzip.open(ROOT/'zip10.json.gz','rt') as z:old=json.load(z)
            def given(n,edges):return ''.join(w+'\n' for e in edges for w in old[f's{n}e{e}']).encode()
            eight=step(7,34,2,given(7,[22,23]))+cut(8,2,given(8,[35,36]))
            low=step(8,50,1,eight);mid=step(8,51,2,eight);high=cut(9,2,given(9,[52,53,54]))
            assert [b.count(b'\n') for b in [low,mid,high]]==[75,567,22]
            inputs=low+mid+high
        else:
            inputs=gzip.decompress((ROOT/'seeds9.txt.gz').read_bytes())
        assert inputs.count(b'\n')==664 and not step(9,71,2,inputs)
        print(json.dumps(dict(records=records,upper_bounds={'10/H2':70,'11/H2':95,'12/H3':127}),indent=2))
if __name__=='__main__':main()

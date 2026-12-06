"""Lift each size-219 type to a requested ordinary size on fifteen points."""
import argparse,concurrent.futures,gzip,hashlib,json,os,re,subprocess,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def run(item):
    e,a,words=item
    with tempfile.TemporaryDirectory() as d:
        seed=Path(d)/'parents';out=Path(d)/'children'
        seed.write_text(''.join(w+'\n' for w in words))
        proc=subprocess.run([str(ROOT/'enumerate'),'14',str(e),str(2**64-1),str(seed),'-',str(out)],capture_output=True,text=True,check=True)
        raw=out.read_bytes()
        m=re.fullmatch(r'n=15 target=(\d+) parents=(\d+) nodes=(\d+) pruned=(\d+) links=(\d+) complete=1\n',proc.stdout)
        assert m and int(m[1])==e and int(m[2])==len(words) and len(raw)==456*int(m[5])
        (ROOT/f'e{e}from219'/f'{a:07}.gz').write_bytes(gzip.compress(raw,compresslevel=1,mtime=0))
        return dict(a=a,count=len(words),e=e,links=int(m[5]),nodes=int(m[3]),sha256=hashlib.sha256(raw).hexdigest())

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('edge',choices=[272,273],type=int);args=ap.parse_args()
    e=args.edge; words=(ROOT/'ordinary219.txt').read_text().splitlines()
    (ROOT/f'e{e}from219').mkdir(exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS','3'))) as exe:
        for r in exe.map(run,[(e,i,words[i:i+40]) for i in range(0,len(words),40)]):
            print(json.dumps(r,separators=(',',':')),flush=True)

"""Produce the two max-parent lifts shared by the E334 and E335 searches."""
import concurrent.futures,gzip,hashlib,json,os,re,subprocess,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
words=(ROOT/'ordinary220.txt').read_text().splitlines()
def run(spec):
    i,e=spec
    with tempfile.TemporaryDirectory() as d:
        seed=Path(d)/'parent';out=Path(d)/'children'
        seed.write_text(words[i]+'\n')
        proc=subprocess.run([str(ROOT/'enumerate'),'14',str(e),str(2**64-1),str(seed),'-',str(out)],capture_output=True,text=True,check=True)
        raw=out.read_bytes()
        m=re.fullmatch(r'n=15 target=(\d+) parents=1 nodes=(\d+) pruned=(\d+) links=(\d+) complete=1\n',proc.stdout)
        assert m and int(m[1])==e and len(raw)==456*int(m[4])
        (ROOT/f'e{e}from220'/f'{i:03}.gz').write_bytes(gzip.compress(raw,compresslevel=1,mtime=0))
        return dict(i=i,e=e,links=int(m[4]),nodes=int(m[2]),sha256=hashlib.sha256(raw).hexdigest())
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(); ap.add_argument('--edges',nargs='+',choices=[272,273],type=int,default=[273,272]); args=ap.parse_args()
    for e in args.edges:
        (ROOT/f'e{e}from220').mkdir(exist_ok=True)
        with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS','2'))) as exe:
            for r in exe.map(run,[(i,e) for i in range(len(words))]):
                print(json.dumps(r,separators=(',',':')),flush=True)

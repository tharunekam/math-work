"""Replay the E272 direction screen using a bounded pipe; no large labelled roster is needed."""
import argparse,concurrent.futures,importlib.util,json,os,subprocess
from pathlib import Path
R=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('stream',R/'stream-search.py')
engine=importlib.util.module_from_spec(spec);spec.loader.exec_module(engine)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--via',choices=[219,220],type=int,default=220);args=ap.parse_args();via=args.via
    engine.setup()
    subprocess.run([os.getenv('CC','cc'),'-std=c11','-O3',str(R/'arc-filter.c'),'-o',str(R/'arc-filter')],check=True)
    if via==219:
        import gzip
        words=gzip.decompress((R/'ordinary219.txt.gz').read_bytes()).decode().splitlines()
    else: words=(R/'ordinary220.txt').read_text().splitlines()
    assert len(words)==(286 if via==220 else 34458)
    batch=1 if via==220 else 40
    records=[json.loads(x) for x in (R/f'272via{via}arc.jsonl').read_text().splitlines()]
    assert len(records)==(len(words)+batch-1)//batch
    jobs=[(14,272,78,i,words[i:i+batch]) for i in range(0,len(words),batch)]
    with concurrent.futures.ThreadPoolExecutor(int(os.getenv('JOBS','3'))) as pool:
        for old,(fresh,output) in zip(records,pool.map(engine.run,jobs),strict=True):
            if via==220:
                fresh['i']=fresh.pop('a');del fresh['count']
            assert old==fresh and output==b''
    print(json.dumps(dict(via=via,parents=len(words),ordinary_nodes=sum(x['nodes'] for x in records),children=sum(x['links'] for x in records),orientation_nodes=sum(x['arc_nodes'] for x in records),feasible=sum(x['arc78'] for x in records))))
if __name__=='__main__':main()

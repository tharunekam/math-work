"""Follow every three-or-better row to incidence closure, allowing bounded skipped frontiers."""
from transposition import D,transpose,read_sources
from project import run
from pathlib import Path
from collections import defaultdict
import json,argparse
def lines(p):return list(map(json.loads,p.read_text().splitlines()))
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--rounds',type=int,default=6);ap.add_argument('--streams',type=int,default=6000);ap.add_argument('--workers',type=int,default=3);args=ap.parse_args()
    first=D/'first-pell.jsonl';assert len(lines(first))==len(lines(D/'first-generation.jsonl'))
    all_known,_,_,_=read_sources()
    tested={tuple(r['abc']) for r in lines(first)};frontier=lines(first);log=[]
    for gen in range(2,args.rounds+2):
        next_rows=defaultdict(lambda:[set(),[]]);processed=0;revisited=0
        for r in frontier:
            if r['status'] not in ['completed','inherited']:continue
            abc=tuple(r['abc']);marks=[z[0] for z in r['marks']]
            if len(marks)<3:continue
            for xs,tgt,ok in transpose(abc,marks):
                processed+=1
                if tgt in tested:revisited+=1;continue
                next_rows[tgt][0].update(x for x,_ in ok)
                next_rows[tgt][1].append([abc,xs,[x for x,_ in ok]])
        log.append(dict(generation=gen,triples=processed,revisited=revisited,new=len(next_rows)))
        (D/'closure-progress.json').write_text(json.dumps(log,separators=(',',':'))+'\n')
        if not next_rows:break
        src=D/f'round-{gen}-input.jsonl';out=D/f'round-{gen}-pell.jsonl'
        with src.open('w') as f:
            for tgt,(hit,parents) in sorted(next_rows.items()):
                f.write(json.dumps(dict(abc=tgt,inherited=sorted(hit),parents=parents),separators=(',',':'))+'\n')
        run(src,out,args.streams,args.workers)
        frontier=lines(out);assert len(frontier)==len(next_rows);tested.update(next_rows)
if __name__=='__main__':main()

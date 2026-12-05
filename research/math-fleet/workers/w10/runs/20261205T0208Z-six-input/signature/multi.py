"""Run each unordered anchor pair once; persist exact candidate lists for independent replay."""
import argparse, json, subprocess, time
from itertools import combinations
from pathlib import Path
from joint import triples

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cap', type=int, required=True)
    parser.add_argument('--anchors', type=int, required=True)
    parser.add_argument('--scan', type=int, required=True)
    args = parser.parse_args()
    folder = Path(f'coeff-{args.cap}-anchors-{args.anchors}')
    folder.mkdir(exist_ok=True)
    pool = set()
    summaries = []
    for x,y in combinations(range(1,args.anchors+1),2):
        out = folder / f'pair-{x}-{y}.json'
        if out.exists():
            models = json.loads(out.read_text())
        else:
            models = sorted(triples(2,args.cap,x,y))
            assert len(models)==len(set(models))
            tmp = out.with_suffix('.tmp')
            tmp.write_text(json.dumps(models,separators=(',',':'))+'\n')
            tmp.replace(out)
        pool.update(map(tuple,models))
        summaries.append({'x':x,'y':y,'models':len(models)})
        print(x,y,len(models),len(pool),flush=True)
    rows = ''.join(f'{a} {b} {c}\n' for a,b,c in sorted(pool))
    p = subprocess.run(['./scan',str(args.scan)],input=rows,capture_output=True,text=True,check=True)
    (folder/'input-marks.tsv').write_text(p.stdout)
    histogram = {}
    high = []
    for rec in p.stdout.splitlines():
        items=list(map(int,rec.split())); m=items[3:]; assert len(m)>=2
        histogram[len(m)]=histogram.get(len(m),0)+1
        if len(m)>=4: high.append({'triple':items[:3],'inputs':m})
    receipt={'coeff_min':2,'coeff_max':args.cap,'anchors_through':args.anchors,
             'scan_through':args.scan,'per_pair':summaries,'distinct_triples':len(pool),
             'histogram':histogram,'at_least_four':high}
    (folder/'result.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print('DONE', json.dumps({'distinct':len(pool),'histogram':histogram,'four_or_more':high}),flush=True)

if __name__=='__main__':main()

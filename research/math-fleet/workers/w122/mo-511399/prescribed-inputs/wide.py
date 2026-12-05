"""Independently search the remaining models beyond the direct screen."""
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
from pathlib import Path
import gzip
import json
import sys
base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(next(d for d in [base/'square-ratio',base/'squarepair'] if d.exists())))
from project import project

def main():
    seeds,screen,output,stats=sys.argv[1:]
    used={tuple(json.loads(s)[0]) for s in Path(screen).read_text().splitlines()}
    rows=[row for ln in Path(seeds).read_text().splitlines() if tuple((row:=json.loads(ln))[0]) not in used]
    hist=Counter()
    with gzip.open(output,'wt',encoding='utf-8') as result, ProcessPoolExecutor(max_workers=3) as pool:
        for i,row in enumerate(pool.map(project,[(a,x,10**80,16000,35) for a,x in rows],chunksize=4),1):
            print(json.dumps(row,separators=(',',':')),file=result)
            hist[str((row['status'],len(row.get('marks',[]))))]+=1
            if i%256==0:
                result.flush()
                Path(stats).write_text(json.dumps({'processed':i,'expected':len(rows),'hist':dict(hist)},sort_keys=True)+'\n')
            if len(row.get('marks',[]))>=6:print('SIX',row,flush=True)
    Path(stats).write_text(json.dumps({'processed':len(rows),'expected':len(rows),'hist':dict(hist)},sort_keys=True)+'\n')
if __name__=='__main__':main()

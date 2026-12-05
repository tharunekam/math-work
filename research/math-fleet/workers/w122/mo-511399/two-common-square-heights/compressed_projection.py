from concurrent.futures import ProcessPoolExecutor
from collections import Counter
from pathlib import Path
import gzip,json,sys
from local_fibers import search

def calc(job):return search(*job)
if __name__=='__main__':
    source,out,power,budget=sys.argv[1:];items=[json.loads(line)[0] for line in Path(source).read_text().splitlines()];counts=Counter()
    with ProcessPoolExecutor(max_workers=2) as pool,gzip.open(out,'wt',compresslevel=6) as dest:
        for i,row in enumerate(pool.map(calc,((v,10**int(power),int(budget)) for v in items),chunksize=3)):
            print(json.dumps(row,separators=(',',':')),file=dest);counts[row['status'],len(row.get('marks',[]))]+=1
            if i%200==0:dest.flush()
            if len(row.get('marks',[]))>=6:print('SIX',row,flush=True)
    print(dict(counts),flush=True)

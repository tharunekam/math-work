"""Extend each primitive lift by exact third-factor square-class projection."""
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from math import prod
from pathlib import Path
import signal
import sys

def timeout(*args):
    raise TimeoutError

def project(task):
    curve,marks,bound,budget,seconds=task
    signal.signal(signal.SIGALRM,timeout)
    signal.alarm(seconds)
    try:
        from w10_follow import search
        row=search(curve,bound,budget)
    except TimeoutError:
        return {'abc':curve,'status':'time_limit'}
    finally:
        signal.alarm(0)
    if row['status']=='completed':
        observed=dict(row['marks'])
        assert all(x in observed for x in marks if x<=bound),row
        assert all(0<x<=bound and y*y==prod(a*x+1 for a in curve) for x,y in observed.items())
    return row

if __name__=='__main__':
    path,model_file,exponent,budget,seconds,count=sys.argv[1:]
    sys.path.insert(0,str(Path(path).resolve()))
    tasks=[(*json.loads(line),10**int(exponent),int(budget),int(seconds)) for line in Path(model_file).read_text().splitlines()]
    hist=Counter()
    with ProcessPoolExecutor(max_workers=int(count)) as pool:
        for row in pool.map(project,tasks,chunksize=1):
            hist[row['status'],len(row.get('marks',[]))]+=1
            print(json.dumps(row,separators=(',',':')),flush=True)
    print(json.dumps({str(k):v for k,v in hist.items()}),file=sys.stderr)

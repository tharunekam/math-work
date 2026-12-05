"""Collect independent rank-two certificates on additional fixed-pair pencils."""
import json,sys
from concurrent.futures import ProcessPoolExecutor,as_completed
from pathlib import Path
from free_index_specialization import search
from free_index_specialization_audit import audit
def worker(key):
    n,i,j=key
    found=search(n,i,j,160)
    if 'specialization' not in found:return dict(key=key,found=False)
    checked=audit(found)
    if checked['rankUpper']['upper']!=2:return dict(key=key,found=False,rank=checked['rankUpper']['upper'])
    return dict(key=key,found=found,audit=checked)
if __name__=='__main__':
    keys=[(n,i,j) for n in range(2,6) for i,j in [(1,3),(2,3),(1,4),(2,4),(3,4)] if (n,i,j) not in {(2,1,3),(2,2,4),(3,1,3)}]
    with ProcessPoolExecutor(max_workers=2) as pool:
        for future in as_completed([pool.submit(worker,k) for k in keys]):
            print(json.dumps(future.result(),separators=(',',':')),flush=True)

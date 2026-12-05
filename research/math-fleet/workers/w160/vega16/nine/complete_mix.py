"""Find rational mixtures for all 190 simplices, preserving exact intermediate hits."""
from multiprocessing import Pool
from pathlib import Path
import json
from mixed import mix
ROOT=Path(__file__).parent

def solve(task):
    j,s,attempt=task
    q=mix(s, [70,180,350][min(attempt,2)],seed=20261205+911*j+4703*attempt)
    return j,q

if __name__=='__main__':
    ss=json.loads((ROOT/'triangle-discovery.json').read_text())['simplices']
    file=ROOT/'interpolation-records.json'
    data=json.loads(file.read_text()) if file.exists() else {}
    for attempt in range(3):
        tasks=[(i,s,attempt) for i,s in enumerate(ss) if 'policies' not in data.get(str(i),{})]
        if not tasks:break
        with Pool(2) as pool:
            for i,r in pool.imap_unordered(solve,tasks):
                data[str(i)]=r
                tmp=file.with_suffix('.tmp')
                tmp.write_text(json.dumps(data,separators=(',',':')));tmp.replace(file)
                ok=sum('policies' in p for p in data.values())
                if ok%20==0 or 'policies' not in r: print('attempt',attempt,'cell',i,'certificates',ok,'of',len(data),'cost',r['max_cost'],flush=True)
    print('covered',sum('policies' in r for r in data.values()),'of',len(ss),flush=True)

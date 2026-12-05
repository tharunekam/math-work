from collections import Counter,defaultdict
from pathlib import Path
from math import isqrt,prod
import json,subprocess,sys
from concurrent.futures import ProcessPoolExecutor

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'signature/prerequisites'))
from follow import search

def check(row):
    abc,marks=row
    projected=search(abc,10**60,50000)
    if projected['status']=='completed':
        got=dict(projected['marks'])
        assert marks==[x for x in got if x<=10**6]
        projected['marks']=list(got)
    return projected

def main():
    ds=defaultdict(set)
    for a,b,r,s,cs in json.loads((here/'inverse-12.json').read_text()):
        for c in cs: ds[a,b,c].update((r,s))
    inp=''.join(f'{a} {b} {c}\n' for a,b,c in sorted(ds))
    target=here/'large-marks.tsv'
    if not target.exists():
        o=subprocess.run([here/'scan_large','1000000'],input=inp,capture_output=True,text=True,check=True)
        target.write_text(o.stdout)
    rows=[]
    for l in target.read_text().splitlines():
        a,b,c,*m=map(int,l.split());assert set(m)>=ds[a,b,c]
        assert all(isqrt((a*x+1)*(b*x+1)*(c*x+1))**2==(a*x+1)*(b*x+1)*(c*x+1) for x in m)
        rows.append(((a,b,c),m))
    assert len(rows)==len(ds)
    print('inputs to 10^6',len(rows),dict(Counter(len(m) for _,m in rows)),flush=True)
    file=here/'large-pell.jsonl'
    if file.exists():
        kept=[line for line in file.read_text().splitlines() if json.loads(line)['status']=='completed']
        tmp=file.with_suffix('.tmp'); tmp.write_text(''.join(line+'\n' for line in kept)); tmp.replace(file)
    done={tuple(json.loads(l)['abc']) for l in file.read_text().splitlines()} if file.exists() else set()
    with file.open('a',buffering=1) as out, ProcessPoolExecutor(max_workers=3) as pool:
        for z in pool.map(check,sorted((row for row in rows if row[0] not in done),key=lambda y:(-len(y[1]),y[0])),chunksize=12):
            out.write(json.dumps(z,separators=(',',':'))+'\n')
            if len(z.get('marks',[]))>=5: print('rich',z['abc'],z['marks'],flush=True)

if __name__=='__main__':main()

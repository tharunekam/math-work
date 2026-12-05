"""Two Pell orbits of the known fixed-(1,8) four-mark family; hunt two more."""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import argparse,json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'high-unit'))
sys.path.insert(0,str(here.parent/'signature/prerequisites'))
from extend import blocks,input_marks
from follow import search

def params(length):
    for seed in ((3,1),(5,3)):
        h,t=seed
        for i in range(length):
            if t>=9:
                assert h*h-2*t*t==7 and h%2==t%2==1
                z=(t*t-5)//4
                r=((h-t)//2)**2-1;s=((h+t)//2)**2-1;c=2*t*t-1
                assert (r+z)**2==c*r+1 and (s+z)**2==c*s+1 and (r+1)*4==(h-t)**2 and (s+1)*4==(h+t)**2
                assert 8*r+1==(2*t-h)**2 and 8*s+1==(2*t+h)**2 and c==8*z+9 and 1<r<z<s
                marks=sorted((1,r,z,s))
                assert all((v:=(1+x)*(1+8*x)*(1+c*x))==isqrt(v)**2 for x in marks)
                yield dict(seed=seed,index=i,h=h,t=t,c=c,marks=marks)
            h,t=3*h+4*t,2*h+3*t

def scan(row):
    family=row['marks'];c=row['c'];a=input_marks((8,c,[1],10**7))
    found=dict(a['marks']);assert all(x in found for x in family if x<=10**7)
    extras=[(x,y) for x,y in a['marks'] if x not in family]
    return dict(**row,necessary_inputs=a['necessary_inputs'],extras=extras)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('length',type=int);p.add_argument('output',type=Path);t=p.parse_args()
    rows=list(params(t.length));blocks(10**7+1)
    with t.output.open('w',buffering=1) as out,ProcessPoolExecutor(max_workers=3) as pool:
        for r in pool.map(scan,rows,chunksize=2):
            out.write(json.dumps(r,separators=(',',':'))+'\n')
            if r['extras']:print('EXTRA',r['index'],r['t'],[x for x,y in r['extras']],flush=True)
    print(len(rows))

"""Compact exact integer certificate for a uniform finite slab of heights.

The output records contiguous runs, gate choices, total physical stage
charges, and input hashes. No individual lower-height room table is used.
"""
import argparse,hashlib,json
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path
HERE=Path(__file__).resolve().parent

def volume(s,m):
    b=1;acc=1;out=[1]
    for i in range(1,m+1):
        b=b*(s-i+1)//i;acc+=b;out.append(acc)
    return out
def next_volume(v):
    return [1]+[a+b for a,b in zip(v,v[1:])]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('first',type=int);ap.add_argument('last',type=int);ap.add_argument('--step',type=int,default=1);a=ap.parse_args()
    assert a.first>=50 and a.last<=327
    pressure={};refs={}
    for p in HERE.glob('finite-pressure-*-certified-*.json'):
        j=json.loads(p.read_bytes());assert j['certified_intervals'];refs[p.name]=hashlib.sha256(p.read_bytes()).hexdigest()
        for r in j['rows']:
            l=r['l'];pressure.setdefault(l,[]).append((j['tilt'],int(r['pressure_hex'],16)))
    trace=hashlib.sha256();res=[];charge=F(0)
    for h in range(a.first,a.last+1,a.step):
        m=h-1;start=3*h+1;stop=(64*h+6)//7-1
        @cache
        def bad(l):
            universal=((1<<25)*237**l)//(20**l << (12*h))
            return min([universal]+[nb>>(t*m) for t,nb in pressure.get(l,())])
        tests=(36,32,29,26,24,22,20,18,16,14,12,10,8,6,4,2)
        # Generate V(s,k) once per dimension. All W candidates are shifted
        # dimensions s-c. The lookup ring stores only the last 37 vectors.
        vols={start-max(tests):volume(start-max(tests),m)}
        for s in range(start-max(tests)+1,start):vols[s]=next_volume(vols[s-1])
        paid=F(0);least=100;last_kind=None;byloss={};missing=[]
        for s in range(start,stop+1):
            vols[s]=next_volume(vols[s-1]);M=sum(vols[s]);B=1<<s
            # Sum of residuals with <=m terms. E is injectively represented
            # by its quotient b and its standard low binary word.
            for c in tests:
                w=s-c;T=(15*h+3)//4-5
                l=min(w-2,T-1)
                if (1<<l)>2*M:
                    D=1<<l;key=(c,'bridge',l);mask=F(3*D,2*B);break
                # All q<h in separated masks require lower room at j>=3q+1.
                # Since j>=s-l+2q-2 it suffices to retain s-l>=h+2.
                first=M.bit_length()+1
                cap=min(w,s-h-2)
                v=vols[w][m];d=(w-m+1)//m
                top=d*d
                if cap<first or d<2:continue
                moment_num=v*v*pow(top+1,c)*top
                moment_den=pow(top,c)*(top-1)
                ok=False
                for l in range(first,min(cap,first+5)+1):
                    D=1<<l;gap=D-2*M;R=1<<(w-l)
                    if R*gap*gap*moment_den>8*bad(l)*moment_num:
                        ok=True;break
                if ok:
                    key=(c,'separated',l);mask=F(4*D,3*B);break
            else:
                missing.append(s);continue
            val=F(1,1<<c)+F(1<<h,B)+mask;paid+=val;least=min(least,c)
            byloss[c]=byloss.get(c,0)+1
            trace.update(f'{h},{s},{key},{val}\n'.encode())
            vols.pop(s-max(tests),None)
        res.append({'h':h,'rows':stop-start+1,'missing':missing,'least_loss':least,'loss_histogram':byloss,'charge':str(paid)})
        charge+=paid
        print(h,len(missing),least,float(paid),float(charge),flush=True)
    dest=HERE/f'finite-pressure-slab-{a.first}-{a.last}-step{a.step}.json'
    dest.write_text(json.dumps({'scope':'uniform finite slab of paper corridor stages','step':a.step,'height_rows':res,'sum':str(charge),'trace_sha256':trace.hexdigest(),'pressure_input_sha256':refs,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},indent=2)+'\n')
if __name__=='__main__':main()

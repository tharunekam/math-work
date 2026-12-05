"""Test explicitly known prime divisors of F_g against the ordinary base core."""
import argparse
import json
from math import lcm,prod
from pathlib import Path
import subprocess
import sys
import tempfile
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from plan import period
from run import fib, run
sys.path.insert(0,str(here.parent.parent/'colliders'))
from check import certify_primes

# Complete factorization of F_720; powers are recovered by division below.
factors=[2,3,5,7,11,17,19,23,31,41,47,61,107,181,241,541,1103,1601,2161,
         2521,3041,8641,20641,103681,109441,5208481,10749957121,10783342081,
         23735900452321,13373763765986881,2563987147105929622138082038024801]


def pairs(parity, count):
    mask=2**64-1
    state=47
    def random():
        nonlocal state
        state=(state+0x9e3779b97f4a7c15)&mask
        z=state
        z=(z^(z>>30))*0xbf58476d1ce4e5b9&mask
        z=(z^(z>>27))*0x94d049bb133111eb&mask
        return z^(z>>31)
    ans=[]
    while len(ans)<count:
        s=2+random()%100000000
        t=2+random()%100000000
        a=s%3!=0; b=t%3!=0
        if not(a or b) or int(a!=b)==parity: continue
        if parity==0 and s%6 in (2,4) and t%6==0:continue
        ans.append((s,t))
    return ans


def compressed_column(q, pairs, g):
    cycle=[]
    a,b=0,1
    while not cycle or (a,b)!=(0,1):
        cycle.append(a)
        a,b=b,(a+b)%q
        assert len(cycle)<=2*g
    T=len(cycle)
    raw=[(cycle[s%T]+cycle[t%T]**2)%q for s,t in pairs]
    distinct=sorted(set(raw))
    ids={v:i for i,v in enumerate(distinct)}
    return T,[ids[x] for x in raw]


def build_solver(src,out):
    data=src.read_text().replace('int max_prime=8192','int max_prime=65536')
    assert data.count('if(argc!=7)return 2;')==1
    data=data.replace('if(argc!=7)return 2;','if(argc!=8)return 2;')
    start=data.index('    vector<int> alive(n),remaining')
    data=data[:start]+'''
    ifstream extra(argv[7]);
    int class_id;
    Row field;
    while(extra>>class_id) {
        if(class_id<0 || class_id>=max_prime) return 3;
        field.push_back(class_id);
    }
    if(int(field.size())!=n) return 3;
    primes.push_back(1+*max_element(field.begin(),field.end()));
    residues.push_back(move(field));
'''+data[start:]
    out.write_text(data)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('g',type=int)
    p.add_argument('core',type=Path,help='one base prime per line')
    p.add_argument('output',type=Path)
    a=p.parse_args()
    remaining=fib(a.g)
    decomposition={}
    for q in factors:
        m=0
        while remaining%q==0:
            remaining//=q
            m+=1
        if m:decomposition[q]=m
    assert remaining==1 and prod(q**e for q,e in decomposition.items())==fib(a.g)
    proof=certify_primes(set(decomposition))
    core=list(map(int,a.core.read_text().split()))
    preserving=lcm(6,*(period(p) for p in core))
    samples=[pairs(p,16384) for p in (0,1)]
    records=[]
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp)
        build_solver(here.parent.parent.parent/'weighted-core.cpp',w/'solver.cpp')
        run('c++','-std=c++17','-O3',w/'solver.cpp','-o',w/'fixed')
        for q in sorted(decomposition):
            if q<=2200: continue
            rec={'prime':q,'runs':[]}
            for parity in (0,1):
                T,ids=compressed_column(q,samples[parity],a.g)
                assert preserving%T==0
                file=w/'column.txt'
                file.write_text(''.join(str(v)+'\n' for v in ids))
                line=run(w/'fixed',16384,parity,47,a.core,100000000,36,file,capture=True)
                report={k:int(v) for k,v in (f.split('=') for f in line.split())}
                assert report['cover']==0
                rec['period']=T
                rec['runs'].append(report)
            records.append(rec)
    a.output.write_text(json.dumps({'g':a.g,'factorization':decomposition,'primality':proof,
        'ordinary_core':core,'core_lcm':preserving,'large_prime_runs':records},indent=2)+'\n')


if __name__=='__main__':
    main()

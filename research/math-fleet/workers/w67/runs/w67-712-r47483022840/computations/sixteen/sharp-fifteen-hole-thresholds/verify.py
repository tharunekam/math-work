"""Replay the sharp hole lower bounds and enumerate all boundary assignments."""
import argparse
from collections import Counter
import csv
import hashlib
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile
from shape import classify

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('rosters',type=Path)
    ap.add_argument('--outputs',type=Path)
    args=ap.parse_args()
    src=Path(__file__).resolve().parent
    digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    def run(*cmd,**kw):
        return subprocess.run([str(c)for c in cmd],check=True,**kw)
    with tempfile.TemporaryDirectory(dir=src) as temp:
        d=Path(temp);dest=args.outputs or d;dest.mkdir(exist_ok=True)
        run('gcc','-O3',src/'joint-filter.c','-o',d/'filter')
        run('g++','-O3','-std=c++20',src/'enum15.cpp','-o',d/'row')
        summary=[]
        for E,h,total,expected,A,assignments in ((273,27,23712,105,76,225),(274,30,280,108,75,7223),(275,30,8,8,75,283)):
            ordinary=args.rosters/f'ordinary{E}.txt'
            assert len(ordinary.read_text().splitlines())==total
            comparisons={}
            for hmax,keep in [(h-1,0),(h,expected)]:
                cp=dest/f'{E}-h{hmax}.parents';js=d/'js.rows'
                with ordinary.open('rb')as source,cp.open('wb')as sink:
                    proc=run(d/'filter',15,0,hmax,stdin=source,stdout=sink,stderr=subprocess.PIPE)
                jp=run('node',src/'independent.cjs',15,ordinary,js,0,hmax,stdout=subprocess.PIPE)
                assert js.read_bytes()==cp.read_bytes() and len(cp.read_text().splitlines())==keep
                comparisons[str(hmax)]={'qualifying_types':keep,'sha256':digest(cp),'native_stats':proc.stderr.decode().strip(),
                    'independent':json.loads(jp.stdout)}
            roster=dest/f'{E}-h{h}.parents';out=dest/f'e{E}-h{h}.rows.tsv';count=dest/f'e{E}-h{h}.counts.tsv'
            with roster.open('rb')as source,count.open('wb')as logging:
                run(d/'row',455-E-h,out,stdin=source,stdout=logging)
            cases=roster.read_text().splitlines();seen=set();per=Counter();shapes=Counter()
            edge_sets=[{t for t,b in zip(combinations(range(15),3),word,strict=True) if b=='1'}for word in cases]
            for H in edge_sets:
                assert len(H)==E and all(any(t not in H for t in combinations(q,3))for q in combinations(range(15),4))
            for ln in out.read_text().splitlines():
                data=tuple(map(int,ln.split()));assert data not in seen;seen.add(data);ix,*R=data
                assert len(R)==15 and all(0<=m<1<<15 and not(m>>i&1)for i,m in enumerate(R))
                assert all(not((R[i]>>j)&(R[j]>>i)&1)for i,j in combinations(range(15),2))
                gotH=gotF=0
                for i,j,k in combinations(range(15),3):
                    fork=bool((R[i]>>j&R[i]>>k&1)or(R[j]>>i&R[j]>>k&1)or(R[k]>>i&R[k]>>j&1))
                    ordinary_t=(i,j,k) in edge_sets[ix];assert not(fork and ordinary_t)
                    gotF+=fork;gotH+=not(ordinary_t or fork)
                assert gotH==h and gotF==455-E-h and sum(m.bit_count()for m in R)==A
                per[ix]+=1;shapes[classify(cases[ix],R)]+=1
            log=list(csv.DictReader(count.read_text().splitlines(),delimiter='\t'))
            assert len(seen)==assignments and len(log)==expected
            assert all(int(q['orientations'])==per[int(q['class'])]>0 for q in log)
            summary.append({'edges':E,'ordinary_types':total,'ordinary_sha256':digest(ordinary),
                'minimum_holes':h,'thresholds':comparisons,'orientations':len(seen),'arcs_each':A,
                'orientation_nodes':sum(int(q['nodes'])for q in log),'orientation_sha256':digest(out),
                'structural_counts':dict(sorted(shapes.items()))})
    print(json.dumps(summary,indent=2))
if __name__=='__main__':main()

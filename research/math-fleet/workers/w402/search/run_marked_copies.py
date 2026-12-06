"""Run both marked subgraph searches and independently verify their witnesses."""
import argparse
from pathlib import Path
import subprocess
import sys

def run(args, *, stdin=None, stdout=None):
    subprocess.run(args,check=True,stdin=stdin,stdout=stdout)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('worker',type=Path)
    parser.add_argument('distance',type=int,choices=range(2,7))
    parser.add_argument('output',type=Path)
    parser.add_argument('--node-budget',type=int,default=1500)
    args=parser.parse_args()
    work=args.worker.resolve(); d=str(args.distance); out=args.output.resolve();out.mkdir(parents=True,exist_ok=True)
    here=Path(__file__).resolve().parent
    exe=out/'marked-root-copies'
    run(['g++','-O3','-std=c++20','-Wall','-Wextra','-Werror',str(here/'marked_root_copies.cpp'),'-o',str(exe)])
    records,first,remaining,second=[out/k for k in ('original.tsv','earlier.tsv','remaining.tsv','representatives.tsv')]
    with records.open('w') as target:run([sys.executable,str(here/'marked_root_inputs.py'),str(work),d],stdout=target)
    with records.open() as inp,first.open('w') as target:run([str(exe),str(args.node_budget),'earlier'],stdin=inp,stdout=target)
    covered={tuple(map(int,r.split()[1:3])) for r in first.read_text().splitlines() if r.startswith('C ')}
    active=[]
    for line in records.read_text().splitlines():
        head,*vals=line.split()
        if head=='G' and tuple(map(int,vals[2:4])) not in covered:active.append(tuple(map(int,vals)))
    with remaining.open('w') as target:
        for line in sorted(active):print(*line,file=target)
    with remaining.open() as inp,second.open('w') as target:run([str(exe),str(args.node_budget)],stdin=inp,stdout=target)
    run([sys.executable,str(here/'verify_marked_copies.py'),str(work),d,str(first),str(second),str(out/'verified.json')])
if __name__=='__main__':main()

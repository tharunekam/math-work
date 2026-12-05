"""All-input Pell projection on small-parameter specializations with an explicit retry record."""
from argparse import ArgumentParser
from math import prod
from pathlib import Path
import json
import subprocess
import sys

from specialize import family
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'signature/prerequisites'))
from follow import search

def compute(name,k):
    abc,known=family(name,k)
    row=search(abc,10**100,200000)
    if row['status']=='completed':
        marks={x:y for x,y in row['marks']}
        assert set(known)<=marks.keys()
        assert all(0<x<=10**100 and y*y==prod(1+a*x for a in abc) for x,y in marks.items())
    return dict(family=name,k=k,**row)

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--one',nargs=2)
    parser.add_argument('--ceiling',type=int)
    parser.add_argument('--lower',type=int,default=2)
    parser.add_argument('--seconds',type=int,default=8)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    if args.one:
        print(json.dumps(compute(args.one[0],int(args.one[1]))));sys.exit(0)
    assert args.ceiling and args.output
    with args.output.open('w') as out:
        for name,start in [('sadowski',2),('andrasek',3)]:
            for k in range(max(start,args.lower),args.ceiling+1):
                try:
                    p=subprocess.run([sys.executable,'-B',__file__,'--one',name,str(k)],text=True,capture_output=True,timeout=args.seconds,check=True)
                    record=json.loads(p.stdout)
                except subprocess.TimeoutExpired:
                    record=dict(family=name,k=k,status='time_limit',seconds=args.seconds)
                out.write(json.dumps(record,separators=(',',':'))+'\n');out.flush()
                if len(record.get('marks',[]))>=6:
                    (args.output.parent/f'six-pell-{name}-{k}.json').write_text(json.dumps(record,indent=2)+'\n')

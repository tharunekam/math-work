"""Generate temporary exact scalar histograms for the corridor count experiment."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from pathlib import Path
import argparse
import subprocess


def widths_for(h):
    base={4*(h-1)-1,4*(h-1)+1,4*(h-1)+5,(41*h)//10-2,(41*h)//10,(41*h)//10+2}
    dedicated={16:range(60,67),20:range(78,84),30:range(119,126)}
    return sorted(base.union(dedicated.get(h,())))


HEIGHTS=[*range(7,17),20,30,50,75,100]


def prices(mode):
    base={F(a,d) for d in range(2,17) for a in range(1,d) if d<=8*a<=7*d}
    if mode=='refined':
        low={F(d-1,2*d) for d in (17,19,21,25,31,41,51,63,79,95)}
        low.update((F(9,20),F(13,28),F(17,36),F(15,32),F(23,48),F(11,24)))
        base.update(low);base.update(1-x for x in low)
    return sorted(base)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('executable',type=Path);p.add_argument('temporary_tables',type=Path)
    p.add_argument('--mode',choices=['basic','refined'],default='refined')
    p.add_argument('--jobs',type=int,default=2)
    args=p.parse_args();p=args.temporary_tables;p.mkdir(exist_ok=True,parents=True)
    required=p/'widths.txt'
    widths=sorted({w for h in HEIGHTS for w in widths_for(h)})
    required.write_text(' '.join(map(str,widths)))
    def compute(x):
        path=p/f'{x.numerator}_{x.denominator}.tsv'
        cmd=[str(args.executable),str(x.numerator),str(x.denominator),
             str(x.denominator*(max(HEIGHTS)-1)),str(required),str(path)]
        subprocess.run(cmd,check=True)
        return path.stat().st_size
    ps=prices(args.mode)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        print(len(ps),'price tables;',sum(pool.map(compute,ps)),'temporary bytes')


if __name__=='__main__':main()

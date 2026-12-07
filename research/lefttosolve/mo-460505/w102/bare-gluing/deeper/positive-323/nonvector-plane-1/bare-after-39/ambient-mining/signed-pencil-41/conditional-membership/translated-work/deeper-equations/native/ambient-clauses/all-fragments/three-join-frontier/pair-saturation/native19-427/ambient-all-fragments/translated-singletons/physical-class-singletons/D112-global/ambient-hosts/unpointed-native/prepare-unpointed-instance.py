"""Encode native obligations without prescribing a point of maximal weight."""
import argparse
import collections
import csv
from pathlib import Path
import struct


def opposite(x):
    return sum((-((x//(3**i))%3)%3)*3**i for i in range(7))


def main():
    parser=argparse.ArgumentParser()
    for name in ("domain","marks","signed","fixed","output"):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    axes=[x for x in range(1,2187) if x<opposite(x)]
    position={x:i for i,x in enumerate(axes)}
    planes=list(struct.iter_unpack("<13H",args.domain.read_bytes()))
    by_mark=collections.defaultdict(set)
    with args.marks.open() as f:
        for row in csv.DictReader(f,delimiter="\t"):
            by_mark[int(row["host"]),int(row["quad"])].add(int(row["group"]))
    groups=sorted(set.union(*by_mark.values()))
    if len(groups)!=37:raise ValueError("incomplete native group catalogue")
    shorts=set()
    for source in (args.signed,args.fixed):
        for row in source.read_text().splitlines():
            point,value=map(int,row.split())
            if value==0:shorts.add(position[point])
    with args.output.open("w") as f:
        print(*axes,file=f)
        print(len(shorts),*sorted(shorts),file=f)
        print(len(by_mark),file=f)
        for (host,quad),g in sorted(by_mark.items()):
            mask=sum(1<<groups.index(i) for i in g)
            print(host,quad,mask,*planes[host],file=f)


if __name__=="__main__":main()

"""Encode a checked six-site priority ordering into 64-root Lean blocks."""
import argparse
import hashlib
from pathlib import Path


def generate(order, output, models):
    entries = [line.split() for line in models.read_text().splitlines()]
    ids = [int(r) for r in order.read_text().splitlines()]
    if len(ids)!=4925 or len(set(ids))!=len(ids) or any(not 0<=i<len(entries) or entries[i][2]!='6' for i in ids):
        raise ValueError('invalid six-site rank ordering')
    rank = [len(entries)]*len(entries)
    for i,r in enumerate(ids):
        rank[r]=i
    if max(rank)>=8192:
        raise ValueError('the packed table supports thirteen-bit ranks')
    blocks = [sum(value<<(13*j) for j,value in enumerate(rank[start:start+64]))
              for start in range(0,len(rank),64)]
    lines = ['module','public import ProjectionRankDescent','public section',
             'namespace Erdos132.Coverage.RankedSix','open Erdos132.Coverage.Catalogue',
             '@[expose] def block : Nat → Nat']
    lines.extend(f'  | {i} => {word}' for i,word in enumerate(blocks))
    lines.extend(['  | _ => 0', '@[expose] def rank (i : Id) : Nat := ((block (i.val / 64)) >>> (13 * (i.val % 64))) % 8192',
                  'end Erdos132.Coverage.RankedSix'])
    output.write_text('\n'.join(lines)+'\n')
    print(hashlib.sha256(output.read_bytes()).hexdigest(),output.name)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('order',type=Path);p.add_argument('output',type=Path)
    a=p.parse_args()
    generate(a.order,a.output,Path(__file__).with_name('models.tsv'))

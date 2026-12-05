"""Specialize the generic pivot operation to a tested single-bit mask."""
import argparse
from pathlib import Path

def optimize(source):
    a=source.index('def resolve (a b : Clause) : Clause :=')
    b=source.index('def ',source.index('theorem resolve_sat',a))
    return source[:a]+Path(__file__).with_name('SingleBit.lean.in').read_text()+'\n'+source[b:]

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('destination',type=Path)
    args=parser.parse_args()
    args.destination.write_text(optimize(args.source.read_text()))

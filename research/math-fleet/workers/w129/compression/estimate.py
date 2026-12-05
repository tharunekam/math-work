"""Estimate storage of an explicit LRAT with clause structure and common subsequences preserved."""
import argparse
from array import array
import bz2
from collections import Counter
import gzip
import json
import lzma
from pathlib import Path
import sys
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'lean'))
from assemble import read_certificate


def vbyte(a):
    out=bytearray()
    for x in a:
        while x>127:
            out.append((x & 127)|128); x >>= 7
        out.append(x)
    return bytes(out)


def zig(x):
    return 2*x if x>=0 else -2*x-1


def delta(a):
    return [a[0],*(zig(y-x) for x,y in zip(a,a[1:]))] if a else []


def pieces(a):
    return b''.join(vbyte([len(q),*q]) for q in a)


def measure(b):
    return {'raw':len(b),'deflate':len(zlib.compress(b,9)),'bzip2':len(bz2.compress(b,9)),'lzma':len(lzma.compress(b,preset=6))}


def report(p):
    phys, rows, hints=read_certificate(p)
    n=len(rows)-len(hints)
    print('variables',len(phys),'initial',n,'learned',len(hints),'antecedents',sum(map(len,hints)),flush=True)
    for tag, b in [('physical',vbyte(phys)),('initial',pieces(rows[:n])),('initial-delta',pieces(list(map(delta,rows[:n])))),
                    ('learned',pieces(rows[n:])),('learned-delta',pieces(list(map(delta,rows[n:])))),
                    ('hints',pieces(hints)),('hints-delta',pieces(list(map(delta,hints))))]:
        print(tag,measure(b),flush=True)

if __name__ == '__main__':
    report(Path(sys.argv[1]))

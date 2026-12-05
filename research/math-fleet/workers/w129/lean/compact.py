"""Replace LRAT hint tables with deterministic bounded unit search."""
from pathlib import Path
import argparse
import re
from assemble import HERE, TARGET, read_certificate, shards


def replace_shards(source, n, last):
    start=source.index('set_option maxRecDepth 100000 in')
    end=source.index('theorem unsat (p',start)
    new,tree=shards(n,last+1,96,False)
    source=source[:start]+new+source[end:]
    source=re.sub(r'\(fun i lo hi => \(joinSlices [^\n]+? i lo \(by omega\)\)',
                  f'(fun i lo hi => {tree} i lo (by omega))',source)
    return source


def compact(source,certificate):
    atoms,rows,hints=read_certificate(certificate)
    n=len(rows)-len(hints)
    assert max(map(len,rows)) < 64
    start=source.index('def reason0 :')
    stop=source.index('def rowOK (')
    search=(HERE/'HintSearch.lean.in').read_text().replace('ROWS',str(len(rows))).replace('LITERALS',str(2*len(atoms)))
    source=source[:start]+'def db (i : Nat) := litList i\n'+search+'\n'+source[stop:]
    return replace_shards(source,n,len(rows)-1)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('explicit_source',type=Path)
    parser.add_argument('certificate',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    src=compact(args.explicit_source.read_text(),args.certificate)
    args.output.write_text(src)
    print(len(src.encode()),'bytes')

"""Build W140's eight-row pooled Lean source from its explicit proof and positive RUP certificate."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import gzip

from encoding import ar, table, paths, book, node_tree, revbits, coded, codebits, reslice
from inputs import original

EXPECTED = {
    'direct': '56a41dafc4b59f3458c1afb73d3f33175795c13b8e8a0fc92cc3f36d831751c3',
    'cnf': 'd1939135d1676b9ff8f9244835f07ae21abd5bba9b851310dc0846d5adc47ffb',
    'lrat': '40a73c12b2810015ce5662f74ae5eac5f59c4a562e7c219d2c676becbd667987',
    'output': 'b3b073796322ef00f9318a100e95cfe28209018cee61a3c1894e25813b377dc7',
}


def require_digest(data, key):
    if sha256(data).hexdigest() != EXPECTED[key]:
        raise ValueError('Unexpected SHA-256 for ' + key)


def encode_set(values):
    _, width = coded(values)
    return 16 * codebits(values, width) + width


def numeric_rules(cnf, selected, clauses):
    offsets, masks = [], []
    for i in range(0, len(selected), 32):
        group = selected[i:i+32]
        offsets.append(group[0])
        masks.append(sum(1 << (j-group[0]) for j in group))
    pairs = list(combinations(range(16), 2))
    starts = []
    end = 26936
    for a, b in pairs:
        starts.append(end)
        n = b-a-1
        end += 2+n+2*comb(n,2)+comb(n,3)
    if end != 35744:
        raise ValueError('Unexpected endpoint universe')
    used = sorted({abs(v) for c in clauses for v in c})
    dense = {v:i for i,v in enumerate(used)}
    groups = [sum(dense.get(i+j+1, 0) << (10*j) for j in range(32)) for i in range(0,1040,32)]
    triples = list(combinations(range(16),3))
    units = []
    for line in cnf.decode().splitlines()[-7:]:
        literal, terminator = map(int, line.split())
        if terminator != 0: raise ValueError('Malformed fixed unit')
        a,b,c = triples[abs(literal)-1]
        units.append(a+16*b+256*c+4096*(literal>0))
    return table('baseMask', masks,64) + [
        ar('baseOff',offsets), ar('binomials',[comb(n,k) for n in range(17) for k in range(7)]),
        ar('pairStarts',starts), ar('packedPair',[a+16*b for a,b in pairs]),
        ar('ruleUnits',units), ar('denseGroups',groups)]


def numeric_literals(rows):
    _, buckets, stats, streams = paths(rows)
    splits = {n:book(c) for n,c in stats.items()}
    divide = [node_tree(splits[n]) if n in splits else 0 for n in range(max(stats)+1)]
    starts, stops, offsets, pages = [], [], [], []
    code = 0
    for depth in range(max(buckets)+1):
        code *= 2
        ids = sorted(buckets.get(depth, []))
        starts.append(code)
        code += len(ids)
        stops.append(code)
        offsets.append(len(pages))
        pages.extend(encode_set(ids[i:i+32]) for i in range(0,len(ids),32))
    words = []
    for row, stream in zip(rows, streams):
        if len(row) >= 64 or len(set(row)) != len(row):
            raise ValueError('Unsupported learned clause')
        word = 1
        for count, left in reversed(stream):
            width,value = splits[count][left]
            word = (word << width) + revbits(value, width)
        words.append((word << 6)+len(row))
    return table('litCode',words,32)+table('litSymbol',pages,32)+[
        ar('literalStarts',starts),ar('literalStops',stops),ar('literalOffsets',offsets),ar('literalDivides',divide)]


def main(args):
    direct = args.direct.read_bytes()
    cnf = args.cnf.read_bytes()
    trace = gzip.decompress(args.trace.read_bytes())
    for data,key in [(direct,'direct'),(cnf,'cnf'),(trace,'lrat')]: require_digest(data,key)
    ids, clauses, rows, b = original(args.cnf,args.trace)
    pos = {j:i for i,j in enumerate(ids)}
    hints = []
    for line in trace.splitlines():
        values = [int(z) for z in line.split()]
        cut = values.index(0,1)
        hints.append([pos[j] for j in values[cut+1:-1]])
    pools = [sorted({j for hs in hints[i:i+8] for j in hs}) for i in range(0,len(hints),8)]
    replacement = (Path(__file__).parent/'Replay.lean.in').read_text()
    for name, lines in [('RULES',numeric_rules(cnf,[i-1 for i in ids[:b]],clauses)),
                        ('LITERALS',numeric_literals(rows[b:])),
                        ('POOLS',table('cache',[encode_set(p) for p in pools],32))]:
        marker = '@@'+name+'@@'
        if replacement.count(marker) != 1: raise ValueError('Missing template marker '+name)
        replacement = replacement.replace(marker,'\n'.join(lines))
    src = direct.decode()
    a = src.index('def lit0 :')
    e = src.index('def rowOK (',a)
    output = reslice(src[:a]+replacement+src[e:],144).encode()
    require_digest(output,'output')
    args.output.write_bytes(output)
    print(f'{len(output)} bytes, sha256 {EXPECTED["output"]}')


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for name in ['direct','cnf','trace','output']: p.add_argument(name,type=Path)
    main(p.parse_args())

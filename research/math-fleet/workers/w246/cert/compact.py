"""Generate a size-bounded W93 candidate with W140's independently replayed pool decoder."""
import argparse
import json
from pathlib import Path
import re
import sys
from itertools import combinations
from math import comb
from render import HERE, ROOT, load, data, digest, PINS

PORTABLE = ROOT / 'w140-h4-r1-h1/opt/reproduce'
sys.path.insert(0, str(PORTABLE))
from encoding import ar, table, reslice
from build import numeric_literals, encode_set
from verify import learned_rows
from inputs import chunks
FAST = ROOT / 'geometry-h1/fast-rup'
sys.path.insert(0, str(FAST))
from base_offsets import packed_ids, decode
from clean_bridge import prune
from geometry_words import pack, fixed


def decode_pools(source,count):
    group = int(re.search(r'poolValues \(off / (\d+)\)',source)[1])
    pools = []
    for word in chunks(source,'cache',(count+group-1)//group,32):
        width=word%16
        x=word>>4
        off=0
        row=[]
        while x>1:
            rem=x%(1<<width)
            y=x>>width
            if y==0: raise ValueError('Invalid gap code')
            z=(y&-y).bit_length()-1
            y>>=z+1
            item=off+((2**z+y%(2**z)-1)<<width)+rem
            row.append(item)
            off=item+1
            x=y>>z
        if x!=1: raise ValueError('Missing pool terminator')
        pools.append(row)
    return pools


def rules(d):
    ids = [j-1 for j in d['ids']]
    g = min((12, 16, 20, 24, 32), key=lambda n:sum(map(len, packed_ids(ids, n, 32))))
    frames, reader = packed_ids(ids, g, 32)
    pairs = list(combinations(range(16), 2))
    starts = []
    end = 26936
    for a,b in pairs:
        starts.append(end)
        n = b-a-1
        end += 2+n+2*comb(n,2)+comb(n,3)
    assert end == 35744
    mapping = {phys:i for i,phys in enumerate(d['codes'])}
    dense = [mapping.get(256*a+16*b+c+4096*(k=='auxiliary'),0) for k,a,b,c in d['variables']]
    group = [sum(v<<(10*j) for j,v in enumerate(dense[i:i+32])) for i in range(0,len(dense),32)]
    units = [a+16*b+256*c+4096*t for a,b,c,t in PINS]
    return frames + '\n'.join([ar('binomials',[comb(n,k) for n in range(17) for k in range(7)]),
            ar('pairStarts',starts),ar('packedPair',[a+16*b for a,b in pairs]),ar('ruleUnits',units),
            ar('denseGroups',group)])+'\n\n'+ reader


def make(d, src, group):
    b = len(d['ids'])
    h = d['hints']
    sets = [sorted(set().union(*map(set,h[i:i+group]))) for i in range(0,len(h),group)]
    template=(PORTABLE/'Replay.lean.in').read_text()
    template=template.replace('7615',str(b)).replace('poolValues (off / 8)',f'poolValues (off / {group})')
    sub=rules(d)+template[template.index('def chooseSmall'):]
    sub=sub.replace('@@LITERALS@@','\n'.join(numeric_literals(d['literals'][b:])))
    sub=sub.replace('@@POOLS@@','\n'.join(table('cache',[encode_set(p) for p in sets],32)))
    a=src.index('def lit0 :')
    z=src.index('def rowOK (',a)
    out=pack(prune(reslice(src[:a]+sub+src[z:],96)))
    assert decode(out,b)==[i-1 for i in d['ids']]
    assert fixed(out,'physical',len(d['codes']),16)==d['codes']
    assert [sorted(row) for row in learned_rows(out,len(h))]==[sorted(row) for row in d['literals'][b:]]
    assert decode_pools(out,len(h))==sets
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('trace',type=Path);p.add_argument('direct',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--group',type=int,default=4)
    a=p.parse_args()
    d=data(a.trace)
    txt=make(d,a.direct.read_text(),a.group)
    a.output.write_text(txt)
    print(json.dumps(dict(source=a.output.name, bytes=len(txt.encode()),sha256=digest(txt.encode()),group=a.group,
                          checked_geometry_ids=len(d['ids']),decoded_learned_and_pools=len(d['hints'])),indent=2))

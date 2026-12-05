import argparse
from collections import Counter, defaultdict
from pathlib import Path
import sys
import lzma
import zlib
from estimate import pieces, vbyte, read_certificate

def diff(a):
    return [y-x for x,y in zip((-1,*a),a)]

def report(tag,rows):
    b=pieces(rows)
    print(tag,len(b),len(zlib.compress(b,9)),len(lzma.compress(b,preset=4)),flush=True)

if __name__=='__main__':
    _,clauses,hints=read_certificate(Path(sys.argv[1]))
    used=sorted(set(i for h in hints for i in h))
    counts=Counter(i for h in hints for i in h)
    first={i:n for n,i in enumerate(dict.fromkeys(v for row in hints for v in row))}
    remaps={'natural':{v:v for v in used}, 'first':first, 'freq':{v:i for i,(v,_) in enumerate(counts.most_common())}}
    for tag,m in remaps.items():
        hs=[set(m[j] for j in h) for h in hints]
        sortedrows=[diff(sorted(h)) for h in hs]
        report(tag,sortedrows)
        # Pick an earlier row with similar support. The symmetric difference determines the exact set.
        for window in [12,128]:
            encoded=[]
            for i,ids in enumerate(hs):
                options=[(ids,0)]+[(ids^hs[i-j],j) for j in range(1,min(i,window)+1)]
                cost,entry=min(((len(vbyte(diff(sorted(s))))+1,[d]+diff(sorted(s))) for s,d in options),key=lambda x:x[0])
                encoded.append(entry)
            report(tag+'-xor'+str(window),encoded)

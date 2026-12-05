"""Produce 150 direct and mirrored literal masks with kernel certification of every set bit."""
from itertools import combinations
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent

def generate(tree):
    nodes=tree['nodes'];ts=list(combinations(range(16),3))
    def literal(x):
        a,b,c=ts[abs(x)-1];return (a*256+b*16+c)*2+int(x>0)
    def other(x):
        a,b,c=ts[abs(x)-1];return ((15-c)*256+(15-b)*16+15-a)*2+int(x<0)
    terms={y for r in nodes.values() if r['status']=='solved' for x in r['units'] for y in (literal(x),other(x))}
    keys=sorted(terms);ds=[0]*len(nodes);rs=[0]*len(nodes)
    for n,r in nodes.items():
        if r['status']=='solved':
            i=int(n[1:]);ds[i]=sum(1<<keys.index(literal(x)) for x in r['units'])
            rs[i]=sum(1<<keys.index(other(x)) for x in r['units'])
    def arr(name,xs):return 'def '+name+' : Array Nat := #['+','.join(map(hex,xs))+']\n'
    return arr('symbols',keys)+arr('directMasks',ds)+arr('reversedMasks',rs)+(HERE/'FastCover.lean.in').read_text()

if __name__=='__main__':
    import sys
    p,q=map(Path,sys.argv[1:]);q.write_text('import CoverBase\nnamespace W40FullCover\nopen W40Reflection W40PairData\n'+generate(json.loads(p.read_bytes()))+'end W40FullCover\n')

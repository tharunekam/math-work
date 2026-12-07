"""Apply rank bounds to the nine-direction binary translation packings."""
from functools import cache
from pathlib import Path
import importlib.util
import json
import sys

here=Path(__file__).resolve().parent
source=here.parent/'cyclic-all'
sys.path.insert(0,str(source))
from rank_gluing import Search, mask, points

def blocks(rep):
    return sorted({tuple(sorted(x^t for x in (0,*line))) for line in rep for t in range(32)})

# The general prover includes its own geometric blocks; replace its incidence
# provider by the elementary binary development before constructing any search.
Search.__init__.__globals__['planes']=blocks
class BinarySearch(Search):
    @staticmethod
    def rot(word,shift):
        # Permute 2^5 occupancy bits via the xor-translation generators.
        if shift&1:word=((word&0x55555555)<<1)|((word>>1)&0x55555555)
        if shift&2:word=((word&0x33333333)<<2)|((word>>2)&0x33333333)
        if shift&4:word=((word&0x0f0f0f0f)<<4)|((word>>4)&0x0f0f0f0f)
        if shift&8:word=((word&0x00ff00ff)<<8)|((word>>8)&0x00ff00ff)
        if shift&16:word=((word&0x0000ffff)<<16)|(word>>16)
        return word
def main():
    rec=json.loads((here/'binary-partial-spreads.json').read_bytes())
    for row in rec['GL_classes']:
        s=BinarySearch(row['binary_lines']);s.add6()
        i=s.traverse()
        if i is None:
            r5=s.prep5()
            print('class',row['id'],'joining rank5 pairs',len(r5),flush=True)
            s.join5(r5);i=s.traverse()
        if i is None:
            print('unresolved',row['id'],flush=True);continue
        p=s.export(i)
        obj={'class':row['id'],'binary_lines':row['binary_lines'],**p}
        f=here/f'rank-{row["id"]}.json'
        f.write_text(json.dumps(obj,separators=(',',':'))+'\n')
        print('class',row['id'],'proved',len(p['full_blocks']),'blocks',len(p['nodes']),'nodes',flush=True)
if __name__=='__main__':main()

"""Regenerate and compare the physical rank-14 classification tree in the Lean source."""
from pathlib import Path
from functools import lru_cache
from hashlib import sha256
import re

here = Path(__file__).resolve().parent
parent = here.parent.parent
source, = parent.glob('Erdos142*.lean')
assert sha256(source.read_bytes()).hexdigest() == '9fe4bd786992761497d9c4525c518547b44e7f0f820813d0caec323cfc5f2fdd'
page, = (x for x in source.read_text().splitlines() if x.startswith('private def page (i'))
pages = [int(x,16) for x in re.findall(r'0x([0-9a-fA-F]+)',page)]
small = bytes((pages[i//128]>>(12*(i%128)))%16 for i in range(4096))
assert sha256(small).hexdigest() == 'b3c0ddf1cc8a35fbc32ecef13a9f91d365fde3b0910be4dcb3f533c864da9ce1'
layouts = ((11,12),(12,11),(5,12,6),(6,12,5),(8,8,7),(11,11,1),(12,10,1),(10,12,1),(5,12,5,1))

@lru_cache(None)
def cap(w):
    best = 13 if w < 1<<22 else 14
    for layout in layouts:
        x, total = w, 0
        for k in layout:
            total += small[x&((1<<k)-1)]
            x >>= k
        best = min(best,total)
    return best

@lru_cache(None)
def allowed(w):
    banned = 0
    for d in range(1,8):
        banned |= ((w>>d)&(w>>(2*d))&(w>>(3*d))) | ((w<<d)&(w>>d)&(w>>(2*d)))
        banned |= ((w<<(2*d))&(w<<d)&(w>>d)) | ((w<<(3*d))&(w<<(2*d))&(w<<d))
    return ((1<<23)-1)&~banned

masks = []
def tree(on,off):
    pool = allowed(on)&~off
    if cap(pool)<14:
        return '.discard'
    if on==pool:
        masks.append(on)
        return '.finish'
    sites = [i for i in range(23) if ((pool&~on)>>i)&1]
    def order(i):
        included = allowed(on|(1<<i))&~off
        after = int(cap(pool&~(1<<i))>=14) + int(cap(included)>=14)
        return after,included.bit_count(),abs(i-11),i
    i = min(sites,key=order)
    no = tree(on,off|(1<<i))
    yes = tree(on|(1<<i),off)
    return f'(.branch {i} {no} {yes})'

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable Python assertions')
    result = tree(0,0)
    assert result.count('.branch')==484 and result.count('.discard')==473 and result.count('.finish')==12
    assert sorted(masks)==[6003255,6003259,7033703,7220461,7452855,7461431,7562603,7576119,7744743,7744749,7744967,7769799]
    assert ('def certificate : Tree := '+result+'\n') in (here/'Rank14PhysicalCover.lean').read_text()
    print('969 nodes, 473 capacity rejections, and all twelve terminal suffixes match the Lean tree.')

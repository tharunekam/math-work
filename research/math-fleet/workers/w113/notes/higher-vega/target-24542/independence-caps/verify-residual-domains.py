"""Reconstruct all 65,536 masks and check all positive maps used for both independence ranges."""
from pathlib import Path
import hashlib,json
here=Path(__file__).resolve().parent
notes=here.parent.parent
def pinned(relative,digest):
    raw=(notes/relative).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==digest
    return json.loads(raw)
old=pinned('bispo-domains/bispo-domains.json','a64604599d272f4a94eed2faa58c997758db1516b8e8ca6496882943673e10ae')
order=pinned('residual-homomorphism-order/homomorphisms.json','6a53dc7aca3036e61332405b807b3c267701262230c2173f77d5c3ad4a98b858')
domains=old['original_vega13_domains']+[record['mask']for record in old['bispo_domains']]
remaining=[m for m in range(65536)if not any(m&~D==0 for D in domains)]
assert remaining==old['remaining']==order['supports'] and len(remaining)==108
def adjacent(i,j):
    if i>j:i,j=j,i
    if i==j:return False
    if j<8:return 3<=j-i<=5
    if i<8:return j<14 and (j-8)%3==i//3
    if j<14:return j-i in (1,5)
    return (i-8)%2==j-14 if i<14 else (i,j)==(14,15)
edges=[(i,j)for i in range(16)for j in range(i)if adjacent(i,j)]
assert len(edges)==41
groups={}
for target in (22526,24542):
    t=remaining.index(target);hosts=[]
    for i,source in enumerate(remaining):
        word=order['cells'][i][t]
        if word is None:continue
        assert len(word)==16
        sites=[j for j in range(16)if source>>j&1]
        assert all((word[j]=='-')==(j not in sites)for j in range(16))
        image={j:int(word[j],16)for j in sites}
        assert set(image.values())=={j for j in range(16)if target>>j&1}
        assert all(adjacent(image[a],image[b])for a,b in edges if a in image and b in image)
        hosts.append(source)
    groups[target]=hosts
assert not set(groups[22526])&set(groups[24542])
covered=set(groups[22526])|set(groups[24542]);assert len(covered)==45
assert len(groups[22526])==20 and len(groups[24542])==25
print(json.dumps({'all_masks':65536,'earlier_unrestricted':65536-len(remaining),
 'additional_sources':groups,'union':65536-len(remaining)+len(covered),
 'outside_this_cover':sorted(set(remaining)-covered)},separators=(',',':')))

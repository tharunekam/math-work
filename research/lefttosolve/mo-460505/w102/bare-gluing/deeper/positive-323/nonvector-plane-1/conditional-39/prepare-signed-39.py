"""Build signed partial Steiner data from the original Bose specification and five certified masks."""
from pathlib import Path
import hashlib, json, zlib, base64, sys
case, short_dir, sixth, out = map(Path,sys.argv[1:])
out.mkdir(exist_ok=True, parents=True)
q = json.loads((case/'signed-input-39.json').read_bytes())
arrows = json.loads((case/'conditional-39-implications.json').read_bytes())
def add(x,y):
    if not (x or y):return 0
    return (x+y)%3+3*add(x//3,y//3)
def rep(x):return min(x,add(x,x))
def enc(row):
    a=0
    for x in row:a=3*a+x
    return a
rec=q['catalogue']
bose=[enc(row+[p]) for row in rec['rows'] for p in range(3)]
def xyz(i,offset):return enc(rec['rows'][i]+[(rec['phases'][i]+offset)%3])
dic={1:0}
for i,j,k in rec['specification']:
    pts=xyz(i,0),xyz(j,0),xyz(k,1)
    s=add(add(*pts[:2]),pts[2])
    for i,x in enumerate(pts):
        for y in pts[:i]:
            r=rep(add(x,add(y,y)))
            assert dic.setdefault(r,s)==s
assert len(dic)==109
unary=set(q['certified_nonshort'])|{d for d,s in dic.items()if s}|{rep(s)for s in dic.values()if s}
root,eligible=q['required_points'],q['eligible_points']
assert len(set(root+eligible))==17+642
groups=[root,eligible, sorted(unary),[v for e in sorted(dic.items())for v in e],[v for x,ys in arrows.items()for y in ys for v in (int(x),y)],bose]
(out/'data.txt').write_text(''.join(' '.join(map(str,[len(g)]+g))+'\n'for g in groups))
union=bytearray((2187*2187+7)//8)
for file in [short_dir/(n+'-forbidden-sums.json') for n in ('nonvector','bose','pencil','symmetric','implication')]+[sixth]:
    j=json.loads(file.read_bytes())
    mask=zlib.decompress(base64.b64decode(j['bitmask_zlib_base64']))
    assert len(mask)==len(union) and hashlib.sha256(mask).hexdigest()==j['bitmask_sha256']
    union[:]=bytes(a|b for a,b in zip(union,mask))
for d,t in q['supplemental_cells']:
    v=2187*d+t
    union[v//8]|=1<<(v%8)
assert sum(v.bit_count()for v in union)>=394517
(out/'forbid.bin').write_bytes(union)

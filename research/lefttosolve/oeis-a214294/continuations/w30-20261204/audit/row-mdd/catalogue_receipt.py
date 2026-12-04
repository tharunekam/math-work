"""Recheck unconditional 3/4-hole and independent direct 2-hole enumeration outputs."""
from pathlib import Path
from collections import Counter
import hashlib,json,re
base=Path('output')
def digest(x):return hashlib.sha256(x).hexdigest()
def main():
    b=(base/'q3443-no-input-corners.tsv').read_bytes()
    rows=[tuple(map(int,line.split())) for line in b.splitlines()]
    assert rows==sorted(set(rows)) and all(x[0]==len(x)-1 and list(x[1:])==sorted(set(x[1:])) for x in rows)
    packs={n:[bytes(x[1:]) for x in rows if x[0]==n] for n in range(5)}
    old=Path('q2552-native/projections-17.json').read_bytes()
    assert digest(old)=='cdbf623e1a51a443b6cd7748872453d7c71ce8bd5762ee70a074bbee445ca845'
    archive=[bytes(16*(v//64)+v%64 for v in e) for e in json.loads(old)
             if len(e)==3 and all(v//64<16 and v%64<16 for v in e)]
    assert packs[3]==sorted(archive)
    assert digest(b''.join(packs[4]))=='15a5729664a34ba37f9760db1a0ce01fbaf947bd1e22a1295c376d1db102cd03'
    assert [len(v) for v in packs.values()]==[0,0,4,554,29451]
    levels=[]
    for l in (base/'q3443-no-input-prefix.log').read_text().splitlines():
        m=re.fullmatch(r'SIDE (\d+) tries ([\d ]+) keeps ([\d ]+) local (\d+) dfs (\d+)',l);assert m
        k,tr,ke,local,dfs=m.groups()
        levels.append(dict(side=int(k),attempted=list(map(int,tr.split())),retained=list(map(int,ke.split())),
                           independent_tests=int(local),physical_nodes=int(dfs)))
    assert [x['side'] for x in levels]==[3,5,7,9,11,13,15,17]
    direct_cover=(base/'q2552-direct-cover.tsv').read_bytes()
    assert digest(direct_cover)=='56f79a7f3609358a70ce2a249e58ba15f19e1d2010d9e6c93f58ef33c2fc8e54'
    covers=[list(map(int,l.split())) for l in (base/'q2552-direct-cover.log').read_text().splitlines()]
    data=dict(q3443=dict(initial='empty projection, no cuts or catalogues',levels=levels,
             clear_axis17=True,triples_sorted_sha256=digest(b''.join(packs[3])),
             frozen_triple_order_sha256=digest(b''.join(archive)),
             quad_sorted_sha256=digest(b''.join(packs[4])),full_tsv_sha256=digest(b)),
             q2552=dict(corners=covers,dfs_nodes=sum(x[2] for x in covers),physical_tile_families=sum(x[3] for x in covers),
             distinct_signatures=sum(1 for _ in direct_cover.splitlines()),signature_sha256=digest(direct_cover)))
    (base/'direct-corner-recheck.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data['q2552']))
if __name__=='__main__':main()

# Reproduction receipt

Executed with Python 3.13.5, NumPy 2.3.5, and g++ (Debian 14.2.0-19) 14.2.0. Work in this directory. All sources and the input were individually fetched back by exact publication commit and their Git blob IDs matched the executed local bytes.

```sh
python - <<'PY'
import json
with open('single.in','w') as out:
    for L,Y,K,H in json.load(open('four-classes.json')):
        print(*(L+Y+K+sum(H,[])),file=out)
PY
g++ -O3 -std=c++20 close_tight.cpp -o close_tight
./close_tight < single.in > close_tight_cpp.log
OPENBLAS_NUM_THREADS=1 python close_tight.py > close_tight.log
python - <<'PY'
import ast,re
s=[]
for l in open('close_tight.log'):
    m=re.match(r'(\d+) (\d+) (\d+) (\d+) (\{.*?\}) (\d+) (\d+) (\[.*\])',l)
    r,p,n,c,stats,mx,mn,ex=m.groups()
    stats=ast.literal_eval(stats);ex=ast.literal_eval(ex)
    s.append(' '.join(map(str,[r,p,n,c,stats['cap/ownership'],stats['fibre'],stats['eligible subsets'],stats['host capacity'],mx,mn,stats['survive'],*[x[0] for x in ex]])))
open('close_tight_normalized.log','w').write('\n'.join(s)+'\n')
PY
cmp close_tight_normalized.log close_tight_cpp.log
cmp close_tight_cpp.log verified-census.log
```

Both independent verifiers and the local log comparison completed with exit 0. The published verified-census.log has the exact same local Git blob and SHA256 as both normalized logs. The input conversion regenerates identical bytes to the executed single.in.

| File | SHA256 | Publication commit | Read-back Git blob |
|---|---|---|---|
| four-classes.json | bd69c4c03b71bd22e81bac4fac0a4e942737d45d8e76d32f5341f6276e382fbc | ec7891380c538fa3fcffee8bdfa25b270c2860b8 | 6a6fbb793a6991a099b3a115264314087b29f12f |
| close_tight.py | 8d42674d1d1a227707c38d2b8e5bbbda48bdc6ce76fa1b9491e470b04cb24929 | a46216837986b9c628da9f437197fc310c55c548 | 16d98a7b4e80e38f1763367b2eb0538026baa1c6 |
| close_tight.cpp | 2457d3ab1987e3ef46d5b2ae8b27050b76f90a235d7ad6ee38f70ddc64aff5a7 | eca2ddb3a6a3cc3a5e9b95f140077764b2fe25bf | 62e25429f924ba6800264be2c6cd09a78dbdfd93 |
| verified-census.log | 7965f45a53c52318d3a0c6e013e08f47a32c8f5f5cf1addab2008d68cfd04bf9 | bd4c028c6b8aa3a51afd3a4dcbf8121ed38b6a11 | 65daaa92eb4587130e956e3c66e841d109adb093 |

Derived single.in SHA256 091b470e253140f3ea2606d073fd668ce7520180b748debbf3d8ba7201661cd2. Raw Python stdout SHA256 c9debde9d0d426ad0292914a037a01a26a74a2f5c486678ca5b0f42b0472dd74. Proof: 63a37102769820464888f61e3fa45b885a83dae9.

Next mathematical frontier: for these ten anchor cases, keep only the 54 exact masks (empty/singleton in H). Complete their exterior configurations with at least sixteen of the seventeen additional T outside H, or derive stronger independent obstructions. The other anchor cases retain their prior constraints. These results are necessary conditional constraints, not complete constructions or a root theorem. No live signed interval or fleet registry was changed.

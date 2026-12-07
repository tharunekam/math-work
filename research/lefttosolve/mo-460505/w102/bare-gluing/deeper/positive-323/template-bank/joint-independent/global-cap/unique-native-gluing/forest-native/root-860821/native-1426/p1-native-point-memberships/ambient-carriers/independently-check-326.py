"""Check each recorded disjunction leaf against the materialized native signed tables."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import base64, hashlib, json, struct, zlib
from importlib.machinery import SourceFileLoader

geom=SourceFileLoader('g','strip-native-holes.py').load_module()
N=2187
read=geom.read
sec=lru_cache(None)(lambda a,b: (geom.rep(geom.add(a,b)),geom.rep(geom.add(a,b,-1))))
rows={}; supplied=defaultdict(list)
raw=Path('/tmp/w102-jointaudit-1426-exact/rows.tsv').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='0f89bfad59ac44df85e3bc7845be4434a4400d5cc3eefda544e1ddfa58c42df3'
for line in raw.splitlines():
    m,i,*flat=map(int,line.split())
    table=tuple(zip(flat[::2],flat[1::2]));assert len(table)==13
    families=frozenset(geom.orbit(d,t)for d,t in table)
    shorts=frozenset(d for d,t in table if not t)
    assert len(families)==7 and len(shorts)==4
    rows[m,i]=(table, frozenset(d for d,t in table), shorts, families)
    supplied[m].append((m,i))
print('read',len(rows),'complete signed tables',flush=True)
@lru_cache(None)
def secants(shorts):
    return frozenset(x for a,b in combinations(sorted(shorts),2) for x in sec(a,b))
proof=read('conditional-worlds-union.json')
worlds=[tuple(e)for e in proof['worlds']]
empty=[tuple(e[:3])for e in proof['empty_worlds']]
complete=[tuple(e)for e in read('sparse-288.json')]+[(1273,21,t)for t in read('frozen-1273-request.json')['original_native21_ids']]
assert len(complete)==326 and len(set(complete))==326 and sorted(worlds+empty)==sorted(complete)
assert all((m,t)not in rows for _,m,t in empty)
flags=zlib.decompress(base64.b64decode(proof['reason_u8_zlib']))
assert hashlib.sha256(flags).hexdigest()==proof['reason_sha256']
w=len(worlds); keys=proof['newly_rejected_signed_longs']
relevant={c for r,m,t in worlds for a in ((19,r),(m,t),(7,1426))for c in rows[a][3]}|set(keys)
partners=defaultdict(set)
for clause in geom.get_rule_files():
    if len(clause)==2:
        a,b=clause
        if a in relevant:partners[a].add(b)
        if b in relevant:partners[b].add(a)
raw_start=read('../native1426-current/inputs/start.json')
fixed=frozenset(d for d,t in raw_start['signed'] if t==0)
counts=Counter();summary=[]
for ki,k in enumerate(keys):
    arm=frozenset(geom.P.arms(k))|{geom.rep(k%N)}
    no_offer=frozenset(partners[k])
    first=0; tested=0
    for wi,(r,m,t) in enumerate(worlds):
        target=flags[ki*w+wi]
        donors={(7,1426),(19,r),(m,t)}
        source=next((p for p in donors if p[0]==target),None)
        check=[source] if source else supplied[target]
        selected=[rows[p] for p in donors]
        prescribed=frozenset.union(*(j[3] for j in selected),frozenset({k}))
        bad=frozenset.union(*(frozenset(partners[x])for x in prescribed))
        forced=frozenset.union(fixed,*(j[2]for j in selected))
        lines=secants(forced)
        context_bad=bool(bad&prescribed or lines&forced or any(arm&ax and k not in cells for _,ax,_,cells in selected))
        if context_bad:
            counts['inconsistent_prefix_and_candidate']+=1;first+=1;continue
        for p in check:
            table,ax,s,cells=rows[p]
            if ax&arm and k not in cells:reason='candidate intersects on nonshort'
            elif bad&cells:reason='certified two-family exclusion'
            elif any(table!=dt and ((ax&da)-(s&ds)) for dt,da,ds,_ in selected):reason='two hosts share nonshort'
            elif lines&s or secants(s)&forced:reason='three collinear shorts'
            else:raise AssertionError((ki,k,wi,(r,m,t),target,p))
            counts[reason]+=1;tested+=1
    summary.append(dict(key=k,already_conflicting_selected_worlds=first,original_rows_checked=tested))
print('all candidate and native alternatives covered:',summary,dict(counts))
local=read('/tmp/w102-jointaudit-1426-exact/carrier-deficits.json')
base=geom.P.raw(local,'bitmask_zlib_base64','bitmask_sha256')
after=geom.P.extend(base,keys)
geom.P.save('326-independent-replay.json',dict(complete_root_count=326,distinct_mark19=46,empty_native_alternatives=empty,other_root_count=w,evidence=summary,primitive_test_counts=counts,previous=geom.P.sha(base),updated_cells=geom.P.pop(after),bitmask_sha256=geom.P.sha(after),bitmask_zlib_base64=geom.P.pack(after)))

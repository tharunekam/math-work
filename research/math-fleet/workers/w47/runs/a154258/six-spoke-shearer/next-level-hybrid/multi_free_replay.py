"""Run in the staging directory created by restore_next_raw.sh (hybrid inputs).
Copy multi_free_replay.py and multi-free-positive.json there before replay.
Uses the existing raw-incidence solver and independent expanded matching DP.
"""
import json, hashlib
from pathlib import Path
from fractions import Fraction
import hybrid_next_raw as h
from verify_hybrid_next_raw import verify
from final_pair_ecm import ROWS,patch_hybrid
for S,m,old,new,P in ROWS:
 s=frozenset(S);i=int(m==3);v=list(h.R[s]);assert v[i]==new;v[i]=old;h.R[s]=tuple(v)
patch_hybrid(h)
path=Path('multi-free-positive.json')
expected=path.read_bytes()
assert hashlib.sha256(expected).hexdigest()=='327ac26707b19d45077c100ac7b06eba0c9fe8186055a8e3f43704dd03709d5b'
targets=json.loads(expected)
out=[];n=0
for t in targets:
 r=h.solve(t['parity'],tuple(t['U']),tuple(t['free']),t['k'])
 assert Fraction(r['minimum'])>0
 n+=verify(r);out.append(r)
assert n==20 and len(out)==2
assert (json.dumps(out,sort_keys=True,separators=(',',':'))+'\n').encode()==expected
print(n,n*32768)

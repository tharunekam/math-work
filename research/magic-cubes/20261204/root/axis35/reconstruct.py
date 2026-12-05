#!/usr/bin/env python3
"""Recover the byte-exact full completion stdout from the compact count table."""
import hashlib,json,lzma,struct,sys
from pathlib import Path
raw=lzma.decompress(Path(sys.argv[1]).read_bytes())
assert len(raw)==2048*7
rows=[]
for q,(d,e,r) in enumerate(struct.iter_unpack('<IHB',raw),1):
    rows.append({'q':q,'divisors':d,'positive_pairs':6798+e,'old_columns':6798,'eight_distinct':e,'residue_pass':r,'reduced_cube_hits':0,'distinct_hits':0})
result={'strips':3399,'max_common_denominator':2048,'per_denominator':rows,'strip_denominator_pairs':3399*2048}
for k in ('divisors','positive_pairs','old_columns','eight_distinct','residue_pass','reduced_cube_hits','distinct_hits'):
    result[k]=sum(row[k] for row in rows)
result['complete']=True
out=json.dumps(result,separators=(',',':'))+'\n'
assert hashlib.sha256(out.encode()).hexdigest()=='4e12602ba31a1d3860522e806cc97f5176491896c39ee23b59b9e7b0a92b5b62'
sys.stdout.write(out)

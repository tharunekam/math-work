"""Reconcile exactly all possible six-hit models using the earlier maximum-five complete pool receipt."""
from pathlib import Path
import hashlib,json
from math import isqrt
from collections import Counter
d=Path(__file__).resolve().parent
old={int(x.split()[0])for x in (d/'pool.tsv').read_text().splitlines()if int(x.split()[1])}
base={}
for line in (d.parent/'independent-route/join-union-four.tsv').read_text().splitlines():
    a,b,c,n,*xs=map(int,line.split())
    if a==1:base[b,c]=set(xs)
models={};new_records=[];potential_replays=0
for l in (d/'increment.tsv').read_text().splitlines():
    b,c,n,*xs=map(int,l.split());assert 1<b<c and len(set(xs))==n
    for x in xs:assert isqrt(v:=(x+1)*(b*x+1)*(c*x+1))**2==v and not(b in old and c in old and x in old)
    inc=set(xs)
    if b in old and c in old:
        if (b,c)in base:inc|=base[b,c]
        elif n>=2:
            inc|={x for x in old if isqrt(v:=(x+1)*(b*x+1)*(c*x+1))**2==v}
            potential_replays+=1
        else:continue
    if len(inc)>=4:
        models[b,c]=inc
        new_records.append(dict(abc=[1,b,c],xs=sorted(inc),new_entries=xs))
report=dict(exact_increment_records_read=sum(1 for _ in (d/'increment.tsv').open()),old_input_reconciliations=potential_replays,verified_changed_four_plus=len(new_records),count_by_inputs=dict(Counter(len(v)for v in models.values())),six=[q for q in new_records if len(q['xs'])>=6],maximum_confirmed=max([5]+[len(v)for v in models.values()]),square_checks='every emitted incremental and reconciled positive')
(d/'merged-four.json').write_text(json.dumps(new_records,separators=(',',':'))+'\n');(d/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print(report)

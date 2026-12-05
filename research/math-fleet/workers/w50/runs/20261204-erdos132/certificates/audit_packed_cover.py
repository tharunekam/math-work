"""Reconstruct each 13-bit row from the generated Lean and compare the original conflict TSV."""
import argparse,hashlib,json,re
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('source',type=Path);p.add_argument('constraints',type=Path);p.add_argument('cover',type=Path);a=p.parse_args()
s=a.source.read_text();rows=[list(map(int,l.split()))for l in a.constraints.read_text().splitlines()];obj=json.loads(a.cover.read_text());ids=set(obj.get('chosen_ids',obj.get('ids')))
assert set(map(int,re.findall(r'(?m)^  \| (\d+) => true$',s)))==ids
entries=[tuple(map(int,x)) for x in re.findall(r'⟨(\d+), (\d+), (\d+)⟩',s)]
assert len(entries)==len(rows)
for (n,code,chosen),row in zip(entries,rows,strict=True):
    assert n==len(row) and 0<=chosen<n and row[chosen] in ids
    decoded=[]
    for i in range(n):code,c=divmod(code,8192);decoded.append(c)
    assert code==0 and decoded==row
print(f'{len(entries)} exact conflict sets and {sum(map(len,rows))} IDs match the independently decoded Lean source; every chosen occurrence belongs to the declared set of {len(ids)} exclusions')
for path in [a.source,a.constraints,a.cover]:print(path.name,hashlib.sha256(path.read_bytes()).hexdigest())

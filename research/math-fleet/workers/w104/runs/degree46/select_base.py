"""Choose one nonredundant degree-23 restriction from each inverse pair."""
import csv,json,sys
from math import gcd
from pathlib import Path
def inverse_base(m,s):
    M=2**m-1
    inverse=pow(s,-1,M)
    return min((inverse<<j)%M for j in range(m))
def select(path,index,dest,m=23):
    with path.open() as f:
        read=csv.DictReader(f);fields=read.fieldnames;rows={int(r['d']):r for r in read}
    assert all(r['uniformity_or_lower_bound'] in ('2','4') for r in rows.values())
    assert set(rows)=={inverse_base(m,s) for s in rows}
    selected=sorted(s for s in rows if s<=inverse_base(m,s))
    if m==23:
        assert len(rows)==47 and len(selected)==24
    s=selected[index]
    dest.mkdir(parents=True,exist_ok=True)
    with (dest/'base.csv').open('w') as f:
        writer=csv.DictWriter(f,fieldnames=fields,lineterminator='\n')
        writer.writeheader();writer.writerow(rows[s])
    (dest/'selection.json').write_text(json.dumps(dict(m=m,s=s,inverse_base=inverse_base(m,s),index=index,total=len(selected)),indent=2)+'\n')
if __name__=='__main__':select(Path(sys.argv[1]),int(sys.argv[2]),Path(sys.argv[3]))

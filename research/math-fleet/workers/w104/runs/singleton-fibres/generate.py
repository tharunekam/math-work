"""Select an auxiliary prime outside the allowed step support and find three folded tags."""
import csv,json,subprocess,sys
from pathlib import Path
P=Path(__file__).resolve().parent
remaining=set(json.loads((P/'pell-thirteen.json').read_text())['eligible_nonGold'])
selection={}
for p,low,limit in [(17,9,20000),(19,39,40000),(29,5,1200000)]:
    classes=sorted({k%(3*p) for k in remaining if k%p and k%(3*p)!=2})
    jobs=[(s,k) for k in classes for s in range(2,2*p,2)]
    input_data=''.join(f'{s} {k}\n' for s,k in jobs)
    (P/f'p{p}.in').write_text(input_data)
    out=subprocess.run([sys.argv[1],str(p),str(low),str(limit),'0'],input=input_data,text=True,capture_output=True,check=True).stdout
    rows=list(csv.reader(out.splitlines()))
    found={(int(r[2]),int(r[3])) for r in rows}
    complete={k for k in classes if all((s,k) in found for s in range(2,2*p,2))}
    selected={k for k in remaining if k%p and k%(3*p) in complete}
    selection.update({k:p for k in selected})
    remaining-=selected
    keep=[','.join(r) for r in rows if int(r[3]) in complete]
    (P/f'p{p}.csv').write_text('\n'.join(keep)+'\n')
    print(p,len(keep),len(selected),'left',sorted(remaining),flush=True)
    if not remaining:break
assert not remaining
(P/'selection.json').write_text(json.dumps(dict(sorted(selection.items())),indent=2)+'\n')

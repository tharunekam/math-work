"""Select one certificate per order, retaining the strongest established gain."""
from pathlib import Path
import csv,json
from ruzsa import ruler
root=Path(__file__).resolve().parent
columns=("m","family","q","d","start","width")
def standard(file):
    with (root/file).open() as f:return list(csv.DictReader(f))
table={int(r["m"]):{**r,"gain":4} for r in standard("gain4.csv")}
for r in standard("prime5.csv"):
    table[int(r["m"])]={**r,"family":"Bose","gain":5}
for file in ("extra5.csv","final-five.csv"):
    for r in standard(file):
        table[int(r['m'])]={k:r[k] for k in (*columns,"gain")}
assert sorted(table)==list(range(100,1030))
with (root/"rulers.csv").open("w") as f:
    wr=csv.DictWriter(f,fieldnames=(*columns,"gain"),lineterminator="\n")
    wr.writeheader();wr.writerows(table[i] for i in sorted(table))
used={(r['family'],int(r['q'])) for r in table.values() if r['family']!='Bose'}
bases=json.loads((root/"singer-more.json").read_text())
resolved={}
with (root/"profile-cubics.csv").open('w') as f:
    w=csv.writer(f,lineterminator='\n');w.writerow(['q','c','b','a'])
    for fam,q in sorted(used):
        if fam=='Singer':
            z=bases[str(q)];w.writerow([q,*z['cubic']]);resolved[fam+str(q)]=z
        else:
            assert fam=='Ruzsa';mod,g,marks=ruler(q)
            resolved[fam+str(q)]=dict(q=q,modulus=mod,generator=g,marks=marks)
(root/"modular-bases.json").write_text(json.dumps(resolved,sort_keys=True,separators=(',',':'))+'\n')
print([(m,r['gain']) for m,r in table.items() if int(r['gain'])==4])

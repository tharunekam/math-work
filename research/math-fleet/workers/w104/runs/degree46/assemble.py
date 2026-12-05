"""Complete the inverse closure of the checked sieve and verify the classical occupancy."""
import csv,json,sys,subprocess
from collections import Counter
from math import gcd
from pathlib import Path
from select_base import inverse_base
def normalized(m,s,r):
    a=2**m-1;h=a+2
    return min(((s<<j)%a,min((r<<j)%h,(-(r<<j))%h)) for j in range(m))
def inverse_pair(m,s,r):
    return normalized(m,pow(s,-1,2**m-1),pow(r,-1,2**m+1))
def assemble(root,dest,base,m=23):
    q=2**m;a=q-1;h=q+1
    with base.open() as f:all_bases={int(r['d']) for r in csv.DictReader(f)}
    reps=sorted(s for s in all_bases if s<=inverse_base(m,s))
    used=set();direct=set();total=0
    for j,s in enumerate(reps):
        src=root/('degree46-slice-'+str(j))
        choice=json.loads((src/'selection.json').read_text());rec=json.loads((src/'stream-result.json').read_text())
        assert choice['s']==s and choice['index']==j and choice['total']==len(reps)
        assert rec['counts_per_base']=={str(s):2796202} and rec['normalized_rows']==2796202
        assert rec['replay'].startswith('verified_six_point_witnesses=')
        with (src/'survivors.csv').open() as f:
            for row in csv.DictReader(f):
                u,r=int(row['subfield']),int(row['torus'])
                assert u==s and (u,r)==normalized(m,u,r) and gcd(r,h)==1 and row['verdict']=='survives'
                assert (u,r) not in direct
                direct.add((u,r))
        total+=rec['normalized_rows'];used.add(s)
    assert used==set(reps)
    # Retaining the inverse of every unexcluded orbit gives a necessary superset.
    # Recheck in both directions where both orientations were swept.
    candidates=direct|{inverse_pair(m,*v) for v in direct}
    candidates={v for v in candidates if (v[0] not in used or v in direct) and
                (inverse_pair(m,*v)[0] not in used or inverse_pair(m,*v) in direct)}
    assert {inverse_pair(m,*v) for v in candidates}==candidates
    dest.mkdir(parents=True,exist_ok=True)
    with (dest/'survivors.csv').open('w') as f:
        f.write('subfield,torus,verdict,output_square_log,witness1,witness2,witness3\n')
        for s,r in sorted(candidates):f.write(f'{s},{r},survives,,,,\n')
    run=Path(__file__).resolve().parent.parent/'quadratic-census/nonstandard.py'
    with (dest/'residual.tsv').open('w') as out:
        p=subprocess.run([sys.executable,str(run),str(m),str(dest/'survivors.csv')],stdout=out,stderr=subprocess.PIPE,text=True,check=True)
    nonstandard=len((dest/'residual.tsv').read_text().splitlines())
    assert len(candidates)-nonstandard==45
    rec=dict(all_base_restrictions=len(all_bases),inverse_base_representatives=len(used),
             swept=total,covered_normalized_classes=47*2796202,after_inverse_filter=len(candidates),
             standard_orbits=45,remaining_nonstandard=nonstandard,standard_check=p.stderr.strip())
    (dest/'result.json').write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec))
if __name__=='__main__':assemble(*map(Path,sys.argv[1:]))

"""Join validated orbit certificates to the actual downloaded screening survivors."""
import csv,json,sys
from pathlib import Path
from verify_finished import known,norm,q,M,check
P=Path(__file__).resolve().parent
def finish(idx,archive,extra_files):
    source=Path(archive)/'survivors.csv'
    data=list(csv.DictReader(source.open()))
    s=int(data[0]['subfield'])
    assert all(int(r['subfield'])==s and r['verdict']=='survives' for r in data)
    left={(s,int(r['torus'])) for r in data}-known().keys()
    fields='s r d status output x0 x1 x2'.split()
    selected={}
    for f in extra_files:
        with Path(f).open() as inp:
            for r in csv.DictReader(inp):
                if r.get('status')=='6':
                    key=int(r['s']),int(r['r'])
                    if key in left:
                        assert norm(int(r['d']))==key
                        selected[key]=r
    left-=selected.keys()
    (P/f'survivors-{idx}.csv').write_bytes(source.read_bytes())
    dest=P/f'witnesses-{idx}.csv'
    with dest.open('w') as out:
        w=csv.DictWriter(out,fieldnames=fields,extrasaction='ignore',lineterminator='\n')
        w.writeheader()
        for k,r in sorted(selected.items()):w.writerow(r)
    with (P/f'remaining-{idx}.tsv').open('w') as f:
        for s,r in sorted(left):
            d=s+(q-1)*(((r-s)*pow(q-1,-1,q+1))%(q+1))
            print(s,r,d,*norm(pow(d,-1,M)),file=f)
    if left:
        print('remaining',sorted(left))
    else:
        stats=check(source,dest)
        (P/f'verified-{idx}.json').write_text(json.dumps(stats,indent=2)+'\n')
        print(json.dumps(stats))
    return left
if __name__=='__main__':finish(int(sys.argv[1]),sys.argv[2],sys.argv[3:])

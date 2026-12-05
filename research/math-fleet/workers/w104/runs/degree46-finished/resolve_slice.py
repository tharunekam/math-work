"""Resolve one exact screened slice with raw derivative inputs, preserving residuals."""
import csv,json,subprocess,sys
from pathlib import Path
from finish_slice import finish
from verify_finished import norm,q,M,known,power
from cubic_trace import witness
P=Path(__file__).resolve().parent
keys='s r d status output x0 x1 x2'.split()
idx=int(sys.argv[1]);src=Path(sys.argv[2]);out=Path(sys.argv[3]);out.mkdir(exist_ok=True)
sel=json.loads((src/'selection.json').read_text());stats=json.loads((src/'stream-result.json').read_text())
assert sel['index']==idx and sel['m']==23
s=sel['s']
with (src/'survivors.csv').open() as f:surv=list(csv.DictReader(f))
assert surv and all(int(r['subfield'])==s for r in surv)
targets={}
for row in surv:
    r=int(row['torus'])
    if (s,r) in known():continue
    d=s+(q-1)*(((r-s)*pow(q-1,-1,q+1))%(q+1))
    assert norm(d)==(s,r)
    targets[r]=(s,r,d,*norm(pow(d,-1,M)))
done={}
def record(row):
    rec={k:int(row[k]) for k in keys}
    r=rec['r'];d=rec['d'];b=rec['output']
    assert rec['s']==s and targets[r][2]==d and rec['status']==6
    pts={u for k in ('x0','x1','x2') for u in (rec[k],rec[k]^1)}
    assert len(pts)==6 and all(0<=u<q*q and power(u,d)^power(u^1,d)==b for u in pts)
    done[r]=rec
for path in [P/'complete-dyadic-witnesses.csv', *sorted(P.glob('witnesses-*.csv'))]:
    with path.open() as f:
        for row in csv.DictReader(f):
            if int(row['s'])==s and int(row['r']) in targets and int(row['r']) not in done:record(row)
for r,t in targets.items():
    if r in done:continue
    v=witness(*t[:3])
    if v:record(dict(zip(keys,v)))
def search(label,cond,exe,args):
    missing=[targets[r] for r in sorted(targets.keys()-done.keys()) if cond(r)]
    if not missing:return
    inventory=out/(label+'.tsv');stream=out/(label+'.csv')
    inventory.write_text(''.join(' '.join(map(str,t))+'\n' for t in missing))
    with stream.open('w') as f:subprocess.run([exe,*[str(inventory) if a=='INPUT' else a for a in args]],stdout=f,check=True)
    with stream.open() as f:
        for row in csv.DictReader(f):
            if row['status']=='6':record(row)
for budget,target in [(200000,1),(450000,19),(700000,37),(950000,83)]:
    search('dyadic-'+str(budget),lambda r:r&(r-1)==0,sys.argv[4],['INPUT',str(budget),str(target)])
for n,bits in [(80000000,25),(250000000,26)]:
    search('general-'+str(n),lambda r:r&(r-1)!=0,sys.argv[5],['23','0x21','INPUT',str(bits),str(n),'0'])
cert=out/'checked-witnesses.csv'
with cert.open('w') as f:
    w=csv.DictWriter(f,fieldnames=keys);w.writeheader()
    for r in sorted(done):w.writerow(done[r])
left=finish(idx,src,[cert])
for name in [f'survivors-{idx}.csv',f'witnesses-{idx}.csv',f'remaining-{idx}.tsv',f'verified-{idx}.json']:
    path=P/name
    if path.exists():
        data=path.read_text();(out/name).write_text(data)
        print('BEGIN '+name+'\n'+data+'END '+name)
print(json.dumps(dict(index=idx,base=s,screen=stats,verified=len(done),unresolved=sorted(left))),flush=True)
if left:raise SystemExit(2)

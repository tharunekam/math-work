"""Test exact enumerated twelve-red parity patterns against unrestricted opposite-parity original 278-cell colorings."""
from pathlib import Path
import subprocess,time,hashlib,json,sys
from importlib.util import spec_from_file_location,module_from_spec
tmod=spec_from_file_location('rup','/workspace/scratch/3a5d334baf73/green17-analytic/kernel-results/lower204/trim_replay.py');trim=module_from_spec(tmod);tmod.loader.exec_module(trim)
import lzma,shutil,os

d=Path(__file__).resolve().parent
rows=[[-(a+1),-(a+k+1),-(a+2*k+1)] for k in range(1,139) for a in range(278-2*k)]
rows += [[a+j*k+1 for j in range(17)] for k in range(1,18) for a in range(278-16*k)]
kind=sys.argv[1];side=int(sys.argv[2]);limit=int(sys.argv[3]);scope=sys.argv[4];dest=d/('audited-'+kind+'-'+str(side)+'-'+scope);dest.mkdir(exist_ok=True)
if scope=='h4':
 rows += [[-277],[-278],list(range(262,277))]+[[-(279-2*dd),-(279-dd)] for dd in range(1,140)]
elif scope=='tails':
 rows += [[-277],[-278],list(range(262,277))]
base=f'p cnf 278 {len(rows)+139}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rows)
exe='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical'
items=[];begin=int(sys.argv[5]) if len(sys.argv)>5 else 0
staging=dest/('receipts-'+str(begin)+'.jsonl')
if staging.exists():
 items=[json.loads(s) for s in staging.read_text().splitlines()]
seen={x['i'] for x in items}
for i,line in enumerate((d/('full.'+kind+'.txt')).read_text().splitlines()):
 if i<begin or i in seen:continue
 if i>=limit:break
 xs=list(map(int,line.split()))
 if len(xs)!=12:break
 stem=dest/f'case-{i:06d}';cnf=stem.with_suffix('.cnf');log=stem.with_suffix('.log');proof=stem.with_suffix('.lrat')
 cnf.write_text(base+''.join(f'{(2*j+side+1)*(1 if j in xs else -1)} 0\n' for j in range(139)))
 t=time.monotonic()
 with log.open('w') as out:q=subprocess.run([exe,'-c','30000','--lrat','--no-binary',str(cnf),str(proof)],stdout=out,stderr=subprocess.STDOUT)
 verdict=q.returncode; e={'i':i,'reds':xs,'verdict':verdict,'seconds':round(time.monotonic()-t,3),'proof_bytes':proof.stat().st_size}
 if verdict==10:
  vs=[int(x) for ln in log.read_text().splitlines() if ln.startswith('v ') for x in ln.split()[1:]]
  positive={v for v in vs if v>0}
  assert len({abs(v) for v in vs if v})==278
  assert all(any((v>0)==(abs(v) in positive) for v in row) for row in rows)
  assert all((2*j+side+1 in positive)==(j in xs) for j in range(139))
  e['model']=sorted(v-1 for v in positive)
 if verdict==20:
  pr=stem.with_suffix('.trim.lrat');trim.trim(proof,pr,len(rows)+139)
  y=json.loads(subprocess.check_output([str(d/'strict'),str(cnf),str(pr)]));e['check']=y;e['trace_sha256']=hashlib.sha256(pr.read_bytes()).hexdigest()
  with pr.open('rb') as inp,lzma.open(stem.with_suffix('.trim.xz'),'wb',preset=1) as dst:shutil.copyfileobj(inp,dst)
  pr.unlink()
 e['cnf_sha256']=hashlib.sha256(cnf.read_bytes()).hexdigest()
 with staging.open('a') as ft:ft.write(json.dumps(e)+'\n')
 if i%100==0 or verdict!=20:print(e,flush=True)
 items.append(e)
 cnf.unlink()
 proof.unlink()
 log.unlink()
(dest/'receipts.json').write_text(json.dumps(items)+'\n')
print('census',len(items),{k:sum(i['verdict']==k for i in items) for k in [0,10,20]},flush=True)

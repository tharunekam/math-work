"""Construct all four exhaustively specified signs on the right-hand six vertices."""
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import argparse,json,subprocess,sys,shutil,os
folder=Path(__file__).resolve().parent
sys.path.insert(0,str(folder))
from finite_case import variable
from trim_lrat import main as replay

def config(i,sgn,original):
    c=json.loads(json.dumps(original));c['problem']+=f'.R1.H{i}';pr=c['target'];c['target']=pr.replace('.H2','_H2_R1.H'+str(i));c['module']='OMAReductions.'+c['target'].split('.')[1]
    c['namespace']='OMA.E107JoinedW116Sub'+str(i)
    c['branch_description']='The signs at (10,11,12) and (13,14,15) are '+str(sgn[0]).lower()+' and '+str(sgn[1]).lower()+'.'
    c['adapter_lines']=['intro g hp hno5 _ hno6 hcent hflank hsign hpivot']
    c['anchors'] += [{'points':list(x),'sign':sign,'witness':wit} for x,sign,wit in zip([(10,11,12),(13,14,15)],sgn,['hpivot.1','hpivot.2'])]
    return c

def do(args,task):
    i,sgn=task;c=config(i,sgn,json.loads((folder/'w116.json').read_text()));prefix=args.output/f'h{i}';prefix.mkdir(parents=True,exist_ok=True)
    cfg=prefix/'case.json';cfg.write_text(json.dumps(c,indent=2)+'\n');work=prefix/'initial';work.mkdir(exist_ok=True)
    h,body=(args.base/'input.cnf').read_bytes().split(b'\n',1);n=int(h.split()[-1]);extra=c['anchors'][-2:]
    units=[variable(a['points'])*(1 if a['sign'] else -1) for a in extra]
    (work/'input.cnf').write_bytes(f'p cnf 560 {n+2}\n'.encode()+body+b''.join(f'{k} 0\n'.encode() for k in units))
    with (work/'clauses.jsonl').open('wb') as f:
        with (args.base/'clauses.jsonl').open('rb') as data:shutil.copyfileobj(data,f)
        for j,(a,k) in enumerate(zip(extra,units),1):f.write((json.dumps(dict(id=n+j,kind='anchor',points=a['points'],lits=[k]),separators=(',',':'))+'\n').encode())
    binary=os.environ.get('CADICAL') or shutil.which('cadical') or next((Path.home()/'.elan/toolchains').glob('leanprover--lean4---v4.33.1/bin/cadical'))
    with (work/'solver.log').open('w') as log:r=subprocess.run([str(binary),'--lrat','--no-binary',str(work/'input.cnf'),str(work/'proof.lrat')],stdout=log)
    assert r.returncode==20
    replay(work)
    # Resolve three times on the shrinking core, checking each proof.
    trials=[work]
    for seed in [0,1,17]:
        source=min(trials,key=lambda d:json.loads((d/'verification.json').read_text())['retained_hints'])
        trial=prefix/f'round-{seed}';trial.mkdir(exist_ok=True)
        rr=[json.loads(l) for l in (source/'original_core.jsonl').read_text().splitlines()]
        with (trial/'input.cnf').open('w') as cnf,(trial/'clauses.jsonl').open('w') as meta:
            print('p cnf',560,len(rr),file=cnf)
            for j,row in enumerate(rr,1):
                row['id']=j;print(*row['lits'],0,file=cnf);print(json.dumps(row,separators=(',',':')),file=meta)
        with (trial/'solver.log').open('w') as log:r=subprocess.run([str(binary),'--lrat','--no-binary',f'--seed={seed}',str(trial/'input.cnf'),str(trial/'proof.lrat')],stdout=log)
        assert r.returncode==20;replay(trial);trials.append(trial)
    best=min(trials,key=lambda d:json.loads((d/'verification.json').read_text())['retained_hints']);(prefix/'best.txt').write_text(best.name+'\n')
    out=args.package/'proofs'/(c['problem']+'.lean')
    for script,command in [('generate_proof.py',[str(best),'--output',str(out)]),('verify_payload.py',[str(best),str(out)])]:
        subprocess.run([sys.executable,str(folder/script),'--case',str(cfg),*command],check=True)
    return i,out.stat().st_size,best

def main():
 p=argparse.ArgumentParser();p.add_argument('base',type=Path);p.add_argument('output',type=Path);p.add_argument('package',type=Path);args=p.parse_args()
 (args.package/'proofs').mkdir(parents=True,exist_ok=True)
 with ThreadPoolExecutor(1) as pool:
    for result in pool.map(lambda t:do(args,t),enumerate(product((False,True),repeat=2),1)):print('DONE',result,flush=True)
if __name__=='__main__':main()

"""Test whether a contradiction already lies on a proper vertex subset."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess,tempfile,json,argparse
def main():
 p=argparse.ArgumentParser();p.add_argument('case_dir',type=Path);p.add_argument('report',type=Path);a=p.parse_args()
 rows=[json.loads(s) for s in (a.case_dir/'clauses.jsonl').open()]
 binary=next((Path.home()/'.elan/toolchains').glob('*/bin/cadical'))
 def test(v):
    sel=[r for r in rows if v not in r['points']]
    with tempfile.NamedTemporaryFile(suffix='.cnf',mode='w') as tmp:
        print('p cnf',560,len(sel),file=tmp)
        for r in sel:print(*r['lits'],0,file=tmp)
        tmp.flush();run=subprocess.run([str(binary),'-q',tmp.name],capture_output=True)
    rc=run.returncode;assert rc in (10,20)
    witness=None
    if rc==10:
        model={abs(int(x)):int(x)>0 for line in run.stdout.decode().splitlines() if line.startswith('v ') for x in line.split()[1:] if int(x)}
        assert len(model)==560 and all(any(model[abs(x)]==(x>0) for x in r['lits']) for r in sel)
        witness=hex(sum(1<<(k-1) for k,x in model.items() if x))[2:].zfill(140)
    return dict(omitted=v,status='SAT' if rc==10 else 'UNSAT',clauses=len(sel),coloring=witness)
 with ThreadPoolExecutor(2) as pool: res=list(pool.map(test,range(16)))
 a.report.write_text(json.dumps(res,indent=2)+'\n');print([(x['omitted'],x['status']) for x in res])
if __name__=='__main__':main()

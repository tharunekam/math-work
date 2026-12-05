"""Compare the neighborhood deductions with identical W04 split plans."""
from pathlib import Path
import argparse
import json
import subprocess
import tempfile

packet=Path(__file__).resolve().parent.parent

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('binary',type=Path);ap.add_argument('states',type=Path)
    ap.add_argument('output',type=Path);ap.add_argument('--all',action='store_true')
    cfg=ap.parse_args()
    plans={}
    for f in (packet/'experiments/chunks').glob('plan-*.json'):
        k=json.loads(f.read_bytes());plans[str(k['leaf'])]=k['plan_by_split_index']
    for f in (packet/'upstream').glob('state-*.json'):
        k=json.loads(f.read_bytes());key=f.stem.split('-')[-1]
        if key not in plans:plans[key]=k['planner']['plan_by_split_index']
    lines=[line for line in cfg.states.read_text().splitlines() if cfg.all or line.split()[0] in plans]
    with tempfile.TemporaryDirectory() as temp:
        p=Path(temp)/'plans.txt'
        p.write_text('\n'.join(key+' '+str(len(a))+' '+' '.join(map(str,a)) for key,a in plans.items())+'\n')
        tests={}
        for limit in ([15] if cfg.all else [0,2,3,5,15]):
            proc=subprocess.run([str(cfg.binary.resolve()),str(limit),str(p)],input='\n'.join(lines)+'\n',
                                text=True,capture_output=True,check=True)
            rows=[[int(k) for k in l.split()] for l in proc.stdout.splitlines()]
            if len(rows)!=len(lines):raise ValueError('incomplete branch replay')
            tests[limit]=rows
            print('row limit',limit,'original residuals',len(rows),'terminal cubes',sum(r[2] for r in rows),
                  'new blue deductions',sum(r[4] for r in rows),flush=True)
    out={'columns':['original_residual','binary_splits','terminal_cubes','forced_red','forced_blue',
                    'forced_blue_rounds','maximum_depth'],'runs':tests,'plan_count':len(plans)}
    cfg.output.write_text(json.dumps(out,separators=(',',':'))+'\n')

if __name__=='__main__':main()

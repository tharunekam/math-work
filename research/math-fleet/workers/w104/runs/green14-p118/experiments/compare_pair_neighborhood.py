"""Run the learned-edge rule on the same original residuals as the neighborhood comparison."""
from pathlib import Path
import argparse
import json
import subprocess
import tempfile

def run(binary, states, output, limit, budget, repeats, all_cases):
    root=Path(__file__).resolve().parent
    plans={s['leaf']:s['plan_by_split_index'] for s in (json.load(f.open()) for f in (root/'chunks').glob('plan-*.json'))}
    for p in root.parent.glob('upstream/state-*.json'):
        j=json.load(p.open())
        plans.setdefault(int(p.stem.split('-')[-1]),j['planner']['plan_by_split_index'])
    rows=[l for l in states.read_text().splitlines() if all_cases or int(l.split()[0]) in plans]
    rows.sort(key=lambda line:0 if line.split()[0]=='1146' else 1)
    out={'columns':['id','splits','leaves','forced_red','forced_blue','derived_pair_exclusions'],
         'maximum_row_choices':limit,'maximum_rows_per_node':budget,'maximum_edge_only_rounds':repeats,'rows':[]}
    if output.is_file() and output.stat().st_size:
        saved=json.loads(output.read_bytes())
        if all(saved.get(k)==out[k] for k in ['maximum_row_choices','maximum_rows_per_node','maximum_edge_only_rounds']):
            out['rows']=saved['rows']
    done={r[0] for r in out['rows']}
    with tempfile.TemporaryDirectory() as temp:
        plan=Path(temp)/'plans'
        plan.write_text('\n'.join(f'{i} {len(v)} '+' '.join(map(str,v)) for i,v in plans.items())+'\n')
        for line in rows:
            if int(line.split()[0]) in done:continue
            p=subprocess.run([str(binary.resolve()),str(limit),str(budget),str(plan),str(repeats)],input=line+'\n',
                             capture_output=True,text=True,check=True)
            vals=list(map(int,p.stdout.split()))
            assert len(vals)==6 and vals[0]==int(line.split()[0]) and vals[1]+1==vals[2]
            out['rows'].append(vals)
            staging=output.with_suffix('.tmp')
            staging.write_text(json.dumps(out,separators=(',',':'))+'\n')
            staging.replace(output)
            print(vals,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('binary',type=Path);p.add_argument('states',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--limit',type=int,default=3);p.add_argument('--budget',type=int,default=4)
    p.add_argument('--repeats',type=int,default=0);p.add_argument('--all',action='store_true')
    cfg=p.parse_args();run(cfg.binary,cfg.states,cfg.out,cfg.limit,cfg.budget,cfg.repeats,cfg.all)

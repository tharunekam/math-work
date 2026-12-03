"""Collect immutable file digests and completed measurements for the H4 checkpoint."""
from pathlib import Path
import gzip
import hashlib
import json
import re
ROOT=Path(__file__).resolve().parent
solver=Path('/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical')
def digest(p):
    data=p.read_bytes()
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}
def read(name):
    return json.loads((ROOT/name).read_text())
def trial(name,cmd):
    s=(ROOT/name).read_text()
    def match(pattern):
        return re.search(pattern,s,re.M)[1]
    return {
        'argv':['cadical']+cmd,
        'result':match(r'^[cs] (UNKNOWN|SATISFIABLE|UNSATISFIABLE)$'),
        'exit':int(match(r'^c exit (\d+)')),
        'conflicts':int(match(r'^c conflicts:\s+(\d+)')),
        'elapsed_sec':float(match(r'^c total real time since initialization:\s+([\d.]+)')),
        'cpu_sec':float(match(r'^c total process time since initialization:\s+([\d.]+)')),
        'max_rss_mb':float(match(r'^c maximum resident set size of process:\s+([\d.]+)')),
        'log':name
    }
trials=[trial('trial.log',['-t','60','h4.cnf']),trial('sample.log',['--lrat','--no-binary','-c','1000','-t','15','h4.cnf','sample.lrat'])]
for k in [261,262,267,275]:
    trials.append(trial(f'last-{k}.log',['-t','6',f'last-{k}.cnf']))
trials.append(trial('cardinality-300.log',['--unsat','--phase=false','-t','300','with-cardinality.cnf']))
w=read('witness.json')
# Report the 0-based endpoints of failed arithmetic progressions
wfail=[(c[0]-1,c[1]-c[0]) for key,c in w['suffix_example']['examples'] if key=='no_blue_17']
res={'target':'Green14.W_3_17.R1.H1.R1.H4','status':'No completed SAT result or refutation, no Lean proof.',
     'target_parent_file':'resume/next-target-analysis/green-red-parent.lean',
     'target_parent':digest(ROOT.parent.parent/'next-target-analysis'/'green-red-parent.lean'),
     'solver':{'path':str(solver),'version':'2.1.2',**digest(solver)},
     'common_cnf':read('counts.json'),'exact_cardinality_cnf':{'variables':1378,'clauses':29045,'auxiliaries':1100,'additional_clauses':7443,
                'audit':read('cardinality-audit.json')},
     'bounded_trials':trials,'kernel_proof':False,'sat_model_for_exact_target':False,
     'incomplete_trace':{**read('prefix-audit.json'),**digest(ROOT/'sample.lrat'),
                'gzip_bytes_mtime_0':len(gzip.compress((ROOT/'sample.lrat').read_bytes(),mtime=0))},
     'witness_audit':{'source':w['source'],'red_count':w['red_count'],'admissible_prefix_witness_steps':w['endpoint_steps'],
                      'near_counterexample_missing_17aps':wfail,'local_suffix_length_including_red_endpoint':274},
     'files':{p.name:digest(p) for p in sorted(ROOT.iterdir()) if p.is_file() and p.name not in {'manifest.json','manifest.py'}}}
assert all(t['result']=='UNKNOWN' for t in trials)
(ROOT/'manifest.json').write_text(json.dumps(res,indent=2)+'\n')

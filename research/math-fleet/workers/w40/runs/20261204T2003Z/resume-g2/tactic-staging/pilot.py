"""Generate a closed staged Lean board refutation without checkpoint data in the source."""
import argparse
import json
import os
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import time
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'pruned'))
from parallel_replay import positive_order,replay


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',type=Path,required=True)
    p.add_argument('--modules',type=Path,required=True)
    p.add_argument('--backend',choices=['packed','radix'],required=True)
    p.add_argument('--core',type=Path,required=True)
    p.add_argument('--tree',type=Path,required=True)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--chunk',type=int,default=0,help='Clauses per checkpoint, or zero for one checkpoint per sweep')
    p.add_argument('--rounds',type=int)
    p.add_argument('--auxiliary',action='store_true',help='Check each computed transition as a separate Lean auxiliary theorem')
    a=p.parse_args();a.work.mkdir(parents=True,exist_ok=True)
    kind,mod=('W40PackedBoard','PCheck') if a.backend=='packed' else ('W40RadixBoard','RadixCheck')
    tokens=iter(map(int,a.tree.read_text().split()))
    positive=positive_order(tokens);assert next(tokens,None) is None
    with TemporaryDirectory() as tmp:
        t=Path(tmp)/'positive.tree'
        t.write_text(' '.join(map(str,positive))+'\n')
        verified=replay(a.core,t)
    rounds=a.rounds or len(verified['cumulative_refuted'])+2
    nvars=verified['variables']
    def render(xs):
        n=next(xs)
        if not n:return '.leaf'
        return '(.split '+str(n-1)+' '+render(xs)+' '+render(xs)+')'
    src=f'import {mod}\n\nnamespace W40StagedBoardCase\nopen {kind}\n'
    src+='set_option maxRecDepth 100000 in\ndef tree : Tree := '+render(iter(positive))+'\n'
    rows=[]
    for line in a.core.read_text().splitlines():
        if not line or line[0] in 'pc':continue
        xs=list(map(int,line.split()));assert xs.pop()==0
        rows.append('['+', '.join(f'({abs(x)-1}, {str(x>0).lower()})' for x in xs)+']')
    length=a.chunk or len(rows)
    assert length>0
    chunks=[]
    for i in range(0,len(rows),length):
        name=f'g{i//length}';chunks.append(name)
        src+=f'\nset_option maxRecDepth 100000 in\nprivate def {name} : List (List Lit) := [\n'+',\n'.join(rows[i:i+length])+'\n]\n'
    if a.chunk:
        src+='\ndef pieces : List (List (List Lit)) := ['+','.join(chunks)+']\ndef formula := pieces.flatten\n'
    else:src+='\ndef formula := g0\n'
    src+=f'\ndef verified := check tree formula {nvars} {rounds}\n\n'
    src+=(HERE/'sweep.lean.in').read_text().replace('NUMVARS',str(nvars)).replace('NUMROUNDS',str(rounds))
    if a.chunk:src+='\n'+(HERE/'groups.lean.in').read_text()
    src+='\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 50000000 in\ntheorem accepted : verified = true := by\n  apply beginState\n  · conv => lhs; reduce\n'
    if a.chunk:
        src+=f'  iterate {rounds}\n    apply startGroups\n    iterate {len(chunks)}\n      apply nextGroup\n      · conv => lhs; reduce\n    apply groupsDone\n'
    else:src+=f'  iterate {rounds}\n    apply advanceState\n    · conv => lhs; reduce\n'
    src+='  decide +kernel\n\n'
    src+=f'theorem refuted (v : Nat → Bool) : ¬ ∀ c ∈ formula, modelsClause v c :=\n  check_sound tree formula {nvars} {rounds} accepted v\nend W40StagedBoardCase\n#print axioms W40StagedBoardCase.refuted\n'
    if a.auxiliary:src=src.replace('· conv => lhs; reduce','· as_aux_lemma => conv => lhs; reduce')
    name=f'{a.core.stem}-{a.backend}-k{a.chunk}'+('-aux' if a.auxiliary else '')
    out=a.work/'Pilot.lean';out.write_text(src)
    env=dict(os.environ,LEAN_PATH=str(a.modules.resolve())+':'+os.environ.get('LEAN_PATH',''))
    cmd=[str(a.lean),'-j1','-DElab.async=false','-s','131072','-o','Pilot.olean','Pilot.lean']
    start=time.monotonic();res=subprocess.run(cmd,cwd=a.work,env=env,text=True,capture_output=True)
    record={'core':a.core.name,'core_sha256':digest(a.core),'tree_sha256':digest(a.tree),'variables':nvars,'clauses':len(rows),
        'leaves':verified['leaves'],'rounds':rounds,'chunk':a.chunk,'auxiliary_lemmas':a.auxiliary,'staged_leaves_or_clause_groups':len(chunks),
        'source_bytes':len(src.encode()),'source_sha256':digest(out),'olean_sha256':digest(a.work/'Pilot.olean') if not res.returncode else None,
        'module_sha256':digest(a.modules/(mod+'.olean')),'lean_version':subprocess.check_output([a.lean,'--version'],text=True).strip(),
        'cmd':cmd,'elapsed_seconds':round(time.monotonic()-start,3),'exit_code':res.returncode,'stdout':res.stdout,'stderr':res.stderr}
    (HERE/(name+'.json')).write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(record,indent=2),flush=True)
    raise SystemExit(res.returncode)


if __name__=='__main__':main()

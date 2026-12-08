"""Check the original theorem on a joined interval and archive the exact terminal command."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
from datetime import datetime, timezone

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('upper',type=int)
    parser.add_argument('--uniform',action='store_true')
    parser.add_argument('--private-imports',action='store_true')
    parser.add_argument('--build',type=Path,required=True)
    parser.add_argument('--lean',type=Path,required=True)
    parser.add_argument('--lean-path',required=True)
    parser.add_argument('--receipts',type=Path,required=True)
    args=parser.parse_args()
    upper=args.upper
    lower=196444 if args.uniform else 4004001
    options='public import UniformBudget\n' if args.uniform else 'public import OriginalIntervalGlue\n'
    module=f'OriginalThrough{upper}'+('Sharp' if args.uniform else '')
    join=('Range' if args.private_imports else 'Join')+f'{lower}To{upper}'
    fact=('range' if args.private_imports else 'covers')+f'_{lower}_{upper}'
    source=f'module\n{options}public import {join}\n\npublic section\nnamespace A154258.SegmentedPrimeCover\n'
    statement=f'∀ n : Nat, 5 ≤ n → n ≤ {upper} → ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n'
    if args.uniform:
        source+=f'theorem uniform_{upper} (cap : Nat) : UniformBudget cap {upper} ↔ 196443 ≤ cap :=\n  uniform_budget_from_range (by decide) {fact} cap\n'
        source+=f'theorem represent_{upper} : {statement} := by\n  intro n lo hi\n  have h := ((uniform_{upper} 196443).mpr (Nat.le_refl _) : UniformBudget 196443 {upper})\n  obtain ⟨p,s,t,pr,odd,hs,ht,par,_,eq⟩ := h n lo hi\n  exact ⟨p,s,t,pr,odd,hs,ht,par,eq⟩\n#print axioms uniform_{upper}\n'
    else:
        source+=f'theorem represent_{upper} : {statement} :=\n  original_from_four_million {fact}\n'
    source+=f'#print axioms represent_{upper}\nend A154258.SegmentedPrimeCover\n'
    build=args.build.resolve()
    path=build/(module+'.lean')
    path.write_bytes(source.encode("utf-8"))
    env=dict(os.environ,LEAN_PATH=args.lean_path)
    cmd=[str(args.lean),'-j1','-M1800','-DwarningAsError=true','-o',module+'.olean',path.name]
    version=subprocess.check_output([args.lean,'--version'],text=True).strip()
    start=datetime.now(timezone.utc).isoformat()
    before=time.monotonic()
    proc=subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(proc.stdout,flush=True)
    if proc.returncode:
        raise SystemExit(proc.returncode)
    assert f'represent_{upper}' in proc.stdout
    for m in re.findall(r'depends on axioms: \[([^\]]*)\]',proc.stdout):
        assert set(m.split(', '))<={'propext','Classical.choice','Quot.sound'}
    proof=dict(module=module,range=[5,upper],count=upper-4,source_sha256=digest(path),olean_sha256=digest(build/(module+'.olean')),
       lean=version,command=cmd,lean_path=args.lean_path,utc_start=start,seconds=round(time.monotonic()-before,3),exit_code=proc.returncode,stdout=proc.stdout)
    (args.receipts/(module+'.json')).write_text(json.dumps(proof,indent=2)+'\n')

if __name__=='__main__':
    main()

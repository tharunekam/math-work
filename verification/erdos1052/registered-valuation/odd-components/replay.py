"""Rebuild the exact arithmetic statements and proof files, then audit the solutions.

Run with Lean 4.33.1 on PATH and the pinned Mathlib packages on LEAN_PATH.
Supply a checkout of open-math-agents and a directory containing the two proof files.
The output directory must be new. The original parent declaration is copied from its
verified Git blob. The remaining declaration bodies depend only on Mathlib.
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

BASE = '8c2a11f467625c7267d4ab67026ed790e646b085'
LEAN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
TARGETS = {
    'Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R3.H2.R4.H1': '2801b1ed29518d38393b203185e5a0ff2aca4a47',
    'Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H3.R4.H3': '6eaafc1a0c9ac96d6d5c64bd5315ad01b86a9316',
}
def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('upstream', 'mathlib', 'proofs', 'output'):
        parser.add_argument('--'+arg, required=True, type=Path)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    lean = shutil.which('lean')
    version = subprocess.check_output([lean,'--version'], text=True).strip()
    if LEAN not in version or git(args.mathlib, 'rev-parse','HEAD').decode().strip() != MATHLIB:
        raise ValueError('Pinned toolchain and Mathlib required')
    receipts = []
    for step, expected in TARGETS.items():
        parent, leaf = step.rsplit('.',1)
        module = 'R_'+parent.replace('.','_')
        path = 'reductions/'+parent+'.lean'
        source = git(args.upstream, 'show', BASE+':'+path)
        blob = hashlib.sha1(b'blob '+str(len(source)).encode()+bytes(1)+source).hexdigest()
        if blob != expected:
            raise ValueError('Unrecognized canonical parent')
        original = source.decode()
        start = original.index('def '+leaf+' : Prop :=')
        stop = original.index('\ndef H'+str(int(leaf[1:])+1)+' : Prop :=', start)
        statement = original[start:stop].strip()
        project = output/step
        (project/'OMAReductions').mkdir(parents=True)
        ns = 'OMA.'+module
        header = 'import Mathlib.Data.Nat.Factorization.Basic\nimport Mathlib.Algebra.Ring.Parity\n'
        canonical = header+'\nnamespace '+ns+'\nopen scoped BigOperators\n'+statement+'\nend '+ns+'\n'
        (project/'OMAReductions'/(module+'.lean')).write_text(canonical)
        proof = (args.proofs/(step+'.lean')).read_bytes()
        (project/'Solution.lean').write_bytes(proof)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(project),os.environ['LEAN_PATH']]), LEAN_NUM_THREADS='1')
        commands = []
        def run(cmd):
            result = subprocess.run(cmd,cwd=project,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            print(' '.join(cmd), result.stdout, flush=True)
            result.check_returncode()
            commands.append({'command':cmd,'exit_code':result.returncode,'stdout_stderr':result.stdout})
            return result.stdout
        for m in ('OMAReductions/'+module, 'Solution'):
            run(['lean','-j1','-DwarningAsError=true','-o',m+'.olean',m+'.lean'])
        (project/'Audit.lean').write_text('import Solution\nexample : _root_.'+ns+'.'+leaf+' := _root_.OMA.solution\n#print axioms _root_.OMA.solution\n')
        audit = run(['lean','-j1','-DwarningAsError=true','Audit.lean'])
        if audit.strip() != "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]":
            raise ValueError(audit)
        run(['leanchecker','-v','Solution'])
        receipts.append({'step':step,'parent_blob':blob,'sha256':hashlib.sha256(proof).hexdigest(),'checks':commands})
    (output/'receipt.json').write_text(json.dumps({'upstream':BASE,'lean':version,'mathlib':MATHLIB,'targets':receipts},indent=2)+'\n')
if __name__ == '__main__':
    main()


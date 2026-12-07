"""Generate the twenty finite Lean obligations and check the assembled symbolic matching theorem."""
from pathlib import Path
import argparse, hashlib, json, os, subprocess

HERE = Path(__file__).resolve().parent
types = [(False, k) for k in range(5)] + [(True, 2)]
def build():
    total=(HERE.parent/'TangentMatchingSum.lean').read_bytes()
    if hashlib.sha1(b'blob '+str(len(total)).encode()+b'\x00'+total).hexdigest()!='f6b64707bc9e3f8a7e6e7bd96ae4699abf681c22':
        raise ValueError('the aggregate theorem differs from the verified source')
    (HERE/'TangentMatchingSum.lean').write_bytes(total)
    for j in range(20):
        lines = ['import TangentMatchingSplit', '', 'set_option maxRecDepth 100000',
                 'set_option maxHeartbeats 0', '', 'namespace TangentMatchingSplit', '']
        for t, k in types:
            txt = str(t).lower()
            lines += [f'theorem case_{j}_{int(t)}_{k} : atDegree {j} {txt} {k} = true := by',
                      '  rfl', '']
        lines += ['end TangentMatchingSplit', '']
        (HERE / f'TangentMatchingRow{j}.lean').write_text('\n'.join(lines))
def main():
    p = argparse.ArgumentParser()
    p.add_argument('lean', type=Path)
    p.add_argument('receipt', type=Path)
    p.add_argument('--generate-only', action='store_true')
    a = p.parse_args(); build()
    if a.generate_only:return
    exe = a.lean.resolve()
    ver = subprocess.check_output([exe, '--version'], text=True).strip()
    if not ver.startswith('Lean (version 4.33.1,'): raise SystemExit('use stock Lean 4.33.1')
    jobs = ['TangentMatchingSplit','TangentEnumerationSound','TangentMatchingSum'] + [
        'TangentMatchingRow'+str(j) for j in range(20)] + [
        'TangentMatchingAll','TangentMatchingTypes','TangentMatchingFromTypes']
    env=dict(os.environ,LEAN_PATH='.')
    with a.receipt.open('w') as out:
        for job in jobs:
            file=HERE/(job+'.lean'); cmds=['-j1','-DwarningAsError=true','-o',job+'.olean',file.name]
            r=subprocess.run([exe,*cmds],cwd=HERE,env=env,capture_output=True,text=True)
            out.write(json.dumps({'lean':ver,'source_sha256':hashlib.sha256(file.read_bytes()).hexdigest(),'args':cmds,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr})+'\n');out.flush()
            if r.returncode:raise SystemExit(r.returncode)
        audit='import TangentMatchingFromTypes\n'+''.join('#print axioms TangentMatchingSplit.'+n+'\n' for n in
          ['all_projected_types','finite_check_sound','pointwise_component_bound','square_sum_bound_from_types'])
        cmds=['-j1','-DwarningAsError=true','--stdin']
        r=subprocess.run([exe,*cmds],input=audit,cwd=HERE,env=env,capture_output=True,text=True)
        out.write(json.dumps({'lean':ver,'args':cmds,'stdin':audit,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr})+'\n')
        if r.returncode:raise SystemExit(r.returncode)
if __name__=='__main__':main()

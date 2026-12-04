"""Read back all four selected CNFs from the actual Lean generator and replay all leaf boards."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'pruned'))
from parallel_replay import positive_order, replay


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',type=Path,required=True)
    p.add_argument('--work',type=Path)
    a=p.parse_args()
    with TemporaryDirectory() as temp:
        folder=a.work or Path(temp)
        folder.mkdir(parents=True,exist_ok=True)
        prior=json.loads((HERE/'receipts.json').read_bytes())
        bitmaps=(HERE/'CoreBitmaps.lean').read_text()
        parts=[HERE.parent/'semantics/CanonicalCNF.lean',HERE/'Selection.lean',HERE/'CoreBitmaps.lean']
        src='import Std.Sat.CNF\n'+'\n'.join('\n'.join(x for x in u.read_text().splitlines() if not x.startswith('import ')) for u in parts)
        exporter=(HERE.parent/'semantics/ExportDIMACS.lean.inc').read_text()
        exporter=exporter.replace('def main (args : List String)', 'def emit (args : List String)').replace(
            'let formula := W40Cases.caseCNF b c','let bitmap := if b then (if c then W40CoreBitmaps.h1 else W40CoreBitmaps.h2) else (if c then W40CoreBitmaps.h3 else W40CoreBitmaps.h4)\n  let formula := W40CoreSelection.select (W40CoreSelection.bitMember bitmap) (W40Cases.caseCNF b c)')
        src+='\n'+exporter+'''\ndef main (args : List String) : IO Unit := do
  let dir := args.headD "."
  for (name,b,c) in [("h1","1","1"),("h2","1","0"),("h3","0","1"),("h4","0","0")] do
    emit [dir ++ "/" ++ name ++ ".cnf",b,c]
'''
        path=folder/'Readback.lean'
        path.write_text(src)
        began=monotonic()
        cmd=[str(a.lean),'-j1','-s','131072','--run',str(path),str(folder)]
        result=subprocess.run(cmd,text=True,capture_output=True)
        receipt={'lean_sha256':digest(path),'lean_version':subprocess.check_output([a.lean,'--version'],text=True).strip(),
                 'command':cmd,'exit_status':result.returncode,'stdout':result.stdout,'stderr':result.stderr,'elapsed_seconds':round(monotonic()-began,3)}
        print(json.dumps(receipt),flush=True)
        if result.returncode:raise SystemExit(result.returncode)
        rows=[]
        for n,record in enumerate(prior['cases'],1):
            cnf=folder/f'h{n}.cnf'
            assert digest(cnf)==record['canonical_order_subset_sha256']
            signed=HERE.parent/'rotated'/(f'h{n}-long.tree' if n<4 else 'h4.tree')
            assert digest(signed)==record['tree_sha256']
            toks=iter(map(int,signed.read_text().split()))
            positive=positive_order(toks)
            assert next(toks,None) is None
            tree=folder/f'h{n}.tree'
            tree.write_text(' '.join(map(str,positive))+'\n')
            r=replay(cnf,tree)
            r['case']=n
            rows.append(r)
            print(n,r['clauses'],r['leaves'],len(r['cumulative_refuted']),flush=True)
        (HERE/'lean-readback-and-board.json').write_text(json.dumps({'lean_readback':receipt,'boards':rows},indent=2)+'\n')


if __name__=='__main__':main()

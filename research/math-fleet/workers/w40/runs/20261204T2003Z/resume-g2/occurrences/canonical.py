"""Assemble and run the single-file canonical Lean checker with shared static occurrences."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from time import monotonic

HERE=Path(__file__).resolve().parent
FILES=[HERE.parent/'semantics/CanonicalCNF.lean',HERE.parent/'dpll/MaskPropagation.lean',
       HERE.parent/'semantics/CNFMaskBridge.lean',HERE.parent/'packing/SignedDPLL.lean',
       HERE.parent/'rotated/NumeralTrees.lean',HERE/'Occurrences.lean',HERE/'Index.lean']
BRIDGE='''
namespace W40Occurrences

def formulaDB (f : Std.Sat.CNF Nat) := f.clauses.map W40CNFMasks.mask

theorem dbSat_of_sat {f : Std.Sat.CNF Nat} {v : Nat → Bool} (h : Std.Sat.CNF.Sat v f) :
    DbSat v (fun i => (formulaDB f)[i]?) := by
  intro i c hc
  apply W40CNFMasks.formulaSat_of_sat h c
  change c ∈ f.clauses.toList.map W40CNFMasks.mask
  have hm := Array.mem_of_getElem? hc
  simpa [formulaDB, ← Array.mem_toList_iff] using hm

def forCase (a b : Bool) (tape : W40Numerals.Tape) (fuel : Nat) : Bool :=
  let clauses := formulaDB (W40Cases.caseCNF a b)
  run (fun i => clauses[i]?) W40OccurrenceIndex.units W40OccurrenceIndex.hits 1042 fuel (W40Numerals.next tape) {}

theorem canonical_unsat {a b : Bool} {tape : W40Numerals.Tape} {fuel : Nat}
    (h : forCase a b tape fuel = true) : ¬ ∃ v, Std.Sat.CNF.Sat v (W40Cases.caseCNF a b) := by
  rintro ⟨v,hv⟩
  exact run_sound _ _ _ _ _ _ _ h ⟨v,dbSat_of_sat hv⟩
end W40Occurrences

#print axioms W40Occurrences.canonical_unsat
'''
DRIVER='''
def main (args : List String) : IO Unit := do
  let cases := [(true,true,W40Numerals.h1,29),(true,false,W40Numerals.h2,28),
    (false,true,W40Numerals.h3,29),(false,false,W40Numerals.h4,30)]
  let some n := (args.headD "2").toNat? | throw (IO.userError "bad number")
  let some (a,b,t,c) := cases[n-1]? | throw (IO.userError "bad case")
  let ok := W40Occurrences.forCase a b t c
  IO.println s!"case={n}, accepted={ok}"
  if !ok then throw (IO.userError "replay rejected")
'''


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',type=Path,required=True)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--cases',default='2')
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--reuse',action='store_true')
    a=p.parse_args();a.work.mkdir(parents=True,exist_ok=True)
    src='import Std.Sat.CNF\n'+'\n'.join('\n'.join(l for l in f.read_text().splitlines() if not l.startswith(('import ','#print'))) for f in FILES)+'\n'+BRIDGE+'\n'+DRIVER
    path=a.work/'OccurrenceReplay.lean';path.write_text(src)
    c=path.with_suffix('.c');exe=a.work/'replay'
    def call(cmd):
        start=monotonic();r=subprocess.run(list(map(str,cmd)),cwd=a.work,text=True,capture_output=True)
        res={'command':list(map(str,cmd)),'exit_code':r.returncode,'elapsed_seconds':round(monotonic()-start,3),'stdout':r.stdout,'stderr':r.stderr}
        print(json.dumps(res),flush=True)
        return res
    base=a.work/'compile.json'
    if a.reuse:
        compile_receipt=json.loads(base.read_text())
        assert compile_receipt['source_sha256']==digest(path) and compile_receipt['exe_sha256']==digest(exe)
    else:
        steps=[]
        for cmd in [[a.lean,'-j1','-c',c,path],[a.lean.parent/'leanc','-O2','-o',exe,c]]:
            step=call(cmd); steps.append(step)
            if step['exit_code']:raise SystemExit(step['exit_code'])
        compile_receipt={'source_sha256':digest(path),'bytes':path.stat().st_size,'exe_sha256':digest(exe),
            'lean_version':subprocess.check_output([a.lean,'--version'],text=True).strip(),'steps':steps}
        base.write_text(json.dumps(compile_receipt,indent=2)+'\n')
    def check(n):
        assert n in range(1,5)
        r=call([exe,n])
        if r['exit_code'] or r['stdout'].strip()!=f'case={n}, accepted=true':raise RuntimeError(r)
        rec=dict(case=n,**compile_receipt,run=r,
            scope='Compiled Lean evaluation on exact canonical CNF with a soundness theorem. Kernel evaluation of the full equality is separate.')
        (HERE/f'h{n}-compiled.json').write_text(json.dumps(rec,indent=2)+'\n')
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:list(pool.map(check,map(int,a.cases.split(','))))


if __name__=='__main__':main()

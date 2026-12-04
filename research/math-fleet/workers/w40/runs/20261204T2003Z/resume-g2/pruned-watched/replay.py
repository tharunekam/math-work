"""Assemble the watched proof and exact canonical CNF, then replay the selected case."""
from hashlib import sha256
from pathlib import Path
import argparse, json, subprocess, time

HERE=Path(__file__).resolve().parent
RUN=HERE.parent
FILES=[RUN/'semantics/CanonicalCNF.lean',RUN/'dpll/MaskPropagation.lean',RUN/'semantics/CNFMaskBridge.lean',RUN/'packing/SignedDPLL.lean',RUN/'pruned/NumeralTrees.lean',HERE/'Watched.lean']

ASSEMBLY="""
namespace W40Watched
def formulaDB (f : Std.Sat.CNF Nat) : Array Nat := f.clauses.map W40CNFMasks.mask

theorem dbSat_of_sat {f : Std.Sat.CNF Nat} {v : Nat → Bool} (h : Std.Sat.CNF.Sat v f) :
    DbSat v (fun i => (formulaDB f)[i]?) := by
  intro i c hc
  have hf := W40CNFMasks.formulaSat_of_sat h
  apply hf c
  change c ∈ f.clauses.toList.map W40CNFMasks.mask
  have hm : c ∈ formulaDB f := Array.mem_of_getElem? hc
  simpa [formulaDB, ← Array.mem_toList_iff] using hm

def forCase (a b : Bool) (tape : W40Numerals.Tape) (fuel : Nat) : Bool :=
  let clauses := formulaDB (W40Cases.caseCNF a b)
  run (fun i => clauses[i]?) clauses.size 1042 fuel (W40Numerals.next tape) {}

theorem canonical_unsat {a b : Bool} {tape : W40Numerals.Tape} {fuel : Nat}
    (h : forCase a b tape fuel = true) : ¬ ∃ v, Std.Sat.CNF.Sat v (W40Cases.caseCNF a b) := by
  rintro ⟨v,hv⟩
  exact run_sound _ _ _ _ _ _ h ⟨v,dbSat_of_sat hv⟩
end W40Watched
"""
DRIVER="""
def main (args : List String) : IO Unit := do
  let cases := [(true,true,W40Numerals.h1,31),(true,false,W40Numerals.h2,31),
    (false,true,W40Numerals.h3,31),(false,false,W40Numerals.h4,32)]
  let some n := (args.headD "2").toNat? | throw (IO.userError "bad number")
  let some (a,b,t,c) := cases[n-1]? | throw (IO.userError "bad case")
  let ok := W40Watched.forCase a b t c
  IO.println s!"case={n}, accepted={ok}"
  if !ok then throw (IO.userError "replay rejected")
"""


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',required=True,type=Path)
    parser.add_argument('--case',default=2,type=int,choices=range(1,5))
    parser.add_argument('--work',required=True,type=Path)
    parser.add_argument('--assemble-only',action='store_true')
    a=parser.parse_args()
    a.work.mkdir(parents=True,exist_ok=True)
    src='import Std.Sat.CNF\n'+'\n'.join('\n'.join(line for line in f.read_text().splitlines() if not line.startswith(('import ','#print'))) for f in FILES)
    src+='\n'+ASSEMBLY+'\n#print axioms W40Watched.canonical_unsat\n'
    path=a.work/'CanonicalReplay.lean'
    path.write_text(src+DRIVER)
    if a.assemble_only:return
    c=a.work/'CanonicalReplay.c'
    binary=a.work/'replay'
    steps=[]
    def call(args):
        start=time.monotonic()
        result=subprocess.run(args,text=True,capture_output=True,cwd=a.work)
        entry={'command':list(map(str,args)),'exit_status':result.returncode,'elapsed_seconds':round(time.monotonic()-start,3),'stdout':result.stdout,'stderr':result.stderr}
        print(json.dumps(entry),flush=True)
        if result.returncode:raise SystemExit(result.returncode)
        steps.append(entry)
    call([a.lean,'-j1','-c',c,path])
    call([a.lean.parent/'leanc','-O2','-o',binary,c])
    call([binary,str(a.case)])
    receipt={'case':a.case,'assembled_lean_sha256':sha256(path.read_bytes()).hexdigest(),'bytes':path.stat().st_size,
      'components':{f.name:sha256(f.read_bytes()).hexdigest() for f in FILES},
      'steps':steps,'scope':'Compiled execution on the exact Lean-generated case formula. The Boolean equality for every case still needs a kernel proof.'}
    (HERE/f'case-{a.case}-compiled.json').write_text(json.dumps(receipt,indent=2)+'\n')


if __name__=='__main__':
    main()

"""Build kernel inputs directly from a RUP-only LRAT proof and its exact DIMACS clauses."""
from pathlib import Path
import sys
def pack(values,base):
    v=0
    for z in reversed(values):
        assert 0<=z<base
        v=v*base+z
    return v
def natlit(i):return 2*(abs(i)-1)+int(i>0)
def read_formula(path):
    clauses=[]
    for l in path.read_text().splitlines():
        if l.startswith('p '):continue
        ints=list(map(int,l.split()));assert ints[-1]==0
        clauses.append(ints[:-1])
    return clauses
def generate(cnf,proof,out):
    clauses=read_formula(cnf);proofdata=[]
    for l in proof.read_text().splitlines():
        z=list(map(int,l.split()));j=z[0];pivot=z.index(0,1)
        cl=z[1:pivot];h=z[pivot+1:-1];assert z[-1]==0 and all(x>0 for x in h)
        proofdata.append((j,cl,h))
    base=1<<max(1,max(max((abs(c) for c in row),default=1) for row in clauses).bit_length()+1)
    high=max(j for j,_,_ in proofdata)
    baseH=1<<high.bit_length()
    start=['module','public import Std.Tactic.BVDecide.LRAT.Checker','public section','namespace Erdos132.SparseLRATInstance','open Std.Sat Std.Tactic.BVDecide','set_option maxRecDepth 200000','set_option maxHeartbeats 0',
    '@[expose] def digits (base word : Nat) : Nat → List Nat','  | 0 => []','  | n+1 => word%base :: digits base (word/base) n',
    f'@[expose] def clause (w k : Nat) : CNF.Clause Nat := (digits {base} w k).map (fun t => (t/2, decide (t%2=1)))',
    f'@[expose] def hints (w k : Nat) := (digits {baseH} w k).toArray',
    f'@[expose] def signedLits (w k : Nat) : Array Int := ((digits {base} w k).map (fun t => if t%2=1 then ((t/2+1:Nat):Int) else -((t/2+1:Nat):Int))).toArray']
    gs=lambda chunks: ' ++ '.join(chunks)
    for j in range(0,len(clauses),32):
        rs=clauses[j:j+32]
        start.append(f'@[expose] def c{j} : List (CNF.Clause Nat) := ['+', '.join(f'clause {pack([natlit(c) for c in r],base)} {len(r)}' for r in rs)+']')
    start += ['@[expose] def formula : CNF Nat := ⟨('+gs([f'c{j}' for j in range(0,len(clauses),32)])+').toArray⟩']
    for i in range(0,len(proofdata),32):
        ls=[]
        for j,cl,h in proofdata[i:i+32]:
            hw=pack(h,baseH)
            if cl:ls.append(f'.addRup {j} (signedLits {pack([natlit(c) for c in cl],base)} {len(cl)}) (hints {hw} {len(h)})')
            else:ls.append(f'.addEmpty {j} (hints {hw} {len(h)})')
        start.append(f'@[expose] def h{i} : List LRAT.IntAction := ['+', '.join(ls)+']')
    start += ['@[expose] def certificate : Array LRAT.IntAction := ('+gs([f'h{j}' for j in range(0,len(proofdata),32)])+').toArray','theorem unsat : formula.Unsat := LRAT.check_sound certificate formula (by decide +kernel)','end Erdos132.SparseLRATInstance','#print axioms Erdos132.SparseLRATInstance.unsat','']
    out.write_text('\n'.join(start))
if __name__=='__main__':generate(*(Path(x) for x in sys.argv[1:]))

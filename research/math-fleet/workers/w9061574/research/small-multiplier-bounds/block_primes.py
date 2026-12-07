import argparse,csv
from pathlib import Path
def block_source(base,table):
    chunks=['import Mathlib','namespace Erdos203Work.SmallBound','set_option maxRecDepth 100000','set_option maxHeartbeats 0',
        f'theorem block{base:07d} (j : Fin 96) (h : ({base}+j.val).Coprime 6) :',
        f'    ∃ k l : ℕ, (2^k*3^l*({base}+j.val)+1).Prime := by','  fin_cases j']
    for j in range(96):
        m=base+j
        if m not in table:
            chunks.append('  · exact False.elim ((by decide : ¬ Nat.Coprime %d 6) h)'%m)
        else:
            k,l,p,g=table[m]
            chunks.append(f'  · exact ⟨{k},{l},(by norm_num1 : Nat.Prime {p})⟩')
    return '\n'.join(chunks+['end Erdos203Work.SmallBound',''])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('trace',type=Path);p.add_argument('output',type=Path)
    p.add_argument('bases',nargs='+',type=int);a=p.parse_args()
    table={int(m):tuple(map(int,(k,l,p,g))) for m,k,l,p,g in csv.reader(a.trace.open())}
    a.output.mkdir(parents=True,exist_ok=True)
    for base in a.bases:
        (a.output/f'Bound{base:07d}.lean').write_text(block_source(base,table))

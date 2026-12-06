"""Render complete individual coloring witnesses for every case of the finite reduction."""
import argparse
import packet_nat
from pathlib import Path
from pack_fixture import parse
from more_splits import additional_splits
from compact_parallel import extent
from render import gitblob,DONOR
from render_reduction import BASE, GROUPS, conditions, b, ID, MOD

def case_roots(tree):
    roots=[];offset=0
    for k,g in enumerate(GROUPS):
        fixed,_=conditions(k)
        cases=[]
        for i in g:
            assert tree[offset]==i,(offset,i,tree[offset])
            start=offset+1;stop=extent(tree,start)
            cases.append((fixed+[(i,True)],tree[start:stop]))
            fixed=fixed+[(i,False)];offset=stop
        if not g:cases.append((fixed,tree[offset:]))
        roots.append(cases)
    return roots

def source(donor,group,rounds,cases,solution=None):
    raw=donor.read_bytes();assert gitblob(raw)==DONOR
    text=raw.decode();support=text[text.index('namespace OMA.W315FirstRed'):text.index('lemma closed_to (')]
    depth=len(rounds)-1;support=additional_splits(support,depth)
    header=f'''import OMAReductions.{MOD}

/-!
# Extended progression obstruction, case {group+1}

The new branch certificates exhaust the specified color profiles on 218 cells.
The sound bit-parallel propagation checker is by Michael Siebert, as carried
by @minimumnz in the registered first-red family.
https://github.com/lefttosolve2/open-math-agents/blob/eb5087d11701505e9f505648947bec3ac412dfe2/proofs/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H3.lean
-/

'''
    out=header+support+packet_nat.lean(rounds)
    stats=[]
    for j,(unit,branch) in enumerate(cases):
        expr,stat,decoded=packet_nat.render(parse(branch))
        assert decoded==branch
        assert stat['slow_blocks']==0
        stats.append(stat)
        for color,label in [(True,'red'),(False,'blue')]:
            idx=[i for i,c in unit if c==color];bits=sum(1<<i for i in idx)
            out+=f'\ndef {label}{j} : Nat := {hex(bits)}\n\n'
            ps=' ∨ '.join(f'x.val = {i}' for i in idx)
            out+=f'''private theorem {label}Facts{j} : ∀ x : Fin 218, Bit {label}{j} x.val → {ps} := by
  dsimp only [Bit]
  decide +kernel
'''
        out+=f'''
set_option maxHeartbeats 0 in
private theorem closed{j} : ClosedState 218 (red{j}, blue{j}) :=
{expr}

private theorem goal{j} (c : Nat → Bool)\n'''
        out+=''.join(f'    (e{i} : c {i} = {b(col)})\n' for i,col in unit)
        out+=f'    : Goal 218 c := by\n  by_contra hn\n  apply closed{j} c hn\n'
        for color,label in [(True,'red'),(False,'blue')]:
            idx=[i for i,c in unit if c==color]
            out+=f'''  · intro x hx hb
    have he := {label}Facts{j} ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with '''+' | '.join('rfl' for _ in idx)+' <;> assumption\n'
    out+='\nend OMA.W315FirstRed\n\n'
    if solution is not None:return out+solution,stats
    fixed,g=conditions(group)
    out+=f'theorem OMA.solution : OMA.{MOD}.H{group+1} := by\n  intro c '+' '.join('e'+str(i) for i,_ in fixed)+(' hred' if g else '')+'\n'
    def piece(j,indent):
        if not g:return indent+'exact OMA.W315FirstRed.goal0 c '+' '.join('e'+str(i) for i,_ in fixed)+'\n'
        if j==len(g):
            return indent+'simp ['+', '.join('x'+str(i) for i in g)+'] at hred\n'
        i=g[j]
        args=' '.join(['e'+str(v) for v,_ in fixed]+['x'+str(v) for v in g[:j+1]])
        return indent+f'cases x{i} : c {i} with\n'+indent+f'| true => exact OMA.W315FirstRed.goal{j} c {args}\n'+indent+'| false =>\n'+piece(j+1,indent+'  ')
    out+=piece(0,'  ')
    return out,stats

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('donor',type=Path);p.add_argument('tree',type=Path);p.add_argument('outdir',type=Path);p.add_argument('--rounds',type=int,nargs='+',required=True);p.add_argument('--groups',type=int,nargs='+',default=[1,2,3,4]);a=p.parse_args()
    a.outdir.mkdir(exist_ok=True,parents=True);tree=a.tree.read_bytes()
    roots=case_roots(tree)
    for i in a.groups:
        src,stats=source(a.donor,i-1,a.rounds,roots[i-1]);dest=a.outdir/(ID+f'.H{i}.lean');dest.write_text(src);print(i,len(src.encode()),sum(s['lanes'] if 'lanes' in s else s['leaves'] for s in stats),gitblob(src.encode()),flush=True)

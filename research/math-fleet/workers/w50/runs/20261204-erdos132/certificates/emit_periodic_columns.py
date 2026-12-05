"""Generate 24 exact 4096-bit coordinate columns using proved periodic doubling."""
import argparse
from pathlib import Path


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--split-dir',type=Path,help='also emit six bounded coordinate proofs and a shared literal table')
    args=p.parse_args()
    ns='Erdos132.Coverage.AllProfileColumns'
    lines=['module','public import ProjectionPeriodic','public section',f'namespace {ns}',
           'open Erdos132.Coverage Erdos132.Coverage.ProfileMask Erdos132.Coverage.ProjectionPeriodic',
           'set_option exponentiation.threshold 4096','set_option maxRecDepth 8192',
           '@[expose] def cols (f : Feature) : Nat := match f.site.val*4+f.shade.val with']
    for k in range(6):
        for c in range(4):
            mask=sum(1<<i for i in range(4096) if i//4**k%4==c)
            lines.append(f'  | {4*k+c} => {mask}')
    lines.append('  | _ => 0')
    for k in range(6):
        q=4**k;w=4*q;depth=10-2*k
        for c in range(4):
            shift=q*c
            term=f'((2^{q}-1) <<< {shift})'
            v=((1<<q)-1)<<shift
            for d in range(depth+1):
                if d==0:
                    lines.append(f'theorem tile{k}_{c}_{d} : tile {w} {term} 0={v} := by rfl')
                else:
                    offset=w*2**(d-1);v|=v<<offset
                    prev=f'tile {w} {term} {d-1}'
                    lines += [f'theorem tile{k}_{c}_{d} : tile {w} {term} {d}={v} := by',
                              f'  change ({prev} ||| ({prev} <<< {offset})) = {v}',
                              f'  rw [tile{k}_{c}_{d-1}] <;> rfl']
            lines += [f'theorem bit{k}_{c} : cols ⟨{k},{c}⟩ = column id 4096 ⟨{k},{c}⟩ := by',
                      f'  apply (show cols ⟨{k},{c}⟩ = tile {w} {term} {depth} from tile{k}_{c}_{depth}.symm).trans',
                      f'  exact column_of_tile {k} {c} {w} {depth} {term} 4096 (by decide) (by decide) (seed_bit {k} {c})']
    lines.extend(['theorem correct : cols=column id 4096 := by','  funext f',
        '  obtain ⟨⟨i,hi⟩,⟨c,hc⟩⟩ := f',
        '  have ii : '+' ∨ '.join(f'i={i}' for i in range(6))+' := by omega',
        '  have cc : '+' ∨ '.join(f'c={c}' for c in range(4))+' := by omega',
        '  rcases ii with '+' | '.join(['rfl']*6)+' <;> rcases cc with '+' | '.join(['rfl']*4),
        '  all_goals first '+' '.join(f'| exact bit{k}_{c}' for k in range(6) for c in range(4)),
        f'end {ns}',f'#print axioms {ns}.correct'])
    args.output.write_text('\n'.join(lines)+'\n')
    if args.split_dir is not None:
        out=args.split_dir;out.mkdir(parents=True,exist_ok=True)
        first=next(i for i,l in enumerate(lines) if l.startswith('theorem tile0_0_0'))
        stop=lines.index('theorem correct : cols=column id 4096 := by')
        (out/'ColumnLiterals.lean').write_text('\n'.join(lines[:first]+[f'end {ns}'])+'\n')
        offsets=[next(i for i,l in enumerate(lines) if l.startswith(f'theorem tile{k}_0_0')) for k in range(6)]+[stop]
        header=['module','public import ColumnLiterals','public section',f'namespace {ns}',
                'open Erdos132.Coverage Erdos132.Coverage.ProfileMask Erdos132.Coverage.ProjectionPeriodic',
                'set_option exponentiation.threshold 4096','set_option maxRecDepth 8192']
        for k in range(6):
            block=header+lines[offsets[k]:offsets[k+1]]+[f'end {ns}',f'#print axioms {ns}.bit{k}_3']
            (out/f'ProfileColumn{k}.lean').write_text('\n'.join(block)+'\n')
        final=['module']+[f'public import ProfileColumn{k}' for k in range(6)]+header[2:]+lines[stop:]
        (out/'AllProfileColumns.lean').write_text('\n'.join(final)+'\n')


if __name__=='__main__':main()

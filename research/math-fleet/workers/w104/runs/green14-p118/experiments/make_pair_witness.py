"""Prove one explicit new pair exclusion on the original 1146 board from its raw pins."""
from pathlib import Path
import json,sys
from make_probe_branch import literal_list

def create(spec, output):
    src=json.loads(spec.read_bytes())
    p,q=src['p'],src['q']
    a,d=src['row']
    deps={}
    for kind,x,*extra in src['offsets']:
        if kind=='blue':deps[x]=False
        elif kind=='fixed-blue':
            for v in extra:deps[v]=True
        elif kind in ('left','right'):deps[extra[0]]=True
    lines=['import RowExclusions','import SplitPins','namespace Green14Packed.Sweep.RowExclusions.Witness1146',
           'open Green14Packed.Sweep.Iteration',
           'def pins : List (Fin 218 × Bool) := '+literal_list(src['pins']),
           f'theorem edge{p}_{q} {{c : Nat → Bool}} (nr : NoRedTriples c) (nb : NoBlueRuns c)',
           f'    (fixed : agrees c pins) : Incompatible c {p} {q} := by']
    for v,flag in sorted(deps.items()):
        b=str(flag).lower()
        lines.append(f'  have pin{v} : c {v} = {b} := fixed ({v},{b}) (by decide +kernel)')
    lines.extend([f'  intro sel{p} sel{q}',f'  obtain ⟨j, hit⟩ := nb {a} {d} (by decide) (by decide)',
                  '  have casesRow : '+' ∨ '.join(f'j.val = {i}' for i in range(15))+' := by omega',
                  '  rcases casesRow with '+' | '.join(['atOffset']*15)])
    for kind,x,*extra in src['offsets']:
        lines.append(f'  · have h : c {x} = true := by simpa [atOffset] using hit')
        if kind=='blue':
            lines.extend([f'    rw [pin{x}] at h','    contradiction'])
            continue
        hypotheses={x:'h'}
        if kind=='fixed-blue':hypotheses.update({v:'pin'+str(v) for v in extra})
        elif kind=='triple':hypotheses.update({p:f'sel{p}',q:f'sel{q}'})
        else:
            y=p if kind=='left' else q
            hypotheses.update({y:f'sel{y}',extra[0]:f'pin{extra[0]}'})
        pts=sorted(hypotheses)
        assert len(pts)==3 and pts[1]-pts[0]==pts[2]-pts[1]
        lines.append(f'    exact nr {pts[0]} {pts[1]-pts[0]} (by decide) (by decide) ⟨'+
                     ','.join(hypotheses[v] for v in pts)+'⟩')
    lines.extend([f'#print axioms edge{p}_{q}','end Green14Packed.Sweep.RowExclusions.Witness1146'])
    output.write_text('\n'.join(lines)+'\n')
if __name__=='__main__':create(Path(sys.argv[1]),Path(sys.argv[2]))

"""Emit an enlarged envelope for each member of the original Lean anchor groups."""
import argparse
import hashlib
from pathlib import Path
import re


def emit(anchors, table, limit=None):
    raw=anchors.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='4f81c39f2c30103de6e2768cb8c9bf1824f0d255f487148c93b5ff18cbb0a4f7'
    rows=re.findall(r'⟨(\d+), #\[([\d, ]+)\], #\[[\d, ]+\]⟩',raw.decode())
    witness=[tuple(map(int,r.split())) for r in table.read_text().splitlines()[1:]]
    assert len(witness)==len(rows)==1776
    groups=111 if limit is None else limit
    assert 1<=groups<=111
    lines=['import H1N3AnchorNumbers','','namespace N3Envelope','open N3Anchor',
        'set_option maxRecDepth 20000','set_option maxHeartbeats 0','',
        'structure Envelope where','  scale : Nat','  numerator : Array Nat','',
        'def valid (r : Anchor × Envelope) : Bool :=',
        '  decide (0 < r.2.scale) &&',
        '    (List.range 13).all (fun i => decide (coord r.2.numerator i ≤ r.2.scale * coord r.1.center i)) &&',
        '    decide (109 * (r.2.scale*r.1.denominator) ≤ 210 * mass r.2.numerator) &&',
        '    decide (25 * orderedCost r.2.numerator ≤ (r.2.scale*r.1.denominator)^2)','']
    names=[]
    for start in range(0,16*groups,16):
        i=start//16; name=f'pack{i:03}';names.append(name)
        vals=[]
        for (_,raw_center),(mask,pivot,num,den) in zip(rows[start:start+16],witness[start:start+16]):
            w=list(map(int,raw_center.split(','))); u=[v*den if mask>>i&1 else 0 for i,v in enumerate(w)]
            if pivot<13:u[pivot]=num
            vals.append(f'⟨{den}, #['+', '.join(map(str,u))+']⟩')
        lines+=['def '+name+' : List (Anchor × Envelope) :=','  group'+f'{i:03}'+'.zip','    ['+',\n     '.join(vals)+']',
                f'theorem {name}_covers : {name}.map Prod.fst = group{i:03} := rfl',
                f'theorem {name}_valid : {name}.all valid = true := by decide +kernel','']
    lines+=['def packets : List (List (Anchor × Envelope)) := ['+', '.join(names)+']','']
    # A short local fixture uses the same first sixteen original anchor literals.
    target='N3Anchor.groups' if groups==111 else '['+', '.join(f'N3Anchor.group{i:03}' for i in range(groups))+']'
    lines+=['theorem covers : packets.map (List.map Prod.fst) = '+target+' := by',
            '  simp only [packets, '+('groups, ' if groups==111 else '')+'List.map_cons, List.map_nil, '+', '.join(n+'_covers' for n in names)+']',
            'theorem verified : packets.all (fun g => g.all valid) = true := by',
            '  simp only [packets, List.all_cons, List.all_nil, Bool.true_and, '+', '.join(n+'_valid' for n in names)+']','',
            'theorem witness_of_mem {g : List Anchor} (hg : g ∈ '+target+') {a : Anchor} (ha : a ∈ g) :',
            '    ∃ e : Envelope, valid (a,e) = true := by','  rw [← covers] at hg',
            '  obtain ⟨chunk, hc, rfl⟩ := List.mem_map.mp hg','  obtain ⟨⟨a\',e⟩, hp, h⟩ := List.mem_map.mp ha',
            '  change a\' = a at h','  subst a','  exact ⟨e, List.all_eq_true.mp (List.all_eq_true.mp verified chunk hc) _ hp⟩','',
            'end N3Envelope','#print axioms N3Envelope.witness_of_mem','']
    return '\n'.join(lines)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    for arg in ('anchors','table','output'):p.add_argument(arg,type=Path)
    p.add_argument('--groups',type=int)
    a=p.parse_args();a.output.write_text(emit(a.anchors,a.table,a.groups))

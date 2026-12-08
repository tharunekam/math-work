"""Build a Lean certificate from untrusted row witnesses and exact slab lemmas."""
from pathlib import Path
import json
import sys


def frac(ns):
    return '⟨'+','.join(map(str,ns))+'⟩'


def ls(ns):
    return '['+','.join(map(str,ns))+']'


def generate(d, dest):
    w=d['config']['w']; e=d['e']; ns=f'WitegRow{w}'
    ss=d['slabs']; lookup=lambda k: 'WitegSlabs'+str(w)+'.slab_'+str(ss[k]['L'])+'_'+('_'.join(map(str,ss[k]['tags'])) or 'nil')
    head=f"""module
public import WitegRejectedChildren
public import WitegRejectedConfig{w}
public import WitegRejectedSlabs{w}
@[expose] public section
set_option maxRecDepth 64000
set_option maxHeartbeats 20000000
namespace {ns}
open WitegForest WitegRejectedDispatch
"""
    lines=[head]
    for a in d['caps']:
        i=a['id']; L=a['L']; tags=ls(a['tags']); refs=' '.join(lookup(k) for k in a['slabs'])
        lines+=[f'def cap{i} : Fraction := {frac(a["value"])}',
                f'theorem cap{i}_eq : capacity cfg {L} {tags} = cap{i} :=',
                f'  (capacity_from_slabs cfg {L} {tags} _ _ _ _ _ _ {refs}).trans rfl']
    lines += [f'end {ns}','']
    (dest/f'WitegRejectedCaps{w}.lean').write_text('\n'.join(lines))
    head=head.replace('public import WitegRejectedChildren\npublic import WitegRejectedConfig'+str(w)+'\npublic import WitegRejectedSlabs'+str(w),'public import WitegRejectedCaps'+str(w))
    lines=[head]
    for n in d['nodes']:
        i=n['id'];lines += [f'def st{i} : State := ⟨{n["low"]},{ls(n["tags"])},{frac(n["ratio"])}⟩']
    for n in reversed(d['nodes']):
        i=n['id'];depth=n['depth']; typ=n['kind']
        lines+=['',f'theorem closed{i} : (visit cfg {depth} st{i}).unresolved = 0 := by']
        if typ=='lower':
            lines += [f'  exact visit_lower cfg st{i} {depth-1} (lower_decision _ _ rfl)']
        else:
            L=n['L'];k=n['capacity'];args=f'cfg st{i} {L} term{L} cap{k}'
            facts=f'rfl rfl term{L}_eq cap{k}_eq rfl'
            if typ=='upper':
                lines += [f'  exact visit_upper cfg st{i} {depth-1} (upper_decision {args} {facts})']
            else:
                cs=n['children'];opts=ls('some st'+str(v) for v in cs);proof='rfl'
                for v in reversed(cs):
                    proof=f'cons_closed _ _ _ closed{v} ({proof})'
                pairs=ls('('+','.join(map(str,p))+')' for p in ss[n['slab']]['pairs'])
                lines += [f'  have hstates : nextStates st{i} {L} {pairs} = {opts} := (next_checked _ _ _).trans rfl',
                          f'  have children : dispatch cfg st{i} = .children {opts} :=',
                          f'    (children_decision {args} _ {facts} rfl {lookup(n["slab"])}).trans (congrArg _ hstates)',
                          f'  exact visit_children cfg st{i} {depth-1} _ children ({proof})']
    mode='sixHoles' if d['config']['residue'] else 'ordinary'
    lines += ['',f'theorem rejected : (searchMode {w} {e} .{mode}).unresolved = 0 := by',
              '  exact search_closed config_eq rfl closed0','#print axioms rejected',f'end {ns}','']
    (dest/f'WitegRejectedRow{w}.lean').write_text('\n'.join(lines))


if __name__=='__main__':
    generate(json.loads(Path(sys.argv[1]).read_text()),Path(sys.argv[2]))

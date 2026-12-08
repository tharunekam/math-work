"""Emit short-lookahead certificates. Lean checks the generated arithmetic."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
from collections import Counter
import json
import sys
from gen_row import frac,ls


def generate(d,out):
    w=d['config']['w'];z=d['config']['Z'];e=d['e'];ns=f'WitegShortRow{w}'
    denom={t['L']:F(*t['value']) for t in d['termCaps']}
    base=F(*d['config']['base']);target=F(4196191,4194304)
    slabs=d['slabs'];used=set();total=Counter()
    def sym(k):
        s=slabs[k];return 'WitegSlabs'+str(w)+'.slab_'+str(s['L'])+'_'+('_'.join(map(str,s['tags'])) or 'nil')
    entries={};use={}
    for n in d['nodes']:
        kind=n['kind']
        if kind=='children':used.add(n['slab'])
        if kind!='upper':continue
        c=d['caps'][n['capacity']];L=n['L'];tags=n['tags'];qs=c['slabs']
        budget=target/(F(*n['ratio'])*base*denom[L]);floors={q:2*q*min(L,z)-1 for q in tags}
        for k in range(7):
            nsf=[max(L,2*q-1,min((1<<k)*L,floors[q])) for q in tags]
            price=prod((F(x+1,x-1) for x in nsf),start=F(1))
            if price<budget:break
            if k==6:raise ValueError(n)
            for p,v in slabs[qs[k]]['pairs']:
                if v>1:
                    t=min(q for q in tags if v%q==0);floors[t]=min(floors[t],p)
        used.update(qs[:k]);key=(n['capacity'],k)
        if key not in entries:entries[key]=len(entries),price,qs[:k],L,tags
        use[n['id']]=entries[key][0],k
        total[k]+=1
    subset={**d,'slabs':[s for s in slabs if s['id'] in used]}
    (out/'short-trace.json').write_text(json.dumps(subset,separators=(',',':'))+'\n')
    options='set_option maxRecDepth 64000\nset_option maxHeartbeats 20000000\n'
    lines=[f'import WitegRejectedShortInputs\nimport WitegRejectedConfig{w}\nimport WitegRejectedSlabs{w}\n'+options,
           f'namespace {ns}\nopen WitegForest WitegRejectedDispatch WitegRejectedHorizon WitegRow{w}']
    for (i,k),(j,price,refs,L,tags) in entries.items():
        pf='rfl'
        for l in reversed(range(k)):
            pf=f'slabs_cons (j := {l}) {sym(refs[l])} ({pf})'
        lines.extend([f'def pc{j} : Fraction := {frac((price.numerator,price.denominator))}',
                      f'theorem pc{j}_eq : horizonCap cfg {L} {ls(tags)} {k} = pc{j} :=',
                      f'  (horizon_from (c := cfg) (L := {L}) (tags := {ls(tags)}) (k := {k}) ({pf})).trans rfl'])
    lines.append(f'end {ns}')
    (out/f'WitegShortCaps{w}.lean').write_text('\n'.join(lines)+'\n')
    lines=[f'import WitegShortCaps{w}\n'+options,f'namespace {ns}\nopen WitegForest WitegRejectedDispatch WitegRejectedHorizon WitegRow{w}']
    for n in d['nodes']:
        lines.append(f'def s{n["id"]} : State := ⟨{n["low"]},{ls(n["tags"])},{frac(n["ratio"])}⟩')
    for n in reversed(d['nodes']):
        i=n['id'];dep=n['depth'];kind=n['kind'];lines.append(f'theorem c{i} : (visit cfg {dep} s{i}).unresolved = 0 := by')
        if kind=='lower':
            lines.append(f'  exact visit_lower cfg s{i} {dep-1} (lower_decision _ _ rfl)')
        elif kind=='upper':
            j,k=use[i];L=n['L']
            lines.append(f'  exact prune_at_horizon cfg s{i} {dep-1} {L} {k} term{L} pc{j} (by decide) rfl term{L}_eq pc{j}_eq (by decide) (by decide) (by decide) rfl')
        else:
            L=n['L'];sel=n['slab'];pairs=ls('('+','.join(map(str,p))+')' for p in slabs[sel]['pairs'])
            opts=ls('some s'+str(v) for v in n['children']);pf='rfl'
            for v in reversed(n['children']):pf=f'cons_closed _ _ _ c{v} ({pf})'
            lines.extend([f'  apply expand_or_prune cfg s{i} {dep-1} {L} {pairs} rfl rfl {sym(sel)}',
                          f'  have h : checkedNext s{i} {L} {pairs} = {opts} := rfl',
                          f'  exact h.symm ▸ ({pf} : (WitegTreeTraversal.childrenCount (visit cfg {dep-1}) {opts}).unresolved = 0)'])
    mode='sixHoles' if d['config']['residue'] else 'ordinary'
    lines += [f'theorem rejected : (searchMode {w} {e} .{mode}).unresolved = 0 := search_closed config_eq rfl c0','#print axioms rejected',f'end {ns}']
    (out/f'WitegShortRow{w}.lean').write_text('\n'.join(lines)+'\n')
    (out/'short-counts.json').write_text(json.dumps(dict(base=w,nodes=len(d['nodes']),full_slabs=len(slabs),needed_slabs=len(used),upper_by_windows=total),indent=2)+'\n')
if __name__=='__main__':
    generate(json.loads(Path(sys.argv[1]).read_text()),Path(sys.argv[2]))

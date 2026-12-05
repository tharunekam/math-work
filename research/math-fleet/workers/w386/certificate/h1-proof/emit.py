"""Emit a direct semantic proof for a trimmed H1 endpoint certificate."""
from pathlib import Path
import json,sys
from trim import data,Q

def bit(x): return 'true' if x else 'false'
def build(key):
    spec=json.loads((Q/(key+'.json')).read_text())
    units,variables,rows=data(key)
    assert spec['units']==list(map(list,units))
    units=[u for u in units if any(tuple(rows[j-1][0])==('unit',*u) for j in spec['core'])]
    ns='W386H1'+key
    lines=['import EndpointBase','namespace '+ns,'open W386Endpoint W40Rules W40Coloring W40Atoms']
    clauses={i+1:c for i,(_,c) in enumerate(rows)}
    step_ids={j:i for i,(j,_,_) in enumerate(spec['steps'])}
    core=spec['core']
    for i in sorted({abs(l) for j in core for l in clauses[j]} | {abs(l) for _,c,_ in spec['steps'] for l in c}):
        kind,*points=variables[i-1]
        lines.append(f'abbrev a{i} : Atom := {kind} '+ ' '.join(map(str,points)))
    lines.append('def units : List W40Rules.Unit := ['+','.join(f'(({a},{b},{c}),{bit(t)})' for a,b,c,t in units)+']')
    def typ(l): return f'v a{abs(l)} = {bit(l<0)}'
    def ctype(cl): return ' → '.join([*(typ(l) for l in cl),'False'])
    lines+=['variable {v : Atom → Bool}']
    for j in core:
        rule,*args=rows[j-1][0]
        desc='.'+rule+' '+' '.join(bit(t) if isinstance(t,bool) else str(t) for t in args)
        lines.append(f'theorem s{j} (h : Rules v units) : {ctype(clauses[j])} := h ({desc}) (by decide)')
    for j,cl,refs in spec['steps']:
        clauses[j]=cl
        idx=step_ids[j]
        lines.append(f'theorem p{idx} (h : Rules v units) : {ctype(cl)} := by')
        known={l:f'x{i}' for i,l in enumerate(cl)}
        if cl: lines.append('  intro '+' '.join(known.values()))
        for i,ref in enumerate(refs):
            rc=clauses[ref]
            assert not any(-l in known for l in rc)
            un=[l for l in rc if l not in known]
            assert len(un)<=1
            args=' '.join(known.get(l,'z') for l in rc)
            call=f'{"p"+str(step_ids[ref]) if ref in step_ids else "s"+str(ref)} h {args}'
            if un:
                forced=un[0]
                lines.append(f'  have t{i} : {typ(-forced)} := force (fun z => {call})')
                known[-forced]=f't{i}'
            else:
                assert i==len(refs)-1
                lines.append('  exact '+call)
    last=step_ids[spec['steps'][-1][0]]
    lines+=['theorem endpoint (g : Coloring) (hp : Packet g)']
    lines.extend(f'    (h{i} : g {a} {b} {c} = {bit(t)})' for i,(a,b,c,t) in enumerate(units))
    lines+=['    : Outcome g := by','  apply Classical.byContradiction;intro hn',
            '  apply p'+str(last)+' (v:=atomValue g)','  apply rules hp hn',
            '  intro u hu','  simp only [units, List.mem_cons, List.not_mem_nil, or_false] at hu',
            '  rcases hu with '+' | '.join(['rfl']*len(units))]
    lines.extend(f'  · exact h{i}' for i in range(len(units)))
    lines+=['#print axioms endpoint','end '+ns]
    dest=Q/(ns+'.lean');dest.write_text('\n'.join(lines)+'\n')
    return dest
if __name__=='__main__':print(build(sys.argv[1]))

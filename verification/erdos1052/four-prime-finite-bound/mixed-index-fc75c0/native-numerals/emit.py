"""Render exact Nat divisibility statements for every source row without machine-width bounds."""
import json
from pathlib import Path
base=Path(__file__).resolve().parent
rows=json.loads((base/'rows.json').read_text())
assert [w['r'] for w in rows if w['p']]==[2659]
assert len(rows)==138
rows.append(dict(r=2659,p=2659,d=2659**2,F=1640305193,path=[],terminal=[]))
def header(module='ResidualNumeralRules'):
    return f'import {module}\n\nnamespace ResidualNumerals\n\nset_option maxHeartbeats 5000000\nset_option maxRecDepth 20000\n\n'
def spec(d,source,dest):
    if source==2:
        return (f'{dest} ∣ 4 ^ {d} + 1',f'root_divides 4 {d} {dest} {(d.bit_length()+3)//4} (by decide) (by decide) (by decide +kernel)')
    return (f'{dest} ∣ {source} + 1','by decide +kernel')
def render(w):
    r,p,d=w['r'],w['p'],w['d']
    F,path,end=w['F'],w['path'],w['terminal']
    assert d==r*(p or 1)
    facts=[]
    if F:
        facts.extend([spec(d,2,F),(f'{F} % 3 = 2','by decide +kernel'),(f'Nat.gcd {F} (2*5*23*41*53*97) = 1','by decide +kernel')])
    else:
        known={2};donors=[]
        for s,q in path:
            assert s in known;known.add(q)
            facts.append(spec(d,s,q))
        q,*ds=end
        assert len(set(ds))==len(ds)
        for s in ds:
            assert s in known
            facts.append(spec(d,s,q**(3-len(ds))))
        # Exclude duplicates without reordering membership derivations.
        facts=list(dict.fromkeys(facts))
    name='cert_'+str(d)
    parts=[p for p,_ in facts];proofs=[pr for _,pr in facts]
    prop=' ∧\n    '.join(parts)
    body=proofs[0] if len(proofs)==1 else '⟨'+',\n    '.join(proofs)+'⟩'
    return f'theorem {name} :\n    {prop} :=\n  {body}\n\n'
for i in range(3):
    group=rows[i*46:(i+1)*46 if i<2 else None]
    module=f'ResidualNumeralRows{i+1}'
    out=header()+''.join(render(w) for w in group)
    out+='#print axioms cert_'+str(group[-1]['d'])+'\nend ResidualNumerals\n'
    (base/(module+'.lean')).write_text(out)

# The finite-window proof is generated independently using sixteen-index blocks.

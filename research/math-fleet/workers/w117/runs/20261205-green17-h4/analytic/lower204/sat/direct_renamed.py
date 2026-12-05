"""Write a selected retained LRAT interval with page-local labels and direct kernel numeral arguments."""
from pathlib import Path
import argparse,hashlib,json
a=argparse.ArgumentParser();a.add_argument('cnf',type=Path);a.add_argument('lrat',type=Path);a.add_argument('start',type=int);a.add_argument('length',type=int);a.add_argument('out',type=Path);q=a.parse_args()
with q.cnf.open() as f:
    f.readline();db={i:tuple(map(int,l.split()))[:-1] for i,l in enumerate(f,1)}
steps=[]
with q.lrat.open() as f:
    for i,line in enumerate(f):
        row=list(map(int,line.split()));g=row[0];j=row.index(0,1);db[g]=tuple(row[1:j]);hs=row[j+1:-1]
        if i>=q.start:steps.append((g,hs))
        if len(steps)==q.length:break
assert len(steps)==q.length
ids=sorted({g for g,hs in steps}|{v for _,hs in steps for v in hs})
variables=sorted({abs(l)-1 for g in ids for l in db[g]})
rank={v:i for i,v in enumerate(variables)}
words={g:sum(1<<k for k in {2*rank[abs(l)-1]+int(l>0) for l in db[g]}) for g in ids}
name=q.out.stem;lines=['import ScheduledRup',f'namespace Green17Direct.{name}','open Green17PackedRup','set_option maxHeartbeats 0','set_option maxRecDepth 100000','']
for g in ids:lines.append(f'private def m{g} : Nat := 0x{words[g]:x}')
lines.append('')
claims=[]
for g,hs in steps:
    killed=words[g];terms=[];closed=False
    for j,h in enumerate(hs):
        diff=words[h]&~killed
        if not diff:
            closed=True;assert j+1==len(hs)
            terms.append(f'(m{h},0)')
        else:
            assert diff&(diff-1)==0;unit=diff.bit_length()-1;killed|=1<<(unit^1)
            terms.append(f'(m{h},{unit})')
    assert closed
    packed='['+','.join(terms)+']'
    lines.append(f'private def r{g} : List (Nat × Nat) := '+packed)
    lines.append(f'theorem check{g} : scheduled m{g} r{g}=true := by decide +kernel')
    lines.append(f'theorem kernel{g} : run m{g} (r{g}.map Prod.fst)=true := scheduled_implies_run _ _ check{g}')
    claims.append(f'scheduled m{g} r{g}=true')
lines+=['','theorem checked : '+' ∧ '.join(claims)+' := ⟨'+','.join(f'check{g}' for g,hs in steps)+'⟩',
        '#print axioms checked',f'#print axioms kernel{steps[-1][0]}',f'end Green17Direct.{name}','']
source='\n'.join(lines);q.out.write_text(source)
receipt={'start':q.start,'steps':len(steps),'global_ids':[g for g,_ in steps],'hint_count':sum(len(h) for _,h in steps),'global_variables':variables,'rows':len(ids),'source_sha256':hashlib.sha256(source.encode()).hexdigest(),'source_bytes':len(source.encode())}
q.out.with_suffix('.json').write_text(json.dumps(receipt,separators=(',',':'))+'\n')
print({k:v for k,v in receipt.items() if k not in ('global_ids','global_variables')},flush=True)

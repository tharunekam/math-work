"""Bind each directly checked proof input to its original source CNF without materializing a second model."""
from pathlib import Path
import json,re,sys
prefix,instance,namespace,tag=sys.argv[1:5]
base=Path.cwd()
spec=json.loads((base/'manifest.json').read_text())
owners={int(k):v for k,v in json.loads((base/'initial-map.json').read_text()).items()}
with (base/'input.cnf').open() as f:
    header=next(f).split()
    rows=[None]+[tuple(map(int,r.split()))[:-1] for r in f]
assert len(rows)==int(header[3])+1
groups={}
for clause,(short,index) in sorted(owners.items()):groups.setdefault(index,[]).append(clause)
def row(c):return '['+','.join('('+str(abs(x)-1)+','+str(x>0).lower()+')' for x in c)+']'
def emit(name,lines):(base/(name+'.lean')).write_text('\n'.join(lines)+'\n')
for k,ids in groups.items():
    key=f'Input{k:03}'
    rowspec=lambda g:'('+str(g-1)+','+row(rows[g])+')'
    lines=['import '+instance,'import DirectPhysical','import Bool'+key,'namespace Green17BoolProof',
        'set_option maxRecDepth 100000','set_option maxHeartbeats 0',
        'private def supports : List (Nat × Green17Direct.Row) := [',',\n'.join(rowspec(g) for g in ids),']',
        'private theorem binding : supports.all (Green17Direct.fits '+namespace+'.input)=true := by decide +kernel',
        f'theorem fromSource{k} (v : Nat → Bool) (model : {namespace}.input.eval v=true) : {key} v := by','  constructor']
    for g in ids:
        q=rowspec(g)
        lines.extend([f'  · exact Green17Direct.physical {namespace}.input v model {q}',f'      (List.all_eq_true.mp binding {q} (by decide))'])
    lines+=['end Green17BoolProof']
    emit(f'BoolSource{k:03}',lines)
last=spec['pages'][-1]['page']
lines=['import '+instance,'import BoolFacts'+f'{last:04}']+[f'import BoolSource{k:03}' for k in groups]+['namespace '+namespace,
    'open Green17BoolProof','set_option maxRecDepth 100000','set_option maxHeartbeats 0',
    'theorem checked : input.Unsat := by','  intro v','  cases h : input.eval v with','  | false => rfl',
    '  | true => exact False.elim (no_model v ⟨'+','.join(f'fromSource{k} v h' for k in groups)+'⟩)',
    '#print axioms checked','end '+namespace]
emit(tag,lines)
names=[]
for f in list(base.glob('Bool*.lean'))+[base/(tag+'.lean')]:
    name=f.stem
    t=f.read_text().replace('Green17BoolProof',prefix+'.DirectFacts')
    t=re.sub(r'\bBool(ElimBase|Clauses\d+|InputModel|Input\d+|Facts\d+|Steps\d+|Source\d+)',r''+prefix+r'\1',t)
    if name.startswith('Bool'):f.unlink();name=prefix+name[4:]
    (base/(name+'.lean')).write_text(t)
    names.append(name)
plan=[prefix+'ElimBase']+sorted(n for n in names if n.startswith(prefix+'Clauses'))+sorted(n for n in names if n.startswith(prefix+'Input') and n!=prefix+'InputModel')+[prefix+'InputModel']+sorted(n for n in names if n.startswith(prefix+'Steps'))+sorted(n for n in names if n.startswith(prefix+'Facts'))+sorted(n for n in names if n.startswith(prefix+'Source'))+[tag]
assert len(plan)==len(names)==len(set(plan))
(base/'compile-plan.json').write_text(json.dumps(plan)+'\n')

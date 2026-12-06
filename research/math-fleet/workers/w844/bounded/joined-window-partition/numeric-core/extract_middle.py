from pathlib import Path
import re,json,hashlib
p=Path(__file__).resolve().parent
source=next((p.parent/'proofs' if (p.parent/'proofs').is_dir() else p.parent/'four-clean/proofs').glob('*.H2.lean'))
src=source.read_text().splitlines()
namespaces=[]
scopes=[]
variables=[]
definitions={}
opens=[]
def prefixes(names):
    return ['.'.join(names[:i]) for i in range(len(names),-1,-1)]
def join(a,b):return a+'.'+b if a else b
def resolve(tok):
    contexts=prefixes(namespaces)
    values=[join(ns,tok) for ns in contexts]
    values.extend(join(ns,tok) for ns in reversed(opens))
    for v in values:
        if v in definitions:return v
    return None
for i,line in enumerate(src):
    if line=='section' or line.startswith('namespace '):
        scopes.append((list(namespaces),list(opens),list(variables)))
        if line.startswith('namespace '):namespaces+=line.split()[1].split('.')
        continue
    if line=='end' or line.startswith('end '):
        namespaces,opens,variables=scopes.pop()
        continue
    if line.startswith('open '):
        for name in line.split()[1:]:
            if not re.fullmatch(r'[A-Z][A-Za-z0-9_.]*',name):continue
            cand=[join(ns,name) for ns in prefixes(namespaces)]
            valid=next((s for s in cand if any(k.startswith(s+'.') for k in definitions)),None)
            if valid:opens.append(valid)
        continue
    if line.startswith('variable (chunk '):
        variables.append(line);continue
    m=re.match(r'^(private )?(?:(?:noncomputable|protected) )?(?:def|abbrev|structure) ([\w.]+)\b',line)
    if not m:continue
    j=i+1
    while j<len(src) and src[j].startswith((' ','|')):j+=1
    data='\n'.join(src[i:j])
    ns='.'.join(namespaces);full=join(ns,m[2])
    refs=set()
    for tok in re.findall(r"(?<![\w.])[a-zA-Z][\w'.]*(?![\w.])",data):
        for v in [tok.rstrip('.'),'.'.join(tok.rstrip('.').split('.')[:-1])]:
            if not v:continue
            r=resolve(v)
            if r:refs.add(r)
    definitions[full]={'src':data,'line':i+1,'scope':ns,'opens':list(opens),'variables':list(variables),'refs':sorted(refs)}
target='W844MiddleSlice4_1.Joined.run'
selected=set()
def visit(name):
    if name in selected:return
    selected.add(name)
    for q in definitions[name]['refs']:visit(q)
visit(target)
names={definitions[n]['scope'] for n in selected}
out=['module','public import Init.Data.Nat.Bitwise.Lemmas','', '@[expose] public section','noncomputable section','local notation "ℕ" => Nat','local notation "ℤ" => Int','']
records=[]
for name,v in sorted(definitions.items(),key=lambda it:it[1]['line']):
    if name not in selected:continue
    scope=v['scope']
    opens=[ns for ns in v['opens'] if ns in names]
    out.extend(['namespace '+scope,*['open _root_.'+s for s in opens],*v['variables'],v['src'],'end '+scope,''])
    records.append({'name':name,'source_line':v['line'],'sha256':hashlib.sha256((v['src']+'\n').encode()).hexdigest(),'direct_deps':v['refs']})
(p/'JoinedNumericCore.lean').write_text('\n'.join(out)+'end\n')
(p/'joined-core-map.json').write_text(json.dumps({'input_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'declarations':records},indent=2)+'\n')
print(len(selected),len(definitions),[r['name'] for r in records])

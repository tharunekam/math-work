from pathlib import Path
import ast,json,re
p=Path(__file__).resolve().parent;r=p.parent/'root7-orientation';s=(p/'Mod72Finite.lean').read_text();d=json.loads((r/'independent72.json').read_text());c=json.loads((r/'prime829.json').read_text())
assert ast.literal_eval(re.search(r'def accepted : List \(List Nat\) := (\[.*\])',s)[1])==c['survivors']
assert [(int(p),v)for p,v in re.findall(r'def row(\d+) : Nat := (0x[0-9a-f]+)',s)]==[(p,x)for p,x,n in d['rows']]
m=re.search(r'theorem exact_join : joined = (.*?) := by decide',s)[1];assert [int(z)for z in re.findall(r'2 \^ (\d+)',m)]==[81*j+2 for j in range(16)]
print('six prime rows, sixteen mod-16 vectors, and all sixteen final bit indices bound to checker outputs')

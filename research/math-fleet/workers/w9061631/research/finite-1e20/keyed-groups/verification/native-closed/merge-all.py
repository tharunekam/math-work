from pathlib import Path
import hashlib,json
source=Path('local-packets/numeral-safe/native-ground')
out=Path('local-packets/numeral-safe/verified-native-376')
lines=(source/'KeyedNumerical.lean').read_text().splitlines()
plan=json.loads((source/'plan.json').read_text())
lines.append('namespace NumericalReceipt')
names=[]
for row in sorted(plan,key=lambda row:(row["category"]=="passPart",row["file"])):
    part=(source/row['file']).read_text().splitlines()
    ds=[s for s in part if s.startswith(('theorem ','#print axioms '))]
    assert len(ds)==2*len(row['assertions'])
    names.extend('NumericalReceipt.'+s for s in row['assertions'])
    lines.extend(ds)
lines.append('end NumericalReceipt')
prefix=(out/'RegisteredCoverage.lean').read_text().splitlines()
lines.extend(prefix[prefix.index('namespace NumericalCoverage'):])
names.extend('NumericalCoverage.'+x.split()[-1] for x in prefix if x.startswith('#print axioms '))
assert len(names)==len(set(names))==376
data='\n'.join(lines)+'\n'
(out/'AllRegisteredNumerical.lean').write_text(data)
(out/'expected.json').write_text(json.dumps(names,indent=2)+'\n')
print(json.dumps({'goals':len(names),'bytes':len(data.encode()),'sha256':hashlib.sha256(data.encode()).hexdigest()}),flush=True)

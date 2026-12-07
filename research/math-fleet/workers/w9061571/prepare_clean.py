from pathlib import Path
import json,subprocess,yaml
D=Path(__file__).resolve().parent
m=json.loads((D/'certificate/fork-check.json').read_bytes())
s=(D.parent/'w870/w870-clean.yml').read_text()
s=s.replace('w870','w9061571').replace('W870 Erdős 107','W9061571 A262982')
s=s.replace('Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H4','oeis-a262982.R2.H1')
s=s.replace('74967d26e32a29e4d27f9740ee49e2b831827184',m['parent_blob'])
s=s.replace('06cd5d7ca774aca34962f06f7da8930c77329716',m['source_blob'])
s=s.replace('a28866335be6e6ec6007f52f7bcf496ab0a67b6941fb8e770d02d557fcbfed64',m['source_sha256'])
s=s.replace('/reductions/Erdos107.erdos_107*.lean','/reductions/oeis-a262982.R2.lean\n            /statements/oeis-a262982.lean')
s=s.replace('= 324382','= '+str(m['source_bytes']))
s=s.replace('          pn=${TARGET%.*}\n','')
s=s.replace('OMA.R_${pn//./_}.${TARGET##*.}','OMA.R_oeis_a262982_R2.H1')
needle='          test "$(git -C canonical rev-parse "HEAD:$parent")" = "$PARENT_BLOB"\n'
assert needle in s
s=s.replace(needle,needle+'          test "$(git -C canonical rev-parse HEAD:statements/oeis-a262982.lean)" = "'+m['statement_blob']+'"\n')
for t in yaml.safe_load(s)['jobs']['verify']['steps']:
 if t.get('run'):subprocess.run(['bash','-n'],input=t['run'],text=True,check=True)
(D/'w9061571-clean.yml').write_text(s)
print('All exact immutable-source and original-checker steps parsed')

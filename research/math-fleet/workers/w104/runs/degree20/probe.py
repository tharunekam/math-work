"""Extract pure arithmetic declarations from the actual degree-20 packet."""
from pathlib import Path
import re, hashlib
root = Path(__file__).resolve().parent / 'verified-sources'
modules=[root / ('TwentyCensus' + part + '.lean') for part in ('Field', 'Projection', 'Families', 'Exact')]
data={}
for path in modules:
 for sec in path.read_text().split('\nsection\n')[1:]:
  sec=sec.split('\nend\n')[0]
  m=re.search(r'^(?:noncomputable )?(?:def|theorem) ([A-Za-z][\w]*)\b',sec,re.M)
  if m:
   begin=sec.find('set_option')
   block=sec[begin if begin>=0 else m.start():]
   data[m[1]]=block.replace('ℕ','Nat')
wanted=['tenGoodBit','twentyProjectedSeed','twentyRefExponent','twentyChartNormCode','twentyChartRestrict','twentyNormalizeCheck','twenty_normalization_table','twentyLiftWord','twentyLiftCode','twentyPositiveLift','twentyLiftCheck','twenty_lift_table','twentyRejectCode','twentyRestrictedRows','twentySubfieldChartCheck','twenty_rejected_projection_chart','twentyAgreementShift','twenty_agreement_numeric_inputs']
wanted+=['twentyFullLogBlock'+str(i).zfill(2) for i in range(12)]
wanted+=['twentyLogGroups','twentyLogIndexCheck','twenty_log_indices_certified']
f=Path('/tmp/d40-degree20-pure.lean')
text='prelude\nimport Init.Data.List.Range\nimport Init.Data.List.Lemmas\nimport Init.Data.Nat.Gcd\nimport Init.Data.Nat.Bitwise.Lemmas\nimport Init.Data.Fin.Lemmas\nimport Init.RCases\nimport Init.Omega\n\nnamespace MathFleet.W23.A401119\n'
for name in wanted: text+=data[name]+'\n\n'
text += '\n'.join('#print axioms '+n for n in wanted if n.startswith('twenty_'))+'\nend MathFleet.W23.A401119\n'
f.write_text(text)
print(len(text),hashlib.sha256(f.read_bytes()).hexdigest())

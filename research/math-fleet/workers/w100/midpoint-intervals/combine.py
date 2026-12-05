"""Generate ordinary Lean modules for the nine recovered certificate proofs.

Each conclusion imports 24 small proofs. This allows the kernel to check large
rational identities separately using the same shared arithmetic definitions.
"""
import argparse
from pathlib import Path
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('generated', type=Path)
parser.add_argument('output', type=Path)
args = parser.parse_args()
g = args.generated
out = args.output
out.mkdir(parents=True, exist_ok=True)
(out/'LICENSE').write_bytes((g/'LICENSE').read_bytes())
v=(g/'VerifyIntervals.lean').read_text()
base=v[:v.index('private def weights1 :')].replace('private def ', 'def ')
base += '''
theorem rows_ext {u v : Row} (a:u.a=v.a) (b:u.b=v.b) (c:u.c=v.c)
    (i:u.internal=v.internal) (r:u.rhs=v.rhs) : u=v := by
  cases u; cases v; simp_all

theorem signs_ext {u v : SignWitness} (a:u.scale=v.scale) (b:u.leftRoot=v.leftRoot)
    (c:u.rightRoot=v.rightRoot) (d:u.square=v.square) (e:u.core=v.core)
    (f:u.depth=v.depth) : u=v := by cases u; cases v; simp_all

theorem certificates_ext {u v : MixedCertificate} (a:u.weights=v.weights)
    (b:u.tests=v.tests) (c:u.ratio=v.ratio) (d:u.aSign=v.aSign)
    (e:u.cSign=v.cSign) (f:u.detSign=v.detSign) : u=v := by
  cases u; cases v; simp_all

end SpectralAudit
'''
(out/'W100IntervalCommon.lean').write_text(base)
for n in range(1,10):
 t=(g/f'SignCase{n}.lean').read_text()
 compact=v[v.index(f'private def weights{n} :'):v.index(f'theorem case{n}_checks')].replace('private def ','def ').replace(f'def case{n} :','def compact :')
 li=t[t.index(f'private def row{n} :'):t.index('theorem sign_check0 ')]
 li=li.replace(f'private def row{n} :','def literalRow :').replace(f'def case{n} :','def published :')
 namespace=f'SpectralAudit.Case{n}'
 d=f'import W100IntervalCommon\nnoncomputable section\nnamespace {namespace}\nopen SpectralAudit.IntervalPolynomial\nlocal notation "ℚ" => Rat\n'+compact+li+f'end {namespace}\n'
 (out/f'W100Data{n}.lean').write_text(d)
 checks=[]
 for f in ['a','b','c','internal','rhs']:
  checks.append((f'weighted_{f}',f'row{n}.{f} = literalRow.{f}'))
  checks.append((f'published_{f}',f'published.combined.{f} = literalRow.{f}'))
 for f,method in [('a','aSign'),('c','cSign'),('determinant','detSign')]:
  w=f'published.{method}'
  checks.append((f'core_{f}',f'spectralCore literalRow.{f} {w}.scale {w}.leftRoot {w}.rightRoot {w}.square = {w}.core'))
 for num,prop in re.findall(r'theorem sign_check(\d+) : (.*) := by decide \+kernel',t):
  checks.append((f'verified_{num}',re.sub(r'\brow'+str(n)+r'\b','literalRow',prop.replace(f'case{n}.','published.'))))
 names=[]
 for name,prop in checks:
  gn='W100Proof'+str(n)+'_'+name
  names.append(gn)
  body=f'import W100Data{n}\nnamespace {namespace}\nopen SpectralAudit.IntervalPolynomial\nset_option maxRecDepth 120000 in\nset_option maxHeartbeats 100000000 in\ntheorem {name} : {prop} := by decide +kernel\nend {namespace}\n'
  (out/(gn+'.lean')).write_text(body)
 combine='\n'.join('import '+k for k in names)+f'\nnamespace {namespace}\n'
 combine+=f'''
theorem compact_verified : compact.verify = true := by
  have rowEq : row{n} = literalRow :=
    rows_ext weighted_a weighted_b weighted_c weighted_internal weighted_rhs
  have physical : published.combined = literalRow :=
    rows_ext published_a published_b published_c published_internal published_rhs
'''
 for f,method in [('a','aSign'),('c','cSign'),('determinant','detSign')]:
  w=f'published.{method}'
  combine+=f'''  have eq_{f} : compact.{method} = {w} := by
    apply signs_ext (u := compact.{method}) (v := {w}) rfl rfl rfl rfl ?_ rfl
    change spectralCore row{n}.{f} {w}.scale {w}.leftRoot {w}.rightRoot {w}.square = {w}.core
    rw [rowEq]
    exact core_{f}
'''
 combine+='''  have same : compact = published :=
    certificates_ext (u := compact) (v := published) rfl rfl rfl eq_a eq_c eq_determinant
  rw [same, MixedCertificate.verify, physical]
  simp [SignWitness.verify, '''+', '.join(f'verified_{i}' for i in range(11))+']\n#print axioms compact_verified\nend '+namespace+'\n'
 (out/f'W100Conclusion{n}.lean').write_text(combine)
 conditional = f'import W100Data{n}\nnamespace {namespace}\nopen SpectralAudit.IntervalPolynomial\n' + combine[combine.index('theorem compact_verified '):]
 conditional = conditional.replace('theorem compact_verified :', 'theorem compact_verified ' +
     '\n'.join(f'    ({name} : {prop})' for name,prop in checks) + ' :')
 (out/f'W100Conditional{n}.lean').write_text(conditional)

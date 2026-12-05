"""Reconstruct the 27 positive-polynomial certificates from Jones's nine rows."""
import argparse
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SIGN = re.compile(r'⟨([^,\n]+), (false|true), (false|true),\s*(\[[^\]]+\]),\s*(\[[^\]]+\]), (\d+)⟩')
CASE = re.compile(r'(def case(\d+) : MixedCertificate :=.*?)\n\n(private def row\2 : Row :=.*?)\n\n(?=private theorem case\2_combined)', re.S)


def core_fixture(modules, helpers):
    original = (modules/'IntervalPolynomial.lean').read_text()
    blocks = []
    for f in ['plus','times','affine','trim']:
        blocks.append(re.search(r'^def '+f+r'\b.*?(?=\n\n)', original, re.M|re.S)[0])
    row = (modules/'SpectralForm.lean').read_text()
    structure = re.search(r'^structure Row where.*?(?=\n\n)',row,re.M|re.S)[0]
    det = re.search(r'^def Row.determinant.*?(?=\n\n)',row,re.M|re.S)[0]
    return ("import Init.Data.Rat.Lemmas\n\nnoncomputable section\nnamespace SpectralAudit\n"
            "local notation \"ℚ\" => Rat\nset_option maxRecDepth 150000\n"
            "set_option maxHeartbeats 100000000\n"
            "namespace IntervalPolynomial\n"+'\n\n'.join(blocks)+
            '\nend IntervalPolynomial\nopen IntervalPolynomial\n\n'+structure+'\n\n'+det+
            '\n\n'+helpers.split('private def spectralSign')[0])


def declaration(modules, filename, name):
    text = (modules/(filename+'.lean')).read_text()
    pattern=r'^(?:private )?(?:def|structure) '+re.escape(name)+r'\b.*?(?=\n\n|\n(?:private )?(?:def|structure|theorem|lemma) )'
    return re.search(pattern,text,re.M|re.S)[0]


def weighted_prelude(modules):
    groups = [
        ('SpectralForm',['Row.zero','Row.add','Row.scale']),
        ('SpectralTable',['physicalRows']),
        ('SpectralCertificateRows',['normRow','weightedRows'])]
    return '\n\n'.join(declaration(modules,f,n) for f,names in groups for n in names)


def main(modules, out):
    for filename, digest in json.loads((HERE/'source-sha256.json').read_text()).items():
        if hashlib.sha256((modules/filename).read_bytes()).hexdigest() != digest:
            raise ValueError(f'Unexpected source content in {filename}')
    out.mkdir(parents=True,exist_ok=True)
    (out/'LICENSE').write_bytes((HERE/'LICENSE-Jones.txt').read_bytes())
    raw = (modules/'SpectralIntervals.lean').read_text()
    helpers = (HERE/'Recover.lean').read_text()
    fixture = [core_fixture(modules, helpers), weighted_prelude(modules)]
    checks = []
    names = []
    cases = []
    def rewrite(match):
        c, n, row = match.groups()
        fields = iter(['a','c','determinant'])
        weights = re.search(r'⟨(\[[^\n]*\]),',c)[1]
        bounds = re.search(r'CertificateRows.weightedRows case'+n+r'\.weights (.*?) :=',raw)[1]
        defined = (f'private def weights{n} : List ℚ := {weights}\n\n'
                   f'private def row{n} : Row := CertificateRows.weightedRows weights{n} {bounds}')
        fixture.append(defined.replace('CertificateRows.',''))
        literal = row.replace('private def row'+n, 'private def literalRow'+n)
        fixture.append(literal)
        for f in ['a','b','c','internal','rhs']:
            fixture.append(f'theorem row{n}_{f}_recovered : row{n}.{f} = literalRow{n}.{f} := by decide +kernel')
            checks.append(f'row{n}_{f}_recovered')
        def sign(m):
            scale, left, right, square, original, depth = m.groups()
            field = next(fields)
            application = f'row{n}.{field} ({scale}) {left} {right} {square}'
            name = f'case{n}_{field}_recovered'
            fixture.append(f'theorem {name} : spectralCore {application.replace(f"row{n}.",f"literalRow{n}.")} =\n  {original} := by decide +kernel')
            checks.append(name)
            names.append(name)
            return f'spectralSign {application} {depth}'
        new, count = SIGN.subn(sign,c)
        assert count == 3
        cases.append(n)
        return defined+'\n\n'+new.replace(weights,'weights'+n,1)+'\n\n'
    packed = CASE.sub(rewrite,raw)
    packed=re.sub(r'^  _ = row(\d+) := by\n    apply CertificateRows.row_eq\n    all_goals as_aux_lemma => decide \+kernel',
                  r'  _ = row\1 := rfl',packed,flags=re.M)
    assert cases == list(map(str, range(1,10))) and len(names)==27
    packed = packed.replace('local macro "verify_interval"',helpers+'\nlocal macro "verify_interval"')
    (out/'SpectralIntervals.lean').write_text(packed)
    stored_rows = packed
    for m in CASE.finditer(raw):
        original_case, n, original_row = m.groups()
        weights = re.search(r'⟨(\[[^\n]*\]),', original_case)[1]
        first = stored_rows.index(f'private def weights{n} :')
        next_case = stored_rows.index(f'def case{n} :', first)
        stored_rows = stored_rows[:first] + original_row + '\n\n' + stored_rows[next_case:]
        stored_rows = stored_rows.replace(f'  ⟨weights{n},', f'  ⟨{weights},', 1)
        original_comparison = (f'  _ = row{n} := by\n    apply CertificateRows.row_eq'
                               '\n    all_goals as_aux_lemma => decide +kernel')
        assert original_comparison in raw
        stored_rows = stored_rows.replace(f'  _ = row{n} := rfl', original_comparison, 1)
    (out/'SpectralIntervalsLiteralRows.lean').write_text(stored_rows)

    for n in cases:
        parts=[x for x in fixture if not x.startswith('theorem ')]
        name_list=[k for k in checks if re.match(r'^(case|row)'+n+r'_',k)]
        parts.extend(x for x in fixture if any(x.startswith('theorem '+k+' ') for k in name_list))
        parts.extend('#print axioms '+k for k in name_list)
        parts.append('end SpectralAudit')
        (out/f'AuditCase{n}.lean').write_text('\n\n'.join(parts)+'\n')
    verifier = [core_fixture(modules, helpers), weighted_prelude(modules)]
    for origin, decls in [
            ('IntervalPolynomial', ['lower','check','SignWitness','SignWitness.product','SignWitness.verify']),
            ('RatioBounds', ['RatioWitness','RatioWitness.linear','RatioWitness.quadratic','RatioWitness.verify']),
            ('SpectralTable',['denominator','firstNumerator','secondNumerator']),
            ('MixedCertificate',['NormTest','NormTest.row','MixedCertificate','MixedCertificate.combined',
                                 'MixedCertificate.validWeights','MixedCertificate.verify'])]:
        verifier.extend(declaration(modules, origin, item) for item in decls)
    verifier.append('private def spectralSign'+helpers.split('private def spectralSign')[1].strip('\n'))
    verifier[0] = verifier[0].replace('local notation "ℚ" => Rat',
        'local notation "ℕ" => Nat\nlocal notation "ℚ" => Rat')
    sign_base = list(verifier)
    for n in cases:
        matched=next(m for m in CASE.finditer(raw) if m[2]==n)
        original_case, _, original_row=matched.groups()
        terms=[f'case{n}.validWeights = true',f'case{n}.ratio.verify row{n} = true']
        for field, component in [('a','aSign'),('c','cSign'),('determinant','detSign')]:
            w=f'case{n}.{component}'
            terms += [f'0 ≤ {w}.scale', f'check {w}.depth {w}.core = true',
                      f'trim row{n}.{field} = trim {w}.product']
        algebra = [f'theorem sign_check{i} : {term} := by decide +kernel'
                   for i,term in enumerate(terms)]
        algebra.append('theorem certificate_arithmetic : '+ ' ∧ '.join(terms) +
                       ' :=\n  ⟨'+', '.join(f'sign_check{i}' for i in range(len(terms)))+'⟩')
        (out/f'SignCase{n}.lean').write_text('\n\n'.join(sign_base+[original_row,original_case]+
            algebra+['#print axioms certificate_arithmetic','end SpectralAudit'])+'\n')
        start=packed.index(f'private def weights{n} :')
        end=packed.index(f'private theorem case{n}_combined',start)
        verifier.append(packed[start:end].replace('CertificateRows.','').rstrip())
        verifier.append(f'theorem case{n}_checks : case{n}.verify = true := by decide +kernel')
    verifier.append('theorem all_sign_checks : '+ ' ∧ '.join(f'case{n}.verify = true' for n in cases)
                    +' :=\n  ⟨'+', '.join(f'case{n}_checks' for n in cases)+'⟩')
    verifier.extend(['#print axioms all_sign_checks','end SpectralAudit'])
    (out/'VerifyIntervals.lean').write_text('\n\n'.join(verifier)+'\n')

    print('input',len(raw.encode()),'source',len(packed.encode()),'sha256',
          hashlib.sha256(packed.encode()).hexdigest(),'equalities',len(names))

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('modules',type=Path);parser.add_argument('out',type=Path)
    a=parser.parse_args();main(a.modules,a.out)

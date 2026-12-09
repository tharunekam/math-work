"""Verify the original submitted ZIP of the complete single-file positive-density proof."""

from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(test, detail):
    if not test:
        raise ValueError(detail)


def read_zip(path):
    with zipfile.ZipFile(path) as z:
        names = z.namelist()
        require(len(set(names)) == len(names) and all(Path(n).name == n for n in names), 'Unexpected ZIP names')
        require(z.testzip() is None, 'ZIP CRC error')
        return {n:z.read(n) for n in names}


base = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else Path(__file__).resolve().parent
run = base/'run-47279576129'
archive = run/'artifact.zip'
zip_sha = digest(archive.read_bytes())
require(zip_sha == '5653a9d15237c3d052989ca0e9fbdebf792e558581e1282a4d6f5b53d4490ab8', 'Standalone archive changed')
raw = read_zip(archive)
require(len(raw) == 24 and all((run/'raw'/n).read_bytes() == b for n,b in raw.items()), 'Standalone extraction differs')
prior_zip = base/'run-47277324819/artifact.zip'
require(digest(prior_zip.read_bytes()) == '385b9882cac9d5a8cacd26082db88bedfeec0b36b913a19c80ed5f3805467952', 'Prior archive changed')
modular = read_zip(prior_zip)
manifest = json.loads(modular['manifest.json'])
require(raw['verified-modular-manifest.json'] == modular['manifest.json'], 'Different modular base')
generated = json.loads(raw['generation.json'])
require(generated['identifier_renames'] == {}, 'Unexpected name changes')
entries = {m['name']:m for m in manifest['modules']}
order = ['A071324Statement','TotientDensityTarget', *(n for n in entries if n not in {'A071324Statement','TotientDensityTarget'})]
expected = bytearray()
for name in order:
    body = modular[name+'.lean']
    require(digest(body) == entries[name]['sha256'], 'Original module changed ' + name)
    if name == order[0]:
        expected.extend(body)
    else:
        lines = body.splitlines(keepends=True)
        while lines and lines[0].startswith(b'import '):
            lines.pop(0)
        expected.extend(f'\n/- Source module: {name}.lean -/\nsection\n'.encode())
        expected.extend(b''.join(lines))
        expected.extend(b'\nend\n')
source = raw['A382837DensityProof.lean']
require(bytes(expected) == source and len(source) == 168375 and
        digest(source) == '4a6be11dd2935500f142ded733ef430ce9b564dd7ba0e95836f4396d37801bf3', 'Different proof bytes')
require(re.findall(br'^import (.+)$',source,re.M) == [b'Mathlib'], 'Unexpected local import')
for n in ('A071324Statement','TotientDensityTarget'):
    require(raw[n+'.lean'] == modular[n+'.lean'], 'Original statement mismatch')
for n in ('lake-manifest.json','lean-version.txt','package-pins.tsv'):
    require(raw[n] == modular[n], 'Lean or dependency mismatch')
receipt = json.loads(raw['research-receipt.json'])
require(digest(raw['research-receipt.json']) == 'b5972e5f654de18a9c42eeaf01ebcf956d8f9cc7b81077364111dee2721cacd4', 'Receipt hash mismatch')
head = raw['evidence-commit.txt'].decode().strip()
require(head == receipt['evidence_commit'] == '28221e7fc0db0d5e3c59468877f8ad8d6cb97c3a', 'Wrong source revision')
errs = ['A382837DensityProof','audit']
for n in errs+['runner']:
    require(int(raw[n+'.exit']) == 0, 'Nonzero exit ' + n)
warnings=[]
for n in errs:
    require(raw[n+'.stderr.log'] == b'', 'Nonempty stderr ' + n)
    diag = [json.loads(l) for l in raw[n+'.messages.jsonl'].splitlines() if l.strip()]
    require(all(m['severity'] in {'information','warning'} for m in diag), 'Error diagnostic')
    nw = [m for m in diag if m['severity']=='warning']
    warnings.extend({'kind':m['kind'],'line':m['pos']['line'],'summary':m['data'].splitlines()[0]} for m in nw)
    require(receipt['results'][n] == {'compiler_rc':0,'errors':0,'warnings':len(nw)}, 'Diagnostic count differs')
require(len(warnings) == 27, 'Unexpected warning count')
guards = ['example : A071324.MedianConjecture := A071324.median',
          'example : A382837Density.DensityExists := A382837Density.density_exists',
          'example : ∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d) := A382837Density.positive_density_exists']
lines = ['import A382837DensityProof','']
loc = {}
for n in manifest['declarations']:
    lines += ['#check '+n, '#print axioms '+n]
    loc[n] = len(lines)
lines += ['', *guards]
require(len(loc) == 147 and raw['DivisorDensityAudit.lean'] == ('\n'.join(lines)+'\n').encode()
        and loc == json.loads(raw['audit-lines.json']), 'Audit program or location mismatch')
reports = {}
for d in diag:
    if d['severity']=='information' and Path(d['fileName']).name == 'DivisorDensityAudit.lean':
        reports.setdefault(d['pos']['line'], []).append(d['data'].strip())
allowed = {'propext','Quot.sound','Classical.choice'}
axioms = {}
for n,i in loc.items():
    require(len(reports.get(i,[]))==1, 'Missing axiom report '+n)
    value=reports[i][0]
    if value == f"'{n}' does not depend on any axioms":
        terms=[]
    else:
        m=re.fullmatch(re.escape(f"'{n}' depends on axioms: ") + r'\[([^\]]*)\]',value)
        require(m is not None,'Unexpected axiom report '+n)
        terms=sorted(a.strip() for a in m[1].split(','))
    require(len(set(terms))==len(terms) and set(terms)<=allowed,'Disallowed axiom '+n)
    axioms[n]=terms
require(axioms==receipt['axioms']==json.loads(modular['research-receipt.json'])['axioms'],'Transitive axiom reports differ')
positivity='A382837Density.positive_density_exists'
existence='A382837Density.density_exists'
roots={n:reports[loc[n]-1] for n in [existence,positivity]}
require(roots[existence]==[existence+' : A382837Density.DensityExists'] and
        roots[positivity]==[positivity+' : ∃ d, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d)'],'Unexpected kernel theorem type')
require(receipt['success'] and receipt['full_target_proved'] and receipt['positive_density_proved'] and
        not any(receipt[k] for k in ['statement_registered','official_checker_run','canonical_acceptance']),'Incorrect scope')

# Re-run both actually used local parsers on the original raw files in a separate directory.
packet_path = Path('cleanup/issue84-divisor-density-proof-review/density')
project = next(p for p in base.parents if (p/packet_path/'standalone-checker/check.py').is_file())
packet = project/packet_path
wrapper=packet/'standalone-checker/check.py'
parser=packet/'checker/receipt.py'
inputs=raw['checker-inputs.sha256'].decode().splitlines()
for f in (parser,wrapper):
    h=digest(f.read_bytes())
    require(any(line.startswith(h+'  ') and line.endswith('/'+str(f.relative_to(project))) for line in inputs),'Parser mismatch '+str(f))
with tempfile.TemporaryDirectory(dir=base) as temp:
    replay=Path(temp)
    for n in raw:
        if n!='research-receipt.json':
            os.link(run/'raw'/n,replay/n)
    check=subprocess.run([sys.executable,'-I',str(parser),str(replay)],capture_output=True,check=False)
    require(check.returncode==0 and not check.stderr,'Base receipt replay failed')
    intermediate=json.loads((replay/'research-receipt.json').read_bytes())
    require(intermediate['full_target_proved'] and intermediate['positive_density_proved'],'Base replay rejected proof')
    check=subprocess.run([sys.executable,'-I',str(wrapper),'receipt',str(replay)],capture_output=True,check=False)
    require(check.returncode==0 and not check.stderr,'Standalone wrapper replay failed')
    require((replay/'research-receipt.json').read_bytes()==raw['research-receipt.json'],'Wrapped replay differs bytewise')
review={'kind':'independent_standalone_positive_density_artifact_review','run_id':'47279576129','job_id':'144861591697',
        'artifact_id':'15815247752','source_commit':head,'zip_sha256':zip_sha,'zip_bytes':archive.stat().st_size,'member_count':len(raw),
        'all_member_crcs_and_raw_bytes_verified':True,'prior_verified_run':'47277324819','preserved_modular_source_bodies':len(order),
        'standalone_bytes':len(source),'standalone_sha256':digest(source),'standalone_imports':['Mathlib'],
        'original_density_statement_sha256':digest(raw['TotientDensityTarget.lean']),'type_guards':guards,
        'audited_declarations':len(axioms),'kernel_type_reports':roots,'root_axioms':{n:axioms[n] for n in roots},
        'all_transitive_axioms_match_original_modular_run':True,'compiler_and_audit_exit':0,'compiler_errors':0,
        'warning_count':len(warnings),'warning_kinds':dict(sorted(Counter(w['kind'] for w in warnings).items())),
        'warnings':warnings,'receipt_sha256':digest(raw['research-receipt.json']),'base_receipt_parser_sha256':digest(parser.read_bytes()),
        'standalone_receipt_wrapper_sha256':digest(wrapper.read_bytes()),'base_parser_replay_exit':0,'wrapper_replay_exit':0,
        'replayed_receipt_byte_identical':True,'full_positive_density_kernel_verified':True,'canonical_acceptance':False,
        'official_checker_run':False,'statement_registered':False}
out=run/'independent-standalone-density-review.json'
out.write_text(json.dumps(review,indent=2)+'\n')
print(out, digest(out.read_bytes()))

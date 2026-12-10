"""Read and bind the unmodified official checker verdict for the exact H3 retry."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess

root = Path('/workspace/scratch/dd202452f937')
attempt = root / 'e6b4/h3/attempt2'
official = root / 'official'
binding = json.loads((attempt / 'source-binding.json').read_text())
expected_target = 'OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

errors = []
exit_code = int((attempt / 'exit-code.txt').read_text())
if exit_code != 0:
    errors.append('Official checker exit is nonzero: ' + str(exit_code))
head = subprocess.check_output(['git', '-C', str(official), 'rev-parse', 'HEAD'], text=True).strip()
if head != binding['checked_commit']:
    errors.append('Official checked commit changed')
if sha(official / binding['candidate_file']) != binding['candidate_sha256']:
    errors.append('Candidate source changed')
for path, expected in binding['checker_files'].items():
    if sha(official / path) != expected['sha256']:
        errors.append('Official checker input changed: ' + path)

verdict = None
axioms = None
guard_confirmed = False
verdict_path = attempt / 'verdict.json'
if not verdict_path.is_file():
    errors.append('No official verdict was written')
else:
    try:
        verdict = json.loads(verdict_path.read_text())
    except (UnicodeError, ValueError) as error:
        errors.append('Invalid official verdict JSON: ' + str(error))
    if verdict is not None:
        if verdict.get('ok') is not True or verdict.get('verdict') != 'accepted' or verdict.get('errors') != []:
            errors.append('Official verdict is not accepted')
        if verdict.get('file') != binding['candidate_file'] or verdict.get('theorem') != 'OMA.solution':
            errors.append('Official file or theorem differs from the exact target')
        if verdict.get('target') != expected_target:
            errors.append('Official catalogue target differs')
        log = verdict.get('log', '')
        guard_confirmed = re.search(r'(?m)^OMA guard: ok$', log) is not None
        if not guard_confirmed:
            errors.append('No actual OMA guard acceptance in the official log')
        sections = re.split(r'(?m)^OMA_AUDIT_[0-9a-f]{32}$', log)
        if len(sections) != 2:
            errors.append('Official nonce-delimited axiom output is missing or ambiguous')
        else:
            report = ' '.join(sections[-1].split())
            match = re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", report)
            if match:
                axioms = sorted(a.strip() for a in match[1].split(',') if a.strip())
                if set(axioms) != allowed:
                    errors.append('Actual named axioms differ from the expected three standard axioms')
            else:
                errors.append('Actual named axiom report does not match the exact theorem')

record = {
    'verified_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'accepted': not errors,
    'official_exit_code': exit_code,
    'official_verdict': verdict.get('verdict') if verdict else None,
    'official_reason': verdict.get('reason') if verdict else None,
    'file': binding['candidate_file'],
    'theorem': 'OMA.solution',
    'target': expected_target,
    'guard_confirmed': guard_confirmed,
    'actual_axioms': axioms,
    'checked_commit': binding['checked_commit'],
    'official_base': binding['official_base'],
    'candidate_sha256': binding['candidate_sha256'],
    'source_binding_sha256': sha(attempt / 'source-binding.json'),
    'files': {
        name: {'sha256': sha(attempt / name), 'bytes': (attempt / name).stat().st_size}
        for name in ['verdict.json', 'checker.stdout', 'checker.stderr', 'resources.txt', 'resources.json',
                     'checker-started-utc.txt', 'checker-finished-utc.txt',
                     'started-utc.txt', 'finished-utc.txt', 'exit-code.txt', 'command.txt']
        if (attempt / name).is_file()
    },
    'validation_errors': errors,
}
(attempt / 'validation.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: v for k, v in record.items() if k != 'files'}, indent=2), flush=True)
raise SystemExit(0 if not errors else 1)

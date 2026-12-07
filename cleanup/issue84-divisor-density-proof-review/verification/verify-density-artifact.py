"""Independently inspect a downloaded density ZIP. Do not compile or run its contents."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import zipfile


TARGET = 'A382837Density.DensityExists'
THEOREM = 'A382837Density.density_exists'
POSITIVE = 'A382837Density.positive_density_exists'
POSITIVE_TYPE = '∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d)'
STATEMENT = 'a8739abe3cd3dcec94717733a9cbbf1b16dd4275e01fc3ec4b62b6aeb51d2adf'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
PINNED_DEPS = '0722543fd497d7c738db4b218740b39df7516955905fb542e0fb21a8691a3faf'
BASE = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, failure):
    if not condition:
        raise ValueError(failure)


def check(run, expected_head, job_id):
    archive = run / 'artifact.zip'
    with zipfile.ZipFile(archive) as zipped:
        names = zipped.namelist()
        require(len(names) == len(set(names)), 'Repeated ZIP filename')
        require(all(Path(n).name == n for n in names), 'Expected only flat files')
        require(zipped.testzip() is None, 'ZIP CRC failure')
        data = {name: zipped.read(name) for name in names}
    require(all((run/'raw'/n).read_bytes() == v for n, v in data.items()), 'Extracted bytes differ')
    load = lambda name: json.loads(data[name])
    head = data['evidence-commit.txt'].decode().strip()
    require(expected_head == head, 'Unexpected research commit')
    manifest = load('manifest.json')
    receipt = load('research-receipt.json')
    require(receipt['kind'] == 'unregistered_complete_density_kernel_check', 'Unexpected receipt kind')
    require(manifest['density_target']['full_theorem'] == THEOREM and
            receipt['density_target'] == manifest['density_target'] and
            manifest['density_target']['proposition'] == TARGET, 'Target binding mismatch')
    positive_binding = {'declaration':POSITIVE,'proposition_lean':POSITIVE_TYPE}
    require(manifest['source_faithful_positive_target'] == positive_binding and
            receipt['source_faithful_positive_target'] == positive_binding, 'Nonzero density target mismatch')
    require(digest(data['TotientDensityTarget.lean']) == STATEMENT, 'Original statement changed')
    prior = (BASE/'run-47268400476/raw/manifest.json').read_bytes()
    require(digest(prior) == PINNED_DEPS, 'Earlier verified dependency manifest changed')
    prior = json.loads(prior)
    deps = [dict(e, role='checked_median_dependency') for e in prior['modules']]
    modules = manifest['modules']
    require(modules[:len(deps)] == deps and modules == receipt['modules'], 'Dependency identity mismatch')
    ordered = [m['name'] for m in modules]
    require(len(set(ordered)) == len(ordered), 'Repeated module')
    done = {'Mathlib'}
    decls = list(prior['declarations'])
    for entry in modules:
        name = entry['name']
        body = data[name + '.lean']
        require(digest(body) == entry['sha256'], 'Unbound source ' + name)
        source = body.decode()
        require(set(re.findall(r'^import ([\w.]+)$', source, re.M)) <= done, 'Import order ' + name)
        require(not re.search(r'^\s*(?:axiom|sorry|admit|native_decide)\b', source, re.M), 'Unexpected proof placeholder')
        done.add(name)
        if entry['role'] == 'density_development':
            require(re.findall(r'^namespace (.+)$', source, re.M) == ['A382837Density'], 'New source namespace')
            for name in re.findall(r"^(?:noncomputable )?(?:def|theorem|lemma|abbrev|structure) ([\w.']+)", source, re.M):
                decls.append('A382837Density.' + name)
    require(decls == manifest['declarations'] and len(set(decls)) == len(decls), 'Public audit coverage mismatch')
    audit = ['import ' + n for n in ordered] + ['']
    locations = {}
    for n in decls:
        audit += ['#check ' + n, '#print axioms ' + n]
        locations[n] = len(audit)
    audit += ['', 'example : A071324.MedianConjecture := A071324.median', f'example : {TARGET} := {THEOREM}',
              f'example : {POSITIVE_TYPE} := {POSITIVE}']
    require(('\n'.join(audit)+'\n').encode() == data['DivisorDensityAudit.lean'] and
            locations == load('audit-lines.json'), 'Actual audit program differs from independent reconstruction')
    require({TARGET,THEOREM,POSITIVE} <= set(locations), 'Both density theorems and the proposition need separate audit entries')
    require(digest(data['lake-manifest.json']) == 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9', 'Dependency lock mismatch')
    require('4.33.1' in data['lean-version.txt'].decode() and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in data['lean-version.txt'].decode(), 'Lean build mismatch')
    pins = dict(line.split('\t') for line in data['package-pins.tsv'].decode().splitlines())
    require(pins == {p['name']:p['rev'] for p in load('lake-manifest.json')['packages']}, 'Package pins mismatch')
    require(pins['mathlib'] == '0df444a360eaa60ab8c11dca51a86af692955474', 'Mathlib revision mismatch')
    diagnostic_counts = {}
    diagnostics = {}
    failed = []
    for n in ordered + ['audit']:
        messages = [json.loads(line) for line in data[n+'.messages.jsonl'].splitlines() if line.strip()]
        require(all(m.get('severity') in {'information','warning','error'} for m in messages), 'Unknown compiler diagnostic')
        diagnostics[n] = messages
        counts = Counter(m['severity'] for m in messages)
        rc = int(data[n+'.exit'])
        item = {'compiler_rc':rc,'errors':counts['error'],'warnings':counts['warning']}
        require(item == receipt['results'][n], 'Diagnostic counts mismatch ' + n)
        diagnostic_counts[n] = item
        if rc or counts['error'] or data[n+'.stderr.log']:
            failed.append(n)
    axioms = {}
    root_type = None
    positive_type = None
    if not failed:
        byline = {}
        for m in diagnostics['audit']:
            if m['severity'] == 'information' and Path(m['fileName']).name == 'DivisorDensityAudit.lean':
                byline.setdefault(m['pos']['line'], []).append(m['data'].strip())
        for n, line in locations.items():
            require(len(byline.get(line, [])) == 1, 'Missing or repeated report for ' + n)
            message = byline[line][0]
            if message == f"'{n}' does not depend on any axioms":
                used = []
            else:
                match = re.fullmatch(re.escape(f"'{n}' depends on axioms: ") + r'\[([^\]]*)\]', message)
                require(match is not None, 'Unrecognized report for ' + n)
                used = sorted(x.strip() for x in match[1].split(','))
            require(len(set(used)) == len(used) and set(used) <= AXIOMS, 'Unexpected transitive axioms for ' + n)
            axioms[n] = used
        require(axioms == receipt['axioms'], 'Transitive axiom reports differ')
        root_type = byline[locations[THEOREM]-1]
        require(root_type == [f'{THEOREM} : {TARGET}'], 'Unconditional root type not reported')
        positive_type = byline[locations[POSITIVE]-1]
        require(len(positive_type) == 1 and positive_type[0].startswith(POSITIVE + ' :'), 'Positive theorem type not reported')
    runner = int(data['runner.exit'])
    verified = not failed and runner == 0 and len(axioms) == len(decls)
    require(receipt['evidence_commit'] == head and receipt['runner_rc'] == runner, 'Runner fields mismatch')
    require(receipt['full_target_proved'] == verified and receipt['positive_density_proved'] == verified and
            receipt['success'] == verified, 'Proof status mismatch')
    require(not any(receipt[k] for k in ('canonical_acceptance','official_checker_run','statement_registered')), 'Incorrect catalogue status')
    return {'kind':'independent_full_density_artifact_review','run_id':run.name.removeprefix('run-'),
            'job_id':job_id,'evidence_commit':head,'zip_bytes':archive.stat().st_size,'zip_sha256':digest(archive.read_bytes()),
            'member_count':len(names),'all_crcs_and_extracted_bytes_verified':True,'source_module_count':len(ordered),
            'median_dependencies_bound':len(deps),'new_density_modules':len(ordered)-len(deps),
            'statement_sha256':STATEMENT,'existence_type_guard':audit[-2],'required_positive_type_guard':audit[-1],'planned_declaration_audits':len(decls),
            'verified_transitive_axiom_reports':len(axioms),'root_type_report':root_type,'root_axioms':axioms.get(THEOREM),
            'positive_type_report':positive_type,'positive_root_axioms':axioms.get(POSITIVE),
            'lean_version':data['lean-version.txt'].decode().strip(),'mathlib_revision':pins['mathlib'],
            'diagnostic_counts':diagnostic_counts,'failed_modules_or_audit':failed,'runner_exit':runner,
            'full_target_kernel_verified':verified,'positive_density_kernel_verified':verified,
            'official_catalogue_checker_run':False,'canonical_acceptance':False,
            'scope':'Internal independent artifact inspection. No Lean source was executed again.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run', type=Path)
    parser.add_argument('head')
    parser.add_argument('job_id')
    parser.add_argument('--save', action='store_true')
    args = parser.parse_args()
    review = check(args.run, args.head, args.job_id)
    if args.save:
        (args.run/'independent-full-density-review.json').write_text(json.dumps(review, indent=2)+'\n')
    print(json.dumps({k:review[k] for k in ('run_id','source_module_count','planned_declaration_audits',
                    'verified_transitive_axiom_reports','failed_modules_or_audit','full_target_kernel_verified')}))

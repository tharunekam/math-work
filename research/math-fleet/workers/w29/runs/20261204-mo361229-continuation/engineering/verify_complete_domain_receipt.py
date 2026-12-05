"""Verify a full W29 Lean receipt against the submitted statement and all eight source modules."""
import argparse
import base64
import io
import json
from pathlib import Path
import re
import runpy
import zipfile


ROOT = 'ProfiniteDomain.profinite_completion_domain_transfer'
MASS = 'ProfiniteDomain.TwoComponentMass.uniform_arithmetic_domain_mass'
MODULES = ('W29MonicCount', 'W29Bertini', 'W29AffineChart', 'W29AffinePoints',
           'W29PeriodicPoints', 'W29PrimeComponents', 'W29ArithmeticMass', 'W29ArithmeticModels')
STATEMENT = 'statements/mo-361229.lean'
STATEMENT_BLOB = '0ec1853d52ffe5390d61cb3945f2c1a89d3907ef'


def require(value, reason):
    if not value:
        raise ValueError(reason)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipt', type=Path, help='Original inner ZIP or its archived JSON envelope.')
    parser.add_argument('--require-success', action='store_true')
    parser.add_argument('--commit', required=True, help='Exact research commit of the requested run.')
    args = parser.parse_args()
    worker = Path(__file__).resolve().parents[3]
    driver = runpy.run_path(str(worker / 'verification-official-tree/driver.py'))
    sha256 = driver['sha256']
    raw = args.receipt.read_bytes()
    if args.receipt.suffix == '.json':
        envelope = json.loads(raw)
        raw = base64.b64decode(envelope['receipt_zip_base64'], validate=True)
        require(sha256(raw) == (envelope.get('receipt_zip_sha256') or envelope['inner_sha256']),
                'The original receipt differs from the envelope hash.')
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        members = archive.namelist()
        require(len(set(members)) == len(members), 'Duplicate archive member.')
        hashed = set()
        for line in archive.read('SHA256SUMS').decode().splitlines():
            digest, name = line.split('  ', 1)
            require(name not in hashed and sha256(archive.read(name)) == digest, 'Member digest differs: ' + name)
            hashed.add(name)
        require(hashed == set(members) - {'SHA256SUMS'}, 'The receipt contains an unlisted member.')
        def read_json(name):
            return json.loads(archive.read(name))
        request = read_json('probe_request.json')
        outcome = read_json('probe-result.json')
        require(outcome['github_sha'] == args.commit and outcome['target_id'] == 'mo-361229', 'Unexpected run target.')
        call = read_json('research-lean.invocation.json')
        require(call['exit_code'] == outcome['compiler_exit_code'], 'Compiler exit codes disagree.')
        runtime = read_json('runtime-after.json')
        require(runtime == read_json('runtime-before.json') and runtime['formal_commit'] == driver['FORMAL_COMMIT']
                and runtime['packages'] == driver['PACKAGES'] and runtime['lake_manifest_sha256'] == driver['MANIFEST_SHA256'],
                'Build runtime differs from the pinned Lean dependencies.')
        version = read_json('compiler.json')['version']
        require(driver['LEAN_COMMIT'] in version and version == outcome['lean_version'], 'Compiler revision differs.')
        needed = {module + '.lean' for module in MODULES}
        require(set(request['research_modules']) == needed and set(request['requested_helper_axiom_reports']) == {ROOT, MASS},
                'Unexpected requested modules or final declarations.')
        identities = read_json('research-module-identities.json')
        require(set(identities) == set(MODULES), 'Unexpected recorded module inventory.')
        built = []
        for module in MODULES:
            name = module + '.lean'
            source = archive.read(name)
            entry = identities[module]
            require(sha256(source) == entry['source']['sha256'] == request['research_modules'][name],
                    'Module source differs: ' + name)
            if entry['compiled']:
                compiled = entry['compiled']
                require(compiled['bytes'] > 0 and compiled['path'] == module + '.olean' and
                        re.fullmatch('[a-f0-9]{64}', compiled['sha256']), 'Invalid compiled module record.')
                built.append(module)
        proof = archive.read('probe.lean')
        require(sha256(proof) == request['source_sha256'] == outcome['source_sha256'], 'Final source differs.')
        original = archive.read('canonical-inputs/' + STATEMENT)
        require(driver['blob_sha'](original) == STATEMENT_BLOB, 'Original upstream statement differs.')
        def signature(text, name):
            matches = re.findall(rb'(?ms)^theorem '+re.escape(name)+rb' : (.*?) := by\s*$', text)
            require(len(matches) == 1, 'Ambiguous target signature.')
            return matches[0]
        statement_type = signature(original, b'main')
        require(signature(proof, b'profinite_completion_domain_transfer') == statement_type, 'The target type differs.')
        diagnostics = [json.loads(line) for line in archive.read('research-lean.stdout.log').splitlines() if line.startswith(b'{')]
        errors = [d for d in diagnostics if d.get('severity') == 'error']
        reports = {}
        for d in diagnostics:
            msg = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", d.get('data', ''), re.S)
            if msg and msg[1] in (MASS, ROOT):
                require(msg[1] not in reports, 'Duplicate final axiom report.')
                reports[msg[1]] = sorted(x.strip() for x in msg[2].split(','))
        accepted = bool(outcome['compiler_success'] and outcome['compiler_exit_code'] == 0)
        if accepted:
            require(len(built) == len(MODULES) and not errors and set(reports) == {MASS, ROOT} and
                    all(set(ax) <= driver['ALLOWED_AXIOMS'] for ax in reports.values()), 'Incomplete or invalid final build.')
        print(json.dumps({'run': outcome['github_run_id'], 'research_commit': args.commit, 'lean': version,
                          'statement_git_blob': STATEMENT_BLOB, 'target_type_sha256': sha256(statement_type),
                          'source_sha256': sha256(proof), 'built_modules': built, 'axioms': reports,
                          'errors': errors, 'compiler_exit_code': outcome['compiler_exit_code'],
                          'full_theorem_verified': accepted, 'receipt_sha256': sha256(raw)}, indent=2))
        return int(args.require_success and not accepted)


if __name__ == '__main__':
    raise SystemExit(main())

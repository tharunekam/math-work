"""Generate a one-file Lean distribution from a successful, independently reviewed modular run.

Run ``python generate.py PATH/TO/run-NUMBER`` after modular verification. The run
directory must contain the downloaded artifact.zip and independent-full-density-review.json.
This program checks and packages source bytes. It does not run Lean.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import zipfile


MEDIAN = 'A071324Statement'
DENSITY = 'TotientDensityTarget'
TARGET = 'A382837Density.DensityExists'
THEOREM = 'A382837Density.density_exists'
POSITIVE = 'A382837Density.positive_density_exists'
POSITIVE_TYPE = '∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d)'
STATEMENT_DIGESTS = {
    MEDIAN: 'ff3bd03c574cdebd29d672194cf938ddbfe02a645af61c44eb1f7aa4eb69b0ff',
    DENSITY: 'a8739abe3cd3dcec94717733a9cbbf1b16dd4275e01fc3ec4b62b6aeb51d2adf',
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, description):
    if not condition:
        raise ValueError(description)


def generate(run, output):
    archive = run / 'artifact.zip'
    review = json.loads((run / 'independent-full-density-review.json').read_bytes())
    require(review['zip_sha256'] == sha256(archive.read_bytes()), 'Reviewed ZIP digest mismatch')
    require(review['full_target_kernel_verified'] and review['positive_density_kernel_verified'] and review['runner_exit'] == 0 and
            review['root_type_report'] == [f'{THEOREM} : {TARGET}'] and
            review['required_positive_type_guard'] == f'example : {POSITIVE_TYPE} := {POSITIVE}' and
            review['verified_transitive_axiom_reports'] == review['planned_declaration_audits'],
            'A successful independent modular proof audit is required')
    with zipfile.ZipFile(archive) as zipped:
        require(len(zipped.namelist()) == len(set(zipped.namelist())), 'Duplicate ZIP members')
        require(zipped.testzip() is None, 'ZIP CRC failure')
        manifest_bytes = zipped.read('manifest.json')
        manifest = json.loads(manifest_bytes)
        receipt = json.loads(zipped.read('research-receipt.json'))
        require(receipt['success'] and receipt['full_target_proved'] and receipt['positive_density_proved'] and receipt['runner_rc'] == 0
                and receipt['evidence_commit'] == review['evidence_commit'], 'Modular receipt mismatch')
        require(manifest['density_target']['proposition'] == TARGET and
                manifest['density_target']['full_theorem'] == THEOREM, 'Incorrect modular target')
        require(manifest['source_faithful_positive_target'] == {'declaration':POSITIVE,'proposition_lean':POSITIVE_TYPE},
                'Incorrect positive-density conjecture')
        entries = {m['name']:m for m in manifest['modules']}
        require(len(entries) == len(manifest['modules']) and MEDIAN in entries and DENSITY in entries,
                'Missing statement or duplicate source module')
        order = [MEDIAN, DENSITY, *(n for n in entries if n not in STATEMENT_DIGESTS)]
        done = {'Mathlib'}
        declarations = {}
        assembled = bytearray()
        components = []
        for name in order:
            filename = f'{name}.lean'
            data = zipped.read(filename)
            digest = sha256(data)
            require(digest == entries[name]['sha256'], f'Unbound source bytes for {filename}')
            if name in STATEMENT_DIGESTS:
                require(digest == STATEMENT_DIGESTS[name], f'Original statement changed in {filename}')
            lines = data.splitlines(keepends=True)
            imports = []
            while lines and lines[0].startswith(b'import '):
                tokens = lines.pop(0).decode('ascii').split()
                require(len(tokens) == 2 and tokens[1] in done, f'Unsupported import in {filename}')
                imports.append(tokens[1])
            require(imports, f'Missing imports in {filename}')
            done.add(name)
            source = data.decode()
            namespaces = re.findall(r'^namespace (\S+)$', source, re.M)
            require(len(set(namespaces)) == 1, f'Cannot establish declaration scopes for {filename}')
            for private, identifier in re.findall(r"^(private )?(?:noncomputable )?(?:def|theorem|lemma|abbrev|structure) ([\w.']+)", source, re.M):
                key = namespaces[0] + '.' + identifier
                require(key not in declarations, f'Duplicate declaration name {key}')
                declarations[key] = bool(private)
            if name == MEDIAN:
                require(imports == ['Mathlib'], 'Unexpected first statement import')
                source_body = data
                removed = []
            else:
                assembled.extend(f'\n/- Source module: {filename} -/\nsection\n'.encode())
                source_body = b''.join(lines)
                removed = imports
            offset = len(assembled)
            assembled.extend(source_body)
            if name != MEDIAN:
                assembled.extend(b'\nend\n')
            components.append({'name':name, 'source_sha256':digest, 'removed_imports':removed,
                               'preserved_bytes':len(source_body), 'preserved_sha256':sha256(source_body),
                               'output_byte_offset':offset})
    require(len(assembled) <= 524288, 'Distribution exceeds 524288 bytes')
    require(re.findall(br'^import (.+)$', assembled, re.M) == [b'Mathlib'], 'Unexpected remaining import')
    output.mkdir(parents=True, exist_ok=True)
    bundle = output / 'A382837DensityProof.lean'
    bundle.write_bytes(assembled)
    record = {'kind':'modular_proof_single_file_source_generation', 'source_run':review['run_id'],
              'source_commit':review['evidence_commit'], 'source_zip_sha256':review['zip_sha256'],
              'source_manifest_sha256':sha256(manifest_bytes), 'existence_theorem':f'{THEOREM} : {TARGET}',
              'source_faithful_positive_theorem':f'{POSITIVE} : {POSITIVE_TYPE}',
              'module_count':len(components), 'source_components':components,
              'construction':'The median statement is the full byte-exact prefix. The density statement body comes next. Every other checked module follows in its original relative order. Leading imports are removed after the first file, with each subsequent source body enclosed in an anonymous section.',
              'identifier_renames':{}, 'private_declarations':sum(declarations.values()),
              'output':{'filename':bundle.name,'size_bytes':len(assembled),'sha256':sha256(assembled)},
              'standalone_compiler_verdict':None}
    (output/'generation.json').write_text(json.dumps(record,indent=2)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run', type=Path)
    args = parser.parse_args()
    generate(args.run, Path(__file__).resolve().parent)

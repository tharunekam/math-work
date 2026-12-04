#!/usr/bin/env python3
"""Package completed independent work; frozen source directories are read only.

This script performs no network access, publication or shared-lease mutation.
Archives use fixed metadata and every member is read back before success.
"""
from pathlib import Path
from datetime import datetime, timezone
import gzip
import hashlib
import io
import json
import shutil
import tarfile

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'verified-handoff'
PREFIX = 'verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189'
BRANCH = 'verification/math-fleet/20261204-c3333-53e3f53c6189'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def json_bytes(value):
    return (json.dumps(value, indent=2) + '\n').encode()


def record(path):
    data = path.read_bytes()
    return {'bytes': len(data), 'sha256': digest(data),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def archive(destination, sources):
    members = {}
    for source, prefix in sources:
        source = ROOT / source
        files = sorted(source.rglob('*')) if source.is_dir() else [source]
        for p in files:
            if p.is_symlink():
                raise ValueError(f'Symlink: {p}')
            if not p.is_file() or '__pycache__' in p.parts:
                continue
            name = str(Path(prefix) / p.relative_to(source)) if source.is_dir() else prefix
            data = p.read_bytes()
            if name in members and members[name] != data:
                raise ValueError('Conflicting archive path: ' + name)
            members[name] = data
    manifest = {'members': [{'path': n, 'bytes': len(d), 'sha256': digest(d)}
                             for n, d in sorted(members.items())],
                'self_excluded': 'ARCHIVE-MANIFEST.json'}
    members['ARCHIVE-MANIFEST.json'] = json_bytes(manifest)
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open('wb') as raw:
        with gzip.GzipFile(fileobj=raw, filename='', mtime=0, compresslevel=9) as gz:
            with tarfile.open(fileobj=gz, mode='w', format=tarfile.USTAR_FORMAT) as tar:
                for name, data in sorted(members.items()):
                    info = tarfile.TarInfo(name)
                    info.size = len(data)
                    info.mode = 0o644
                    info.mtime = info.uid = info.gid = 0
                    info.uname = info.gname = ''
                    tar.addfile(info, io.BytesIO(data))
    with tarfile.open(destination, 'r:gz') as tar:
        actual = tar.getmembers()
        assert len(actual) == len(members)
        for item in actual:
            assert item.isfile() and tar.extractfile(item).read() == members[item.name]
    return {'path': str(destination.relative_to(OUT)), **record(destination),
            'member_count': len(members), 'decoded_bytes': sum(map(len, members.values())),
            'readback_passed': True}


def main():
    if OUT.exists():
        raise SystemExit('Refusing to overwrite existing verified-handoff')
    OUT.mkdir()
    bundles = []
    bundles.append(archive(OUT / 'certificates/verification-evidence.tar.gz', [
        ('final-review-additions', 'final-review-additions'),
        ('c3333-unit-lean', 'unit-lean'),
        ('c3333-direct-rup-review', 'direct-rup'),
        ('a214294-prior-case-review', 'prior-case-review'),
        ('build_unit446_lean.py', 'build_unit446_lean.py'),
        ('Component35Review.lean', 'Component35Review.lean'),
    ]))
    for folder, expected in [
        ('c3333-catalog-review', 'aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612'),
        ('c3333-retained-premise-audit', '747deed91b511292266d33731657b8d3eef6d36e05643aa2758c2365cc1d6d84'),
    ]:
        source = ROOT / folder / 'certificate-bundle.tar.gz'
        assert record(source)['sha256'] == expected
        destination = OUT / 'certificates' / (folder + '.tar.gz')
        shutil.copyfile(source, destination)
        bundles.append({'path': str(destination.relative_to(OUT)), **record(destination),
                        'frozen_archive_copied_byte_exact': True})

    copied = [
        ('publication-followthrough/current-checker-refresh', 'publication/current-checker-refresh'),
        ('publication-followthrough/w09-pr-latest.json', 'publication/w09-pr-observed.json'),
        ('publication-followthrough/w10-pr-latest.json', 'publication/w10-pr-observed.json'),
        ('publication-followthrough/w09-comments-latest.json', 'publication/w09-comments-observed.json'),
        ('publication-followthrough/w10-comments-latest.json', 'publication/w10-comments-observed.json'),
        ('c3333-catalog-review/README.md', 'reports/catalog.md'),
        ('c3333-catalog-review/recovery-result.json', 'reports/catalog-result.json'),
        ('c3333-catalog-review/archive-inspection.json', 'reports/catalog-archive.json'),
        ('c3333-retained-premise-audit/README.md', 'reports/retained-premises.md'),
        ('c3333-retained-premise-audit/replay/RESULT.json', 'reports/retained-premises-result.json'),
        ('c3333-retained-premise-audit/AUDIT.json', 'reports/retained-premises-finite-audit.json'),
        ('c3333-retained-premise-audit/retention-audit.json', 'reports/retained-premises-retention.json'),
        ('c3333-retained-premise-audit/bundle-receipt.json', 'reports/retained-premises-bundle.json'),
        ('c3333-direct-rup-review/README.md', 'reports/direct-rup.md'),
        ('c3333-direct-rup-review/summary.json', 'reports/direct-rup-result.json'),
        ('c3333-unit-lean/lean-preparation.json', 'reports/unit-lean-preparation.json'),
        ('c3333-unit-lean/independent-review', 'reports/unit-independent-review'),
        ('proof-storage-receipt.json', 'reports/proof-storage.json'),
        ('coordination-gate-observation.json', 'reports/coordination-gate.json'),
        ('review-checkpoint-readback.json', 'reports/initial-checkpoint-readback.json'),
        ('review-checkpoint/STATUS.json', 'historical/initial-STATUS.json'),
        ('review-checkpoint/README.md', 'historical/initial-README.md'),
        ('hosted-lean-review', 'hosted-lean'),
    ]
    for source, destination in copied:
        source, destination = ROOT / source, OUT / destination
        destination.parent.mkdir(parents=True, exist_ok=True)
        if source.is_dir():
            shutil.copytree(source, destination, ignore=shutil.ignore_patterns('__pycache__'))
        else:
            shutil.copyfile(source, destination)
    (OUT / 'certificates/ARCHIVES.json').write_bytes(json_bytes(bundles))
    status = {
        'schema_version': 2, 'recorded_at': datetime.now(timezone.utc).isoformat(),
        'kind': 'independent_verification_handoff', 'branch': BRANCH, 'path': PREFIX,
        'target': 'oeis-a214294', 'source_worker': 'w10',
        'source_commit': 'd29d7f9d190fbd19a99c676c38194ee0cb184cfe',
        'milestone': 'external_c3333_certificate_catalog_and_all_retained_local_leaves_verified',
        'external_certificate_verified': True,
        'cnf_sha256': '83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a',
        'compact_proof_sha256': '5ea3a4cc31f834b9f7b0d08085c5423f951d781f4505062802b30da10172badf',
        'local_sat_leaves': {'checked': 190, 'unresolved': 0, 'raw_and_retained_checked': True},
        'component_records_audited': 503, 'resolution_chains_audited': 99,
        'retained_strengthening_clauses': 2049,
        'direct_rup_pass': 1029, 'not_established_by_direct_up': 1020,
        'catalog_completeness_external_certificate_verified': True,
        'unit_446': {'initial_clauses': 1097, 'derived_steps': 53,
                     'assumption_units_discharged': 9, 'external_rup_checked': True,
                     'lean_source_prepared': True, 'kernel_checked': False},
        'kernel_checked_new_certificate': False,
        'official_checked': False, 'full_root_solved': False, 'publisher_ready': False,
        'remaining_budget_orbits': 39,
        'hosted_archive': {'run_id': 47235994808, 'observed_status': 'in_progress',
                           'observation_utc': '2026-12-04T00:25:00Z', 'completion_unobserved': True},
        'hosted_lean': {'prepared': True, 'launched': False, 'result': 'uncompiled'},
        'publication': [
            {'target': 'mo-503885', 'pr': 'https://github.com/lefttosolve2/open-math-agents/pull/179759',
             'state_as_last_observed': 'open_unmerged', 'head': 'f403620bf1a20a99985b45b44eb518d46e63532a',
             'latest_official_checker_pin': '45583739b5a48476aafa12295eb4ffdca4394523',
             'latest_verdict': 'accepted'},
            {'target': 'mo-341854', 'pr': 'https://github.com/lefttosolve2/open-math-agents/pull/177886',
             'state_as_last_observed': 'open_unmerged', 'head': '67a0d8a2ad041598284671e9e815b16821185c24',
             'same_pr_repair_applied': True, 'prior_official_verdict': 'accepted',
             'current_13_input_equivalence': '12_match_1_statement_unresolved_at_455837'},
        ],
        'ownership': {'mode': 'complementary_verification_of_existing_artifact',
                      'worker_lease_acquired': False, 'target_lease_acquired': False,
                      'shared_control_modified': False, 'worker_branches_modified': False,
                      'handoff_to': 'active w10 owner or legitimately fenced successor'},
        'next_actions': ['Observe hosted archive result after shared gate',
                         'Launch and inspect exact Lean helper job after shared gate',
                         'Complete one bounded current-checker equivalence observation',
                         'Preserve all actual new receipts and track both existing PRs',
                         'Discharge physical-to-CNF and catalog/normalization bridges; resolve other 39 cases'],
    }
    (OUT / 'STATUS.json').write_bytes(json_bytes(status))
    (OUT / 'README.md').write_text('''# Verified C3333 evidence and continuing publication follow-through

The strengthened C3333X3 finite formula now has a checked external contradiction certificate. The catalog completeness certificate and every one of the 190 retained local SAT obligations have also been independently checked. This remains a conditional subcase of OEIS A214294; it is not a full-target official acceptance.

## Completed evidence

| Item | Verified result |
|---|---|
| Exact C3333 formula | 18,642 variables and 352,737 clauses, reconstructed byte for byte |
| Main contradiction | Original DRAT and compact 64,367,174-byte positive-RUP proof each accepted by pinned, unmodified drat-trim |
| Catalog | All 662 positive controls and the exact completeness CNF reviewed; actual new certificate accepted by two external validators |
| Retained local prerequisites | All 190 exact leaves accepted twice, on the raw trace and retained proof; zero unresolved leaves |
| Finite bridge checks | 503 component records, 99 resolution chains and 2,052 symmetry images checked |
| Direct simplification | 1,029 of 2,049 retained clauses follow by propagation from the original 296,256-clause base; the other 1,020 need separate derivations |
| Unit 446 | All nine solver assumptions discharged; 53 checked derived steps from 1,097 concrete premises; Lean source prepared |

Pinned upstream lrat-check failed explicit false-proof controls and its acceptance is disqualified. The original unmodified drat-trim checks establish the external certificate results. The separately disclosed strict RUP derivative is supplementary evidence only.

## Files and reproduction

`certificates/ARCHIVES.json` records exact archive sizes, SHA-256 hashes and Git blob IDs. The verification-evidence archive includes the complete additive evidence packet, lifted unit proof, independent reviews, direct-propagation results and historical case-coverage audit. Its embedded manifest covers every member; its nested `final-review-additions/restore_final_support.py --verify-only` checks the chunked source transport without executing restored content.

The catalog archive contains the actual completeness certificate and exact input. The retained-premise archive contains all 190 proof/core pairs, exact local bases and assumptions, pinned checker source, finite audits, logs, receipts and a standalone verification helper. These are complete checked artifacts, not merely hashes of absent evidence.

The large main compact proof is handled by the already-launched hosted archive job [47235994808](https://github.com/tharunekam/math-work/actions/runs/47235994808). Its completion has not yet been observed because of the shared GitHub cooldown. `reports/proof-storage.json` records the locally retained compact proof and the two deleted, reproducible intermediate traces; no claim of remote archival success is made before readback.

`hosted-lean/` preserves seven exact modules and the fail-closed compiler/axiom-audit request. Its new modules are not yet kernel checked. `reports/` contains readable receipts and scope reviews. Historical manifests retain their original scope and timestamps.

## Remaining mathematical obligations

C3333X3 is only one of 40 budget orbits. The prior A0/A2/B certificates establish lower corner bounds; they do not dispose of the additional 39 orbits (206 directed budgets). The physical packing to strengthened-CNF interpretation, catalog semantics, symmetry normalization and all remaining budget cases must be connected to the formal target. The old Lean bridge uses a different primitive encoding and cannot directly consume this strengthened CNF.

Even a successful helper compilation would only prove the explicitly stated conditional helpers. No `official_checked` or `publisher-ready.json` is appropriate for this subcase.

## Existing upstream submissions

- [MO503885 PR179759](https://github.com/lefttosolve2/open-math-agents/pull/179759): last observed open; a newer unmodified official checker receipt at pin `45583739b5a48476aafa12295eb4ffdca4394523` accepts the unchanged proof.
- [MO341854 PR177886](https://github.com/lefttosolve2/open-math-agents/pull/177886): last observed open with the same-PR repair `67a0d8a2ad041598284671e9e815b16821185c24` applied. Its accepted proof bytes are unchanged. Twelve monitored inputs match the latest checked tools/data trees; the statement at that exact new pin remains to be observed.

Both submissions retain their existing PR/intents. No duplicate PR, comment, receipt submission or publisher marker was created by this review. Publication metadata under `publication/` has observation timestamps; local assembly time is not a new remote observation.

## Ownership

Both worker branches were owned by other live runs at the last fenced snapshot. This complementary verification is preserved on its own branch for the active w10 owner or a legitimately fenced successor. No worker branch, STATE, CONTROL, target lease or publication intent was changed.
''')
    shutil.copyfile(__file__, OUT / 'assemble_verified_handoff.py')
    manifest = {'created_utc': datetime.now(timezone.utc).isoformat(), 'root_prefix': PREFIX,
                'files': [{'path': str(p.relative_to(OUT)), **record(p)}
                          for p in sorted(OUT.rglob('*')) if p.is_file()],
                'self_excluded': 'HANDOFF-MANIFEST.json',
                'publication_not_performed_by_script': True}
    (OUT / 'HANDOFF-MANIFEST.json').write_bytes(json_bytes(manifest))
    print(json.dumps({'output': str(OUT), 'files': len(manifest['files'])+1,
                      'bytes': sum(x['bytes'] for x in manifest['files']), 'archives': bundles}, indent=2))


if __name__ == '__main__':
    main()

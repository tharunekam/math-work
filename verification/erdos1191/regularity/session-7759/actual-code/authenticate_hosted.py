#!/usr/bin/env python3
"""Authenticate an original hosted artifact without executing Lean or its driver.

Exit 0 means a complete, authenticated research-support pass. Exit 2 means an
authenticated FAILED or FAILED_HARNESS_PARSE run (requires --allow-failed). Exit 1 means the
evidence failed authentication. This never grants registered-target acceptance.
Git reads disable lazy fetching and optional locks; the archive is never changed
or extracted. Optional JSON output is restricted to this packet's reviews/.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import io
import json
import math
import os
from pathlib import Path, PurePosixPath
import posixpath
import re
import stat
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
PACKET = 'verification/erdos1191/regularity/session-7759/actual-code/'
PREFIX = 'actual-code-7759/'
SESSION = 'sess-20261211-2243-7759'
PINS = {
    'canonical_commit': '3d9431fe7cbe186d3e91a5db124e497763731411',
    'formal_commit': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
    'mathlib_commit': '0df444a360eaa60ab8c11dca51a86af692955474',
    'lean_toolchain': 'leanprover/lean4:v4.33.1',
    'lean_commit': '819816b2e0a3bf405af45ae5c7af2491d8f5bee6',
    'lean_archive_sha256': '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235',
}
VERSION = ('Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit '
           + PINS['lean_commit'] + ', Release)')
MODULES = [
    ('lemmas.EndpointGapInvolution3727', 'lemmas/EndpointGapInvolution3727.lean'),
    ('lemmas.DecreasingPairWeight7759', 'lemmas/DecreasingPairWeight7759.lean'),
    ('lemmas.EndpointWeightCore7759', 'lemmas/EndpointWeightCore7759.lean'),
    ('DyadicShellIdentity7759', 'lemmas/DyadicShellIdentity7759.lean'),
    ('FiniteSquareTelescoping7759', 'lemmas/FiniteSquareTelescoping7759.lean'),
    ('DyadicSquareBridge7759', 'lemmas/DyadicSquareBridge7759.lean'),
    ('EndpointTriangle', 'research/math-fleet/workers/w9061606/h2-dyadic/EndpointTriangle.lean'),
    ('DyadicMass', 'research/math-fleet/workers/w9061606/h2-dyadic/DyadicMass.lean'),
    ('EndpointScale', 'research/math-fleet/workers/w9061606/h2-dyadic/EndpointScale.lean'),
    ('lemmas.EndpointFinsetBridge7759', 'lemmas/EndpointFinsetBridge7759.lean'),
    ('lemmas.EndpointProductBand7759', 'lemmas/EndpointProductBand7759.lean'),
    ('lemmas.EndpointRegularityCertificate7759', 'lemmas/EndpointRegularityCertificate7759.lean'),
]
OWNED = {
    'EndpointFinsetBridge7759': [
        'consistent_eq', 'mark_eq', 'positiveLabels_toFinset', 'markPrefix_toFinset',
        'toFinset_card_of_nodup', 'sum_toFinset_of_nodup', 'population_eq_card',
        'endpointMass_eq_value', 'markWeight_eq_sum', 'population_pow_eq_count',
        'cumulative_eq_aggregate', 'cumulative_population_eq_aggregate',
        'weighted_population_sum_eq_aggregate'],
    'EndpointProductBand7759': [
        'positive_cell_of_value_pos', 'two_le_count_of_previous_value_pos', 'product_band'],
    'EndpointRegularityCertificate7759': [
        'fraction_free_interval_lower', 'dyadic_interval_certificate', 'interval_certificate'],
}
OWNED_NAMES = [ns + '.' + name for ns, names in OWNED.items() for name in names]
SIGNATURE_NAMES = ['ActualCodeSignatures7759.' + name for name in (
    'exact_endpoint_value', 'exact_population_aggregate', 'exact_actual_product',
    'exact_actual_interval')]
ALL_NAMES = OWNED_NAMES + SIGNATURE_NAMES
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
LEAN = ['lean', '-j1', '-DElab.async=false', '-DwarningAsError=true']
MODULAR = {'lemmas.EndpointGapInvolution3727', 'EndpointTriangle', 'DyadicMass',
           'EndpointScale', 'lemmas.EndpointProductBand7759'}


class Invalid(Exception):
    pass


def require(test, message):
    if not test:
        raise Invalid(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def identity(data):
    return {'bytes': len(data), 'sha256': sha(data)}


def checked_identity(data, claimed, label):
    require(isinstance(claimed, dict) and set(claimed) == {'bytes', 'sha256'},
            label + ': malformed identity')
    require(type(claimed['bytes']) is int and claimed == identity(data),
            label + ': byte length or SHA-256 mismatch')


def strict_json(data, label):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, label + ': duplicate JSON key ' + key)
            out[key] = value
        return out
    try:
        return json.loads(data.decode('utf-8'), object_pairs_hook=pairs,
                          parse_constant=lambda value: (_ for _ in ()).throw(
                              Invalid(label + ': non-finite JSON number ' + value)))
    except (UnicodeError, json.JSONDecodeError) as error:
        raise Invalid(label + ': invalid UTF-8/JSON: ' + str(error)) from error


def relative_path(name):
    require(isinstance(name, str) and name and '\\' not in name and '\x00' not in name,
            'Invalid archive/relative path')
    path = PurePosixPath(name)
    require(not path.is_absolute() and '..' not in path.parts and '.' not in path.parts
            and str(path) == name and not re.match(r'^[A-Za-z]:', name),
            'Non-canonical relative path: ' + name)
    return name


def lean_code(text):
    """Remove nested comments and strings before checking declaration inventory."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1; i += 2
            elif text.startswith('-/', i):
                depth -= 1; i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif text.startswith('/-', i):
            depth = 1; out.append('  '); i += 2
        elif text.startswith('--', i):
            end = text.find('\n', i)
            if end < 0:
                break
            out.append('\n'); i = end + 1
        elif text[i] == '"':
            out.append(' '); i += 1
            while i < len(text):
                if text[i] == '\\':
                    i += 2
                elif text[i] == '"':
                    i += 1; break
                else:
                    out.append('\n' if text[i] == '\n' else ' '); i += 1
            else:
                raise Invalid('Unclosed Lean string')
        else:
            out.append(text[i]); i += 1
    require(depth == 0, 'Unclosed Lean comment')
    return ''.join(out)


def parse_axioms(data, names=None):
    text = data.decode('utf-8')
    pattern = re.compile(r"'([^'\r\n]+)' (?:does not depend on any axioms|"
                         r"depends on axioms:\s*\[([^\]]*)\])")
    found, cursor = {}, 0
    for match in pattern.finditer(text):
        require(not text[cursor:match.start()].strip(), 'Unexpected axiom-audit output')
        name = match[1]
        require(name not in found, 'Duplicate axiom report: ' + name)
        axioms = [a.strip() for a in (match[2] or '').split(',') if a.strip()]
        require(len(set(axioms)) == len(axioms), 'Duplicate dependency in report: ' + name)
        require(set(axioms) <= ALLOWED_AXIOMS, 'Unapproved axiom report: ' + name)
        found[name] = axioms
        cursor = match.end()
    require(not text[cursor:].strip(), 'Unexpected trailing axiom-audit output')
    if names is not None:
        require(list(found) == names, 'Missing, extra, or reordered named axiom report')
    return found


def utc(value, label):
    require(isinstance(value, str), label + ': missing timestamp')
    try:
        result = datetime.fromisoformat(value.replace('Z', '+00:00'))
    except ValueError as error:
        raise Invalid(label + ': malformed timestamp') from error
    require(result.utcoffset() is not None and result.utcoffset().total_seconds() == 0,
            label + ': timestamp is not UTC')
    return result


def authenticate(artifact, commit, expected_sha, repo, allow_failed=False):
    require(re.fullmatch(r'[0-9a-f]{40}', commit), 'Expected source commit must be a full SHA-1')
    require(re.fullmatch(r'[0-9a-f]{64}', expected_sha), 'Expected archive SHA-256 is malformed')
    raw = artifact.read_bytes()
    require(sha(raw) == expected_sha, 'Original archive SHA-256 mismatch')
    git_env = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_OPTIONAL_LOCKS='0',
                   GIT_TERMINAL_PROMPT='0')

    def git(*argv):
        proc = subprocess.run(['git', '-c', 'protocol.allow=never', *argv],
                              cwd=repo, env=git_env, capture_output=True)
        require(proc.returncode == 0, 'Offline Git object unavailable: ' + ' '.join(argv))
        return proc.stdout

    require(git('rev-parse', '--verify', commit + '^{commit}').decode().strip() == commit,
            'Source reference is not the exact expected commit')

    def blob(path):
        return git('cat-file', 'blob', commit + ':' + relative_path(path))

    files, zip_members = {}, {}
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos = archive.infolist()
        require(len(infos) <= 1000, 'Unexpectedly large member inventory')
        require(sum(info.file_size for info in infos) <= 512 * 1024 * 1024,
                'Unexpectedly large expanded archive')
        seen = set()
        for info in infos:
            name = info.filename[:-1] if info.is_dir() else info.filename
            relative_path(name)
            require(name not in seen, 'Duplicate archive member: ' + name)
            seen.add(name)
            require(not info.flag_bits & 1, 'Encrypted archive member')
            require(not stat.S_ISLNK(info.external_attr >> 16), 'Symlink archive member')
            if info.is_dir():
                continue
            require(info.file_size <= 128 * 1024 * 1024, 'Unexpectedly large archive member')
            data = archive.read(info)  # checks the original member CRC as well
            files[name] = data
            zip_members[name] = identity(data)

    used = set()

    def get(name):
        relative_path(name)
        require(name in files, 'Missing original archive member: ' + name)
        used.add(name)
        return files[name]

    def packet(name):
        return get(PREFIX + relative_path(name))

    pinned_metadata = {}
    for name in ('inputs.json', 'verify.py', 'Signatures7759.lean'):
        data = packet(name)
        require(data == blob(PACKET + name), 'Pinned Git/archived metadata mismatch: ' + name)
        pinned_metadata[name] = identity(data)
    manifest = strict_json(packet('inputs.json'), 'manifest')
    receipt = strict_json(packet('receipt.json'), 'receipt')
    require(manifest['session'] == receipt['session'] == SESSION, 'Wrong session binding')
    for key, value in PINS.items():
        require(manifest.get(key) == value, 'Unexpected pinned dependency: ' + key)
    require(receipt.get('evidence_commit') == commit, 'Wrong evidence/source commit in receipt')
    require(receipt.get('stock_verdict') is None, 'Unexpected registered-target verdict')
    require(receipt.get('kernel_mode') == 'each_target_module_over_genuine_imports',
            'Unexpected kernel replay mode')
    require(receipt.get('scope') == 'Finite actual-code support certificate; registered H2 remains open',
            'Unexpected verification scope')
    catalog_identity = receipt.get('canonical_catalog')
    require(isinstance(catalog_identity, dict) and set(catalog_identity) == {'bytes', 'sha256'}
            and type(catalog_identity['bytes']) is int and catalog_identity['bytes'] > 0
            and isinstance(catalog_identity['sha256'], str)
            and re.fullmatch(r'[0-9a-f]{64}', catalog_identity['sha256']),
            'Missing or malformed driver-recorded canonical catalog identity')
    checked_identity(packet('inputs.json'), receipt.get('manifest'), 'receipt manifest')
    checked_identity(packet('verify.py'), receipt.get('driver'), 'receipt driver')
    require([(m['name'], m['source']) for m in manifest['modules']] == MODULES,
            'Required module/source mapping is missing, reordered, or substituted')
    require(manifest['owned_theorems'] == OWNED_NAMES, 'Wrong 19-name owned theorem inventory')
    require(manifest['signature_theorems'] == SIGNATURE_NAMES, 'Wrong four-name signature inventory')
    require(manifest['signature_sha256'] == sha(packet('Signatures7759.lean')),
            'Signature source does not match its pinned hash')

    recorded_sources = receipt.get('sources')
    require(isinstance(recorded_sources, dict), 'Missing source identity map')
    all_source_paths = [source for _, source in MODULES]
    require(set(recorded_sources) <= set(all_source_paths), 'Unexpected source snapshot')
    present_sources, absent_sources, source_info = [], [], {}
    for module in manifest['modules']:
        name, source = module['name'], module['source']
        data = blob(source)
        require(type(module['bytes']) is int and module['bytes'] == len(data)
                and module['sha256'] == sha(data), 'Pinned source identity mismatch: ' + source)
        code = lean_code(data.decode('utf-8'))
        require(bool(re.match(r'\s*module(?:\s|$)', code)) == (name in MODULAR),
                'Pinned module-system/object layout changed: ' + source)
        require(not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b', code),
                'Forbidden proof escape in pinned source: ' + source)
        if name.startswith('lemmas.') and name.split('.')[-1] in OWNED:
            ns = name.split('.')[-1]
            require(re.search(r'(?m)^namespace\s+' + re.escape(ns) + r'\s*$', code),
                    'Owned theorem namespace changed: ' + source)
            require(re.findall(r'(?m)^theorem\s+(\w+)', code) == OWNED[ns],
                    'Public source declaration census changed: ' + source)
        if source in recorded_sources:
            snapshot = packet('sources/' + source)
            require(snapshot == data, 'Original source snapshot differs from Git: ' + source)
            checked_identity(snapshot, recorded_sources[source], 'source ' + source)
            present_sources.append(source)
        else:
            absent_sources.append(source)
        source_info[name] = {'source': source, **identity(data)}
    require(present_sources == all_source_paths[:len(present_sources)],
            'Partial snapshots are not the driver\'s original source prefix')
    sig_code = lean_code(packet('Signatures7759.lean').decode())
    require(re.findall(r'(?m)^theorem\s+(\w+)', sig_code)
            == [name.split('.')[-1] for name in SIGNATURE_NAMES], 'Signature declaration census changed')
    require(not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b', sig_code), 'Proof escape in signatures')

    commands = receipt.get('commands')
    require(isinstance(commands, list) and commands, 'Missing command inventory')
    labels = [row.get('label') for row in commands]
    modules = [name for name, _ in MODULES] + ['Signatures7759']
    prelude = ['git-formal', 'git-canonical', 'git-mathlib', 'git-evidence', 'lean-version', 'lean-path']
    expected_labels = prelude + [kind + name for name in modules for kind in ('compile-', 'kernel-')] + ['named-axioms']
    require(labels == expected_labels[:len(labels)] and len(labels) <= len(expected_labels),
            'Commands are not the exact required ordered inventory/prefix')
    require(len(labels) == len(set(labels)), 'Duplicate command label')
    first_cwd = commands[0].get('cwd')
    require(isinstance(first_cwd, str) and first_cwd.startswith('/')
            and PurePosixPath(first_cwd).name == 'formal'
            and posixpath.normpath(first_cwd) == first_cwd, 'Malformed hosted work directory')
    runroot = PurePosixPath(first_cwd).parent
    formal, stage = runroot / 'formal', runroot / 'stage-actual-code-7759'
    expected_cwd = {'git-formal': formal, 'git-canonical': runroot / 'canonical',
                    'git-mathlib': formal / '.lake/packages/mathlib',
                    'git-evidence': runroot / 'evidence', 'lean-version': formal, 'lean-path': formal}
    begin, end = utc(receipt['started_utc'], 'receipt start'), utc(receipt['finished_utc'], 'receipt end')
    require(begin <= end, 'Receipt timestamps are reversed')
    nonzero, success_compiles, kernels, outputs = [], [], [], {}
    previous = begin
    for i, row in enumerate(commands):
        label = row['label']
        if label.startswith('git-'):
            argv = ['git', 'rev-parse', 'HEAD']
        elif label == 'lean-version':
            argv = ['lean', '--version']
        elif label == 'lean-path':
            argv = ['lake', 'env', 'printenv', 'LEAN_PATH']
        elif label.startswith('compile-'):
            name = label[len('compile-'):]
            path = name.replace('.', '/')
            argv = LEAN + ['-o', path + '.olean', path + '.lean']
        elif label.startswith('kernel-'):
            argv = ['leanchecker', '-v', label[len('kernel-'):]]
        else:
            argv = LEAN + ['Audit7759.lean']
        require(row.get('argv') == argv, 'Unexpected command/flags: ' + label)
        require(row.get('cwd') == str(expected_cwd.get(label, stage)), 'Wrong command directory: ' + label)
        if label not in prelude:
            require(row.get('LEAN_PATH') == receipt.get('LEAN_PATH') and row.get('LEAN_PATH'),
                    'Command import environment is not bound: ' + label)
        else:
            require('LEAN_PATH' not in row, 'Unexpected explicit environment on prelude: ' + label)
        started, finished = utc(row['started_utc'], label), utc(row['finished_utc'], label)
        require(previous <= started <= finished <= end, 'Nonsequential command times: ' + label)
        previous = finished
        elapsed = row.get('elapsed_seconds')
        require(type(elapsed) in (int, float) and math.isfinite(elapsed) and elapsed >= 0,
                'Invalid elapsed duration: ' + label)
        code = row.get('exit_code')
        require(code is None or type(code) is int, 'Invalid exit-code type: ' + label)
        if code != 0:
            nonzero.append(label)
            require(i == len(commands) - 1, 'Driver continued after a failed command')
        out_err = []
        for stream in ('stdout', 'stderr'):
            require(row.get(stream) == label + '.' + stream, 'Incorrect stream binding: ' + label)
            data = packet(row[stream])
            checked_identity(data, row.get(stream + '_identity'), label + ' ' + stream)
            out_err.append(data)
        stdout, stderr = out_err
        outputs[label] = stdout
        if code == 0:
            require(not stderr, 'Nonempty stderr on successful required command: ' + label)
            if label.startswith('compile-'):
                name = label[len('compile-'):]
                parse_axioms(stdout)  # any source-level print output must also be standard-only
                success_compiles.append(name)
            elif label.startswith('kernel-'):
                name = label[len('kernel-'):]
                require(stdout == ('replaying ' + name + '\n').encode(),
                        'Unexpected target-kernel transcript: ' + label)
                kernels.append(name)
    for label, key in [('git-formal', 'formal_commit'), ('git-canonical', 'canonical_commit'),
                       ('git-mathlib', 'mathlib_commit'), ('git-evidence', 'evidence_commit')]:
        if label in outputs:
            expected = commit if key == 'evidence_commit' else PINS[key]
            require(outputs[label] == (expected + '\n').encode() and receipt.get(key) == expected,
                    'Dependency/source checkout binding mismatch: ' + label)
    if 'lean-version' in outputs:
        require(outputs['lean-version'] == (VERSION + '\n').encode()
                and receipt.get('lean_version') == VERSION, 'Wrong Lean version/commit transcript')
        if 'lean-version.txt' in files:
            require(get('lean-version.txt') == outputs['lean-version'], 'Outer Lean version differs')
    if 'lean-path' in outputs:
        path_text = outputs['lean-path'].decode().strip()
        paths = path_text.split(':')
        require(all(paths) and len(paths) == len(set(paths)), 'Empty or duplicate genuine import path')
        resolved = [posixpath.normpath(str(formal / entry)) for entry in paths]
        require(str(formal / '.lake/packages/mathlib/.lake/build/lib/lean') in resolved
                and str(formal / '.lake/build/lib/lean') in resolved,
                'Missing genuine Mathlib/FormalConjectures import roots')
        require(all(path.startswith(str(formal) + '/') or
                    re.fullmatch(r'/home/runner/work/_temp/lean-4\.33\.1-linux/lib/lean', path)
                    for path in resolved), 'Unexpected import search root')
        require(receipt.get('LEAN_PATH') == ':'.join([str(stage), *resolved]), 'LEAN_PATH reconstruction mismatch')
    require(not success_compiles or not absent_sources, 'Compilation began with incomplete source snapshots')

    objects = receipt.get('objects')
    require(isinstance(objects, dict), 'Missing object identity map')
    expected_objects, required_objects = set(), set()
    for name in success_compiles:
        suffixes = ['.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig'] if name in MODULAR else ['.olean']
        members = {name.replace('.', '/') + suffix for suffix in suffixes}
        expected_objects |= members
        if 'kernel-' + name in labels:
            required_objects |= members
    require(required_objects <= set(objects) <= expected_objects, 'Missing, orphaned, or unexpected compiled object')
    object_bytes = 0
    for path, claimed in objects.items():
        data = packet('objects/' + relative_path(path))
        checked_identity(data, claimed, 'object ' + path)
        require(len(data) > 0, 'Empty compiled object: ' + path)
        object_bytes += len(data)
    audits = {}
    if 'named-axioms' in outputs:
        generated = 'import Signatures7759\n' + ''.join('#print axioms ' + name + '\n' for name in ALL_NAMES)
        require(packet('Audit7759.lean') == generated.encode(), 'Named audit source is not exact')
        if commands[-1]['exit_code'] == 0:
            audits = parse_axioms(outputs['named-axioms'], ALL_NAMES)
            if 'axioms' in receipt:
                require(receipt['axioms'] == audits, 'Parsed audit disagrees with receipt census')
    else:
        require('axioms' not in receipt, 'Receipt claims an audit command that never ran')
    if 'cache.log' in files:
        get('cache.log')
    require(set(files) == used, 'Unbound archive members: ' + ', '.join(sorted(set(files) - used)))

    status = receipt.get('status')
    require(status in {'passed', 'failed'}, 'Receipt is unfinished or has an unknown status')
    if status == 'passed':
        require(labels == expected_labels and not nonzero, 'Passed claim lacks complete zero-exit command inventory')
        require(not absent_sources and set(objects) == expected_objects, 'Passed claim lacks full source/object census')
        require(kernels == modules, 'Passed claim lacks every target kernel replay')
        require(list(audits) == ALL_NAMES and receipt.get('axioms') == audits,
                'Passed claim lacks all 19+4 exact standard-only axiom reports')
        require('error' not in receipt, 'Passed receipt retains a failure')
    else:
        require(allow_failed, 'FAILED run requires --allow-failed; it is never an acceptance')
        require(isinstance(receipt.get('error'), str) and receipt['error'], 'Failed run lacks its original error')

    classification = status.upper()
    if (status == 'failed' and labels == expected_labels and not nonzero
            and list(audits) == ALL_NAMES
            and receipt['error'].startswith('ValueError: Unexpected audit output:')):
        classification = 'FAILED_HARNESS_PARSE'
    workflow = blob('.github/workflows/swarm-endpoint-regularity-7759.yml')
    return {
        'authenticator': identity(Path(__file__).read_bytes()),
        'reviewed_utc': datetime.now(timezone.utc).isoformat(),
        'session': SESSION, 'status': classification, 'hosted_status': status,
        'authenticated': True,
        'research_support_verified': status == 'passed', 'registered_target_accepted': False,
        'original_artifact': str(artifact.resolve()), 'archive': identity(raw),
        'expected_git_source_commit': commit, 'receipt_identity': identity(packet('receipt.json')),
        'pinned_metadata': pinned_metadata, 'workflow_git_identity': identity(workflow),
        'module_source_identities': source_info, 'archived_source_count': len(present_sources),
        'missing_source_snapshots': absent_sources, 'command_count': len(labels),
        'required_command_count': len(expected_labels), 'command_inventory': labels,
        'missing_commands': expected_labels[len(labels):], 'failed_commands': nonzero,
        'successful_compile_modules': success_compiles, 'successful_kernel_modules': kernels,
        'object_count': len(objects), 'object_bytes': object_bytes,
        'missing_objects_after_successful_compile': sorted(expected_objects - set(objects)),
        'named_axiom_count': len(audits), 'required_named_axiom_count': len(ALL_NAMES),
        'named_axioms': audits, 'original_failure': receipt.get('error'),
        'archive_members': zip_members,
        'limits': [
            'Offline authentication of original hosted evidence; no compiler or kernel was rerun.',
            'Target-module kernel replays are over genuine imports, not fresh replay of the entire Mathlib closure.',
            'Dependency Git/version output and pinned driver are authenticated; dependency checkout and release archive bytes are not included.',
            'The canonical catalog has a driver-recorded identity but is not itself archived.',
            'Finite research support only; no registered H2 or root acceptance.'],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('artifact', type=Path)
    parser.add_argument('source_commit')
    parser.add_argument('archive_sha256')
    parser.add_argument('--repo', type=Path, default=HERE.parents[4])
    parser.add_argument('--allow-failed', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    try:
        if args.output:
            require(args.output.resolve().is_relative_to((HERE / 'reviews').resolve()),
                    'Review output must remain under actual-code/reviews/')
        result = authenticate(args.artifact, args.source_commit, args.archive_sha256,
                              args.repo, args.allow_failed)
        exit_code = 0 if result['status'] == 'PASSED' else 2
    except (Invalid, OSError, ValueError, KeyError, TypeError, zipfile.BadZipFile) as error:
        result = {'status': 'INVALID', 'authenticated': False,
                  'research_support_verified': False, 'registered_target_accepted': False,
                  'reason': str(error)}
        exit_code = 1
    encoded = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.output and args.output.resolve().is_relative_to((HERE / 'reviews').resolve()):
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(encoded)
    print(encoded, end='')
    return exit_code


if __name__ == '__main__':
    sys.exit(main())

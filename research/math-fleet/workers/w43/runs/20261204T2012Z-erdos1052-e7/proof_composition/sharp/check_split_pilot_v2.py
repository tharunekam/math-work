#!/usr/bin/env python3
"""Verify the light certificate chunks and the separate mathematical bridge.

Run data, proofs, and sound phases serially under the coordinated memory window.
The original check_pilot.py resource runner is reused without changing it.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
sys.dont_write_bytecode = True


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('phase', choices=['data', 'proofs', 'sound'])
    parser.add_argument('--memory-mib', type=int, choices=[2048, 4096, 6144])
    parser.add_argument('--timeout-seconds', type=int)
    parser.add_argument('--build', type=Path, default=Path('/workspace/scratch/0cb2449a39b6/audit/seven-data-split-build'))
    args = parser.parse_args()
    memory = args.memory_mib or (2048 if args.phase == 'data' else 6144)
    timeout = args.timeout_seconds or (50 if args.phase == 'data' else 240)
    if not 1 <= timeout <= 900:
        parser.error('Per-module timeout must be between 1 and 900 seconds')
    root = Path(__file__).resolve().parent
    run = root.parents[1]
    workspace = Path('/workspace/scratch/0cb2449a39b6')
    build = args.build.resolve(); build.mkdir(parents=True, exist_ok=True)
    spec = importlib.util.spec_from_file_location('bounded_lean_runner', root / 'check_pilot.py')
    runner = importlib.util.module_from_spec(spec); spec.loader.exec_module(runner)
    env = dict(os.environ)
    env['LEAN_PATH'] = ':'.join(map(str, [build, workspace/'audit/fermat-composite-build',
        workspace/'audit/seven-sharp-build', workspace/'lean-env/w43-bridge/build'])) + ':' + env.get('LEAN_PATH', '')
    manifest_path = root/'pilot_generated/packing.json'
    manifest = json.loads(manifest_path.read_text())
    if manifest['generator_sha256'] != sha(root/'generate_pilot.py') or manifest['decoder_source_sha256'] != sha(root/'SharpPacking.lean'):
        raise ValueError('Generator or decoder changed after generation')
    for part in manifest['parts']:
        if part['source_sha256'] != sha(root/'pilot_generated'/(part['module']+'.lean')):
            raise ValueError('Generated computational proof changed')
    sound_source = root/'pilot_generated/SharpPackedSound.lean'
    if manifest['soundness_source_sha256'] != sha(sound_source):
        raise ValueError('Generated soundness application changed')
    data_deps = {}
    for module in ['SevenHighData', 'SevenFixedData']:
        path = root/'prepared_split'/(module+'.lean')
        old_receipt_path = root/'diagnosis'/(module+'.receipt.json')
        old = json.loads(old_receipt_path.read_text())
        if old['exit_status'] != 0 or old['source_sha256'] != sha(path) or old['olean_sha256'] != sha(build/(module+'.olean')):
            raise ValueError('Staged data dependency lost its verified identity: '+module)
        data_deps[module] = {'source_sha256': sha(path), 'olean_sha256': sha(build/(module+'.olean')),
                             'receipt_sha256': sha(old_receipt_path)}
    if args.phase == 'data':
        sources = [root/'SharpPacking.lean'] + [root/'pilot_generated'/(p['module']+'.lean') for p in manifest['parts']]
        expected = {f"SevenHigh.PackingPilot.{p['module'].removeprefix('SharpPacked')}.{n}"
                    for p in manifest['parts'] for n in ['consumed', 'checked']}
    elif args.phase == 'proofs':
        split_path = root/'data_split.manifest.json'
        split = json.loads(split_path.read_text())
        if split['status'] != 'APPLIED_UNVERIFIED':
            raise ValueError('Original proof modules have not been explicitly split')
        sources = [run/'optimized/SevenHigh.lean', run/'optimized/SevenFixed.lean']
        for plan in split['plans']:
            if sha(run/'optimized'/(plan['module']+'.lean')) != plan['soundness_source_sha256']:
                raise ValueError('Mathematical source changed after exact extraction')
        expected = {'SevenHigh.sharpSound', 'SevenFixed.sharpSound'}
    else:
        proof_receipt = json.loads((root/'proofs.pilot.receipt.json').read_text())
        data_receipt = json.loads((root/'data.pilot.receipt.json').read_text())
        if proof_receipt['status'] != 'PASS' or data_receipt['status'] != 'PASS':
            raise ValueError('Both earlier verification phases must pass')
        for receipt in [proof_receipt, data_receipt]:
            for row in receipt['commands']:
                if sha(Path(row['command'][-1])) != row['source_sha256'] or sha(build/(row['module']+'.olean')) != row['olean_sha256']:
                    raise ValueError('Verified dependency changed before soundness application')
        sources = [sound_source]
        expected = {f"SevenHigh.PackingPilot.{p['module'].removeprefix('SharpPacked')}.excluded" for p in manifest['parts']}
    individual_dir = root/'split_compile'
    individual_dir.mkdir(exist_ok=True)
    lean_version = subprocess.check_output(['lean','--version'],text=True,env=env).strip()
    rows = []
    for source in sources:
        row = runner.compile_one(source, build, env, memory, timeout)
        rows.append(row)
        row_reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", row['stdout'])
        row_free = re.findall(r"'([^']+)' does not depend on any axioms", row['stdout'])
        row_unknown = sorted({a.strip() for _,deps in row_reports for a in deps.split(',')
                              if a.strip() not in {'propext','Classical.choice','Quot.sound'}})
        row_ok = row['exit_status']==0 and not row['timed_out'] and not row['forbidden_tokens_outside_comments'] and row['source_unchanged_during_compile'] and not row_unknown
        individual = dict(row)
        individual.update({'status':'PASS' if row_ok else 'FAIL','lean_version':lean_version,
                           'completed_utc':datetime.now(timezone.utc).isoformat(),
                           'axiom_reports':row_reports,'axiom_free_reports':row_free,'unapproved_axioms':row_unknown,
                           'data_dependencies':data_deps,'driver_sha256':sha(Path(__file__)),
                           'formal_conjectures_commit':'9097e2f90e66d2f6244209cb1c07f7120d17ec53',
                           'mathlib_commit':'0df444a360eaa60ab8c11dca51a86af692955474',
                           'exact_catalog_target_proved':False})
        individual_path = individual_dir/(row['module']+'.receipt.json')
        individual_path.write_text(json.dumps(individual,indent=2)+'\n')
        print(json.dumps({**{k:row[k] for k in ['module','exit_status','elapsed_seconds','peak_rss_kib','stdout','stderr']},
                          'individual_receipt':str(individual_path),'individual_receipt_sha256':sha(individual_path)}),flush=True)
        if row['exit_status'] or row['timed_out'] or row['forbidden_tokens_outside_comments'] or not row['source_unchanged_during_compile']:
            break
    output = '\n'.join(row['stdout'] for row in rows)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    free = re.findall(r"'([^']+)' does not depend on any axioms", output)
    unknown = sorted({a.strip() for _,deps in reports for a in deps.split(',') if a.strip() not in {'propext','Classical.choice','Quot.sound'}})
    audited = {name for name,_ in reports}|set(free)
    passed = len(rows)==len(sources) and all(row['exit_status']==0 and not row['timed_out'] and not row['forbidden_tokens_outside_comments'] and row['source_unchanged_during_compile'] for row in rows)
    passed = passed and not unknown and audited==expected and len(reports)+len(free)==len(expected)
    receipt = {
        'status':'PASS' if passed else 'FAIL','phase':args.phase,'completed_utc':datetime.now(timezone.utc).isoformat(),
        'lean_version':subprocess.check_output(['lean','--version'],text=True,env=env).strip(),
        'resource_caps':{'lean_threads':1,'lean_memory_limit_mib':memory,'per_module_wall_timeout_seconds':timeout},
        'resource_measurement':'os.wait4 Linux ru_maxrss KiB','commands':rows,
        'axiom_reports':reports,'axiom_free_reports':free,'unapproved_axioms':unknown,
        'fixture_nodes':manifest['node_count'],'fixture_sha256':manifest['fixture_sha256'],
        'packing_manifest_sha256':sha(manifest_path),'driver_sha256':sha(Path(__file__)),
        'resource_runner_sha256':sha(root/'check_pilot.py'),'data_dependencies':data_deps,
        'formal_conjectures_commit':'9097e2f90e66d2f6244209cb1c07f7120d17ec53',
        'mathlib_commit':'0df444a360eaa60ab8c11dca51a86af692955474',
        'full_e7_certificate_proved':False,'exact_catalog_target_proved':False,
        'scope':'Exact source-derived fifteen-node conditional subtree pilot; no full exponent-seven certificate.'}
    receipt_path = root/(args.phase+'.pilot.receipt.json')
    receipt_path.write_text(json.dumps(receipt,indent=2)+'\n')
    if args.phase == 'sound' and passed:
        combined = dict(receipt)
        combined['phase']='combined';combined['phase_receipts']={p:sha(root/(p+'.pilot.receipt.json')) for p in ['data','proofs','sound']}
        combined['scope']='One fifteen-node subtree excluded via separately checked packed chunks and opaque child theorem references; full exponent-seven certificate remains open.'
        (root/'pilot.receipt.json').write_text(json.dumps(combined,indent=2)+'\n')
    raise SystemExit(0 if passed else 1)


if __name__ == '__main__':
    main()

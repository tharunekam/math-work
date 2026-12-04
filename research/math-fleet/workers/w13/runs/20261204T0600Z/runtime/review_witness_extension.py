#!/usr/bin/env python3
"""Independent read-only certificate replay for the bounded v2 archives."""

import collections
import datetime
import hashlib
import io
import json
import math
from pathlib import Path
import platform
import sys
import tarfile
import time

from review_witness_search import expected_forms, require, small_divisors, trial_prime


W, COUNT, FIRST, REQUESTED = 360360, 1 << 24, 2775002775019552219, 64
SHIFTS = (1, 2, 3, 4, 6, 12, 8, 24)
ROOT = Path(__file__).resolve().parent.parent
SEARCH = ROOT / 'analysis/search'
OUTPUT = SEARCH / 'run_10e24_extension_64'
BINDING = {
    'runner_source_sha256': '87e22c2f936971213ad30ae70f4e8c073ae2786a3f9b9ce4b73dc358e196d8af',
    'helper_source_sha256': '8b1a9db412a519fe28b948391443e56b2f8a7c88125ae7a07c16c112279243c0',
    'config_sha256': '3ab61591eec78d47e7d4248b0d9f7e3f21a81cffa858edff7e777dcc00e56fc4',
}
MEMBERS = {'request.json', 'fixed_rules.json', 'stages.json', 'sieve_rules.jsonl', 'sieve_survivors.json', 'candidate_records.jsonl', 'remaining_candidates.json', 'summary.json', 'receipt.json', 'SHA256SUMS'}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verify_manifest(raw, mapping):
    seen = set()
    for row in raw.decode().splitlines():
        digest, name = row.split('  ', 1)
        require(name not in seen and name in mapping, 'Unknown or duplicate manifest name')
        require(digest == sha(mapping[name]), f'Bad manifest hash for {name}')
        seen.add(name)
    require(seen == set(mapping), 'Manifest does not cover exact member set')


def check_chunk(i, record, moduli):
    start = FIRST + i * COUNT
    end = start + COUNT - 1
    name = f'chunk_{i:03d}.tar.gz'
    data = (OUTPUT / name).read_bytes()
    require(record['archive'] == name and record['archive_bytes'] == len(data), 'Archive filename/size mismatch')
    require(record['archive_sha256'] == sha(data), 'Archive hash mismatch')
    with tarfile.open(fileobj=io.BytesIO(data), mode='r:gz') as archive:
        entries = archive.getmembers()
        require(len(entries) == len(MEMBERS) and {e.name for e in entries} == MEMBERS, 'Wrong archive member set')
        require(all(e.isfile() and not e.islnk() and not e.issym() for e in entries), 'Non-regular archive member')
        members = {e.name: archive.extractfile(e).read() for e in entries}
    verify_manifest(members['SHA256SUMS'], {k: v for k, v in members.items() if k != 'SHA256SUMS'})
    request, summary, receipt = (json.loads(members[f'{x}.json']) for x in ('request','summary','receipt'))
    require(record['summary_sha256'] == sha(members['summary.json']) and record['receipt_sha256'] == sha(members['receipt.json']), 'Summary/receipt hash mismatch')
    require(all(record[k] == v for k, v in summary.items() if k != 'stages'), 'Index metadata mismatch')
    for obj in (record, request, summary, receipt):
        require(all(obj[k] == v for k, v in BINDING.items()) and obj['chunk_index'] == i, 'Chunk identity/binding mismatch')
        require(obj['formal_lean_verified'] is False, 'Invalid formal status')
    require(receipt['exit_code'] == 0 and record['elapsed_seconds'] == receipt['elapsed_seconds'], 'Invalid chunk receipt')
    for obj in (record, request, summary):
        require(int(obj['t_start']) == start and int(obj['t_end_inclusive']) == end, 'Chunk endpoints are not contiguous')
        require(obj['candidate_count'] == COUNT and int(obj['n_min']) == W*start and int(obj['n_max']) == W*end, 'Incorrect endpoint arithmetic')
    require(request['W'] == W and request['prime_bound'] == 65536 and request['test_modulus_count'] == len(moduli), 'Modulus configuration mismatch')
    require(request['largest_test_modulus'] == max(moduli) and request['shifts_in_order'] == list(SHIFTS), 'Modulus/shift order mismatch')
    require((24*max(moduli))**2 < W*start-24, 'Uniform square bound false')
    require(request['uniform_square_cutoff'] == {'left':str((24*max(moduli))**2), 'right':str(W*start-24), 'strict':True}, 'Bad square-bound record')
    alive = bytearray([1]) * COUNT

    def erase(p, residue):
        offset = (residue-start) % p
        view = alive[offset::p]
        amount = view.count(1)
        alive[offset::p] = bytes(len(view))
        return amount

    stages = []
    fixed = json.loads(members['fixed_rules.json'])
    for rule, expected in zip(fixed, ((4,1,8,32), (8,7,24,192)), strict=True):
        p, r, k, known = expected
        require(tuple(rule[x] for x in ('modulus','residue','shift','known_divisor')) == expected, 'Bad fixed rule')
        require((W*r-k)%known == W*p%known == 0 and known**2 < W*start-k, 'Fixed divisibility/cutoff failed')
        ds = small_divisors(known)
        require(rule['seed_divisors'] == ds and rule['paired_lower_bound'] == 2*len(ds) > k+2 == rule['budget'], 'Fixed bound mismatch')
        amount = erase(p,r)
        require(amount == rule['new_rejections'], 'Fixed first-count mismatch')
        stages.append({'stage':f'fixed_t_{r}_mod_{p}', 'new_rejections':amount, 'remaining':alive.count(1)})
    rules = iter(members['sieve_rules.jsonl'].splitlines())
    for k in SHIFTS:
        ds = small_divisors(k)
        require(W%k == 0 and 4*len(ds) > k+2, 'Insufficient shift margin')
        require(request['shift_margins'][str(k)] == {'tau_k':len(ds), 'lower_bound':4*len(ds), 'budget':k+2}, 'Margin record mismatch')
        removed = 0
        for p in moduli:
            rp, rk, residue, reported = json.loads(next(rules))
            require((rp,rk) == (p,k) and 0 <= residue < p and (W*residue-k)%p == 0, 'Invalid modular rule')
            amount = erase(p,residue)
            require(amount == reported, f'Wrong first-rejection count at chunk={i},p={p},k={k}')
            removed += amount
        stages.append({'stage':f'small_moduli_shift_{k}', 'new_rejections':removed, 'remaining':alive.count(1)})
    require(next(rules,None) is None and summary['sieve_rule_count'] == len(moduli)*len(SHIFTS), 'Extra rules or incorrect rule count')
    require(stages == summary['stages'] == json.loads(members['stages.json']), 'Stage coverage mismatch')
    indices = []
    pos = alive.find(1)
    while pos >= 0:
        indices.append(pos)
        pos = alive.find(1,pos+1)
    endpoints = [{'index':j, 't':str(start+j), 'n':str(W*(start+j))} for j in indices]
    require(endpoints == json.loads(members['sieve_survivors.json']), 'Wrong exact survivor list')
    recs = [json.loads(line) for line in members['candidate_records.jsonl'].splitlines()]
    remain, checks, divisors = [], 0, 0
    branches = collections.Counter()
    for endpoint, row in zip(endpoints,recs,strict=True):
        require(all(row[key] == val for key,val in endpoint.items()), 'Post-sieve endpoint mismatch')
        t, n = int(row['t']), int(row['n'])
        branch, forms = expected_forms(t)
        require(row['branch'] == branch, 'Branch mismatch')
        branches[branch] += 1
        for k,(base,q) in forms.items():
            test = row['exploratory_cofactor_tests'][str(k)]
            require(base*q == n-k and math.gcd(base,q) == 1 and q > 1, 'Invalid cofactor form')
            require(test['base'] == base and int(test['cofactor']) == q and test['primality_certified'] is False, 'Cofactor metadata mismatch')
        if row['status'] != 'EXACTLY_REJECTED':
            require(row['status'] in ('ALL_EIGHT_PROBABLE_PRIME_UNCERTIFIED','UNRESOLVED_NO_DIVISOR_CERTIFICATE'), 'Unknown unresolved status')
            remain.append(row)
            continue
        cert = row['certificate']
        k = cert['shift']
        base,q = forms[k]
        d = int(cert['proper_divisor'])
        require(cert['kind'] == 'EXPLICIT_DIVISORS' and cert['base'] == base and int(cert['cofactor']) == q and int(cert['predecessor']) == n-k, 'Incorrect direct certificate identity')
        require(1 < d < q and q%d == 0, 'Invalid proper divisor')
        ds = list(map(int,cert['divisors']))
        require(ds == sorted(set(ds)) and len(ds) == cert['divisor_count'] > k+2 == cert['budget'], 'Invalid direct cardinality')
        require(all(x > 0 and (n-k)%x == 0 for x in ds), 'Explicit value is not a divisor')
        require(ds == sorted({a*h for a in small_divisors(base) for h in {1,d,q//d,q}}), 'Unexpected direct divisor generation')
        checks += 1
        divisors += len(ds)
    require(remain == json.loads(members['remaining_candidates.json']), 'Unresolved list mismatch')
    fixed_count = sum(s['new_rejections'] for s in stages[:2])
    rule_rejects = sum(s['new_rejections'] for s in stages)
    require(fixed_count == summary['fixed_class_rejections'] and rule_rejects == summary['congruence_rejections_including_fixed'], 'Rejection totals mismatch')
    require(rule_rejects + len(endpoints) == COUNT and len(endpoints) == summary['sieve_survivors'], 'Sieve fails to partition chunk')
    require(checks == summary['explicit_divisor_rejections'] and len(remain) == summary['unresolved_survivors'], 'Final statuses fail to partition survivors')
    require(summary['status'] == ('SAMPLED_INTERVAL_HAS_UNRESOLVED_SURVIVORS' if remain else 'SAMPLED_INTERVAL_ALL_REJECTED_BY_EXACT_ARITHMETIC'), 'Wrong chunk status')
    return {'chunk_index':i,'archive_sha256':sha(data),'archive_bytes':len(data),'t_start':str(start),'t_end_inclusive':str(end),'fixed':fixed_count,'congruence_including_fixed':rule_rejects,'exact_survivors':len(endpoints),'explicit_rejections':checks,'verified_divisor_entries':divisors,'unresolved':len(remain),'branches':dict(branches),'rules':len(moduli)*len(SHIFTS)}


def main():
    started = time.monotonic()
    require(sha((SEARCH/'run_chunks.py').read_bytes()) == BINDING['runner_source_sha256'], 'Unexpected runner bytes')
    require(sha((SEARCH/'run_search.py').read_bytes()) == BINDING['helper_source_sha256'], 'Unexpected frozen helper bytes')
    config_raw = (SEARCH/'chunk_extension_config.json').read_bytes()
    require(sha(config_raw) == BINDING['config_sha256'] and (OUTPUT/'run_config.json').read_bytes() == config_raw, 'Configuration binding mismatch')
    config = json.loads(config_raw)
    require(config['chunk_count'] == REQUESTED and config['chunk_size'] == COUNT and int(config['t_start']) == FIRST and int(config['previous_run_t_end_inclusive'])+1 == FIRST, 'Initial adjacent span mismatch')
    last = FIRST + REQUESTED*COUNT-1
    require(int(config['expected_final_t_end_inclusive']) == last and int(config['expected_final_n']) == W*last, 'Requested final endpoint mismatch')
    require(config['stop_on_unresolved'] is True and config['max_output_bytes'] == 36*1024**2, 'Stop/cap mismatch')
    moduli = [p for p in range(2,65537) if math.gcd(W,p) == 1 and trial_prime(p)]
    require(len(moduli) == 6536 and max(moduli) == 65521, 'Wrong expected moduli')
    rows = []
    deadline = time.monotonic() + 600
    for i in range(REQUESTED):
        while True:
            lines = (OUTPUT/'chunk_index.jsonl').read_text().splitlines()
            if len(lines) > i:
                break
            if (OUTPUT/'run_summary.json').exists():
                break
            require(time.monotonic() < deadline, 'Timed out waiting for a stable indexed archive')
            time.sleep(1)
        if len(lines) <= i:
            break
        row = check_chunk(i,json.loads(lines[i]),moduli)
        rows.append(row)
        print(json.dumps({'checkpoint':'chunk_reviewed','chunk_index':i,'explicit_rejections':row['explicit_rejections'],'unresolved':row['unresolved']}),flush=True)
        if row['unresolved']:
            break
    while not (OUTPUT/'SHA256SUMS').is_file():
        require(time.monotonic() < deadline, 'Timed out waiting for final manifest')
        time.sleep(1)
    paths = {p.name:p for p in OUTPUT.iterdir() if p.is_file()}
    verify_manifest(paths['SHA256SUMS'].read_bytes(), {k:p.read_bytes() for k,p in paths.items() if k != 'SHA256SUMS'})
    require(sum(p.stat().st_size for p in paths.values()) <= config['max_output_bytes'], 'Archive output exceeds cap')
    index = [json.loads(line) for line in paths['chunk_index.jsonl'].read_text().splitlines()]
    summary = json.loads(paths['run_summary.json'].read_bytes())
    receipt = json.loads(paths['run_receipt.json'].read_bytes())
    require(len(rows) == len(index) == summary['completed_chunks'], 'Unexpected missing/extra/indexed chunks')
    require(set(paths) == {'run_config.json','chunk_index.jsonl','run_summary.json','run_receipt.json','progress.json','SHA256SUMS'} | {f'chunk_{i:03d}.tar.gz' for i in range(len(rows))}, 'Unindexed/missing output files')
    require(all(row['archive_sha256'] == rec['archive_sha256'] for row,rec in zip(rows,index,strict=True)), 'Index changed during review')
    require(all(summary[k] == receipt[k] == v for k,v in BINDING.items()), 'Final source/config mismatch')
    require(summary == json.loads(paths['progress.json'].read_bytes()), 'Final progress snapshot mismatch')
    require(summary['status'] == receipt['status'] and receipt['exit_code'] == 0, 'Completion receipt mismatch')
    unresolved = sum(r['unresolved'] for r in rows)
    if unresolved:
        require(rows[-1]['unresolved'] == unresolved and summary['status'] == 'STOPPED_ON_UNRESOLVED_CANDIDATE', 'Run continued past unresolved candidate')
    elif len(rows) == REQUESTED:
        require(summary['status'] == 'ALL_REQUESTED_CHUNKS_EXACTLY_REJECTED', 'Full completion status mismatch')
    else:
        require(summary['status'] == 'STORAGE_LIMIT_BEFORE_ARCHIVE_WRITE', 'Partial run lacks explicit stop reason')
    require(summary['completed_candidate_count'] == len(rows)*COUNT and summary['requested_candidate_count'] == REQUESTED*COUNT, 'Final counts mismatch')
    require(int(summary['t_start']) == FIRST and summary['t_end_inclusive'] == (rows[-1]['t_end_inclusive'] if rows else None), 'Final archived span mismatch')
    require(summary['unresolved_survivors'] == unresolved and summary['congruence_rejections_including_fixed'] == sum(r['congruence_including_fixed'] for r in rows) and summary['explicit_divisor_rejections'] == sum(r['explicit_rejections'] for r in rows), 'Final rejection totals mismatch')
    require(summary['archive_bytes'] == sum(r['archive_bytes'] for r in rows), 'Archive byte total mismatch')
    require(summary['full_root_proved'] is False and summary['formal_lean_verified'] is False, 'Incorrect proof status')
    result = {'status':'PASS_INDEPENDENT_ARCHIVE_AND_INTEGER_COVERAGE_REPLAY','run_status':summary['status'],'reviewer':'/root/local_toolchain','source_binding':BINDING,'review_script_sha256':sha(Path(__file__).read_bytes()),'review_helpers_sha256':sha(Path(__file__).with_name('review_witness_search.py').read_bytes()),'completed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'elapsed_seconds':time.monotonic()-started,'python_version':platform.python_version(),'argv':[sys.executable,str(Path(__file__).resolve())],'manifest_sha256':sha(paths['SHA256SUMS'].read_bytes()),'summary_sha256':sha(paths['run_summary.json'].read_bytes()),'receipt_sha256':sha(paths['run_receipt.json'].read_bytes()),'completed_chunks':len(rows),'completed_multipliers':len(rows)*COUNT,'t_start':str(FIRST),'t_end_inclusive':summary['t_end_inclusive'],'independently_replayed_modular_rules':sum(r['rules'] for r in rows),'congruence_rejections_including_fixed':sum(r['congruence_including_fixed'] for r in rows),'verified_explicit_rejections':sum(r['explicit_rejections'] for r in rows),'verified_divisor_entries':sum(r['verified_divisor_entries'] for r in rows),'unresolved':unresolved,'archive_bytes':summary['archive_bytes'],'total_output_bytes':sum(p.stat().st_size for p in paths.values()),'cofactor_primality_or_factorization_calls':0,'formal_lean_verified':False,'full_root_proved':False,'chunks':rows}
    target = Path(__file__).with_name('WITNESS_EXTENSION_REVIEW.json')
    target.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:result[k] for k in ('status','run_status','completed_chunks','completed_multipliers','verified_explicit_rejections','unresolved','elapsed_seconds')}),flush=True)


if __name__ == '__main__':
    main()

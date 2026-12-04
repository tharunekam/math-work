#!/usr/bin/env python3
"""Replay v3 with the frozen independent archive checker, never the search runner."""

import datetime
import json
import math
from pathlib import Path
import platform
import sys
import tarfile
import time

import review_witness_extension as independent
from review_witness_search import require, small_divisors, trial_prime


BASE = Path(__file__).resolve().parent
SEARCH = BASE.parent / 'analysis/search'
OUTPUT = SEARCH / 'run_10e24_continuation_v3'
W = 360360
N = 1 << 24
FIRST_INDEX = 11
REQUESTED = 53
SHIFTS = (1,2,3,4,6,12,8,24,5,9,10,18,20)
FORMS = (24,12,8,6,4,3,2,1)
BINDING = {
    'runner_source_sha256':'3b868f5172b59ee2c16df050d11159cbfb515c9439723129d75173837751b8c6',
    'helper_source_sha256':'8b1a9db412a519fe28b948391443e56b2f8a7c88125ae7a07c16c112279243c0',
    'config_sha256':'66f4134833fd7a81c76186e7874d2a65fb0c10d6a5c094368c62c8b334c0e71f',
}
sha = independent.sha


def run():
    started = time.monotonic()
    config_raw = (SEARCH/'chunk_continuation_v3_config.json').read_bytes()
    config = json.loads(config_raw)
    require(sha((SEARCH/'run_chunks_v3.py').read_bytes()) == BINDING['runner_source_sha256'] == config['required_runner_sha256'], 'Runner identity mismatch')
    require(sha((SEARCH/'run_search.py').read_bytes()) == BINDING['helper_source_sha256'] == config['required_helper_sha256'], 'Helper identity mismatch')
    require(sha(config_raw) == BINDING['config_sha256'] and (OUTPUT/'run_config.json').read_bytes() == config_raw, 'Config identity mismatch')
    previous = SEARCH/'run_10e24_extension_64/run_summary.json'
    follow = SEARCH/'candidate_followup_chunk010.json'
    require(sha(previous.read_bytes()) == config['previous_run_summary_sha256'] == '9947958bb2e2f8e68d903d20f8cd42d04d5f5257c838b562ee88cc626885dd22', 'Prior stopped run digest mismatch')
    require(sha(follow.read_bytes()) == config['previous_candidate_followup_sha256'] == '643ec65368cb097118898cd31e89a78aebfc5948904741c14c2a380347cafe04', 'Prior follow-up digest mismatch')
    first = int(config['t_start'])
    require(int(json.loads(previous.read_bytes())['t_end_inclusive'])+1 == first == 2775002775204101595, 'Gap/overlap with v2')
    require(config['chunk_size'] == N and config['chunk_count'] == REQUESTED and config['first_chunk_index'] == FIRST_INDEX, 'Unexpected chunk configuration')
    require(config['sieve_shifts'] == list(SHIFTS) and config['stop_on_unresolved'] is True and config['W'] == W, 'Bad shift/wheel/stop specification')
    require(config['max_output_bytes'] == 32*1024**2 and config['prime_bound'] == 65536, 'Unexpected resource/modulus bound')
    require(len(set(SHIFTS)) == 13 and max(SHIFTS) == 24 and set(FORMS).issubset(SHIFTS), 'Invalid v3 shifts')
    for k in SHIFTS:
        require(k>0 and W%k==0 and 4*len(small_divisors(k))>k+2, 'No valid paired-divisor violation for shift')
    require(first+N*REQUESTED-1 == int(config['expected_final_t_end_inclusive']) == 2775002776093294042, 'Last multiplier mismatch')
    require((first+N*REQUESTED-1)*W == int(config['expected_final_n']), 'Last endpoint mismatch')
    v2_review_src = (BASE/'review_witness_extension.py').read_bytes()
    v1_review_src = (BASE/'review_witness_search.py').read_bytes()
    require(sha(v2_review_src) == '4870ea4c6f8c282c63ef8cee249582431a82e661c3a5915a793cf4be91f1cb91', 'Independent arithmetic engine changed')
    require(sha(v1_review_src) == '17777caf18d99b7864c9d9bc4b4f95eb334ebbd534d0db4e963eab3e8dd57077', 'Independent affine-form helper changed')
    # Configure the already reviewed Python module in this process only. Its
    # immutable source bytes stay unchanged. check_chunk calculates start as
    # FIRST + absolute_loop_index*N: v2 origin + 11*N equals the v3 origin.
    require(independent.FIRST + FIRST_INDEX*N == first and independent.COUNT == N and independent.W == W, 'Wrong common absolute-index origin')
    independent.OUTPUT = OUTPUT
    independent.BINDING = BINDING
    independent.SHIFTS = SHIFTS
    moduli = [p for p in range(2,65537) if math.gcd(W,p)==1 and trial_prime(p)]
    require(len(moduli)==6536 and max(moduli)==65521, 'Unexpected modulus set')
    rows = []
    deadline = time.monotonic()+600
    for offset in range(REQUESTED):
        i = FIRST_INDEX + offset
        while True:
            lines = (OUTPUT/'chunk_index.jsonl').read_text().splitlines()
            if len(lines)>offset or (OUTPUT/'run_summary.json').exists(): break
            require(time.monotonic()<deadline, 'Archive did not stabilize')
            time.sleep(1)
        if len(lines)<=offset: break
        record = json.loads(lines[offset])
        row = independent.check_chunk(i,record,moduli)
        with tarfile.open(OUTPUT/record['archive'],'r:gz') as archive:
            req = json.load(archive.extractfile('request.json'))
            require(req['exploratory_cofactor_shifts_in_order']==list(FORMS), 'Exploratory test orders changed')
            for line in archive.extractfile('candidate_records.jsonl'):
                cand = json.loads(line)
                require(set(cand['exploratory_cofactor_tests'])=={str(k) for k in FORMS}, 'Wrong exploratory form count')
        rows.append(row)
        print(json.dumps({'checkpoint':'v3_chunk_reviewed','chunk_index':i,'explicit_rejections':row['explicit_rejections'],'unresolved':row['unresolved']}),flush=True)
        if row['unresolved']: break
    while not (OUTPUT/'SHA256SUMS').is_file():
        require(time.monotonic()<deadline,'Final manifest did not stabilize')
        time.sleep(1)
    paths = {p.name:p for p in OUTPUT.iterdir() if p.is_file()}
    top = paths['SHA256SUMS'].read_bytes()
    independent.verify_manifest(top,{k:p.read_bytes() for k,p in paths.items() if k!='SHA256SUMS'})
    total_bytes = sum(p.stat().st_size for p in paths.values())
    require(total_bytes<=config['max_output_bytes'],'Output exceeds cap')
    index = [json.loads(line) for line in paths['chunk_index.jsonl'].read_text().splitlines()]
    summary = json.loads(paths['run_summary.json'].read_bytes())
    receipt = json.loads(paths['run_receipt.json'].read_bytes())
    require(len(rows)==len(index)==summary['completed_chunks'],'Missing/unreviewed chunks')
    names = {f'chunk_{FIRST_INDEX+o:03d}.tar.gz' for o in range(len(rows))}
    require(set(paths)==names|{'run_config.json','chunk_index.jsonl','run_summary.json','run_receipt.json','progress.json','SHA256SUMS'},'Unindexed output or missing file')
    require(all(row['archive_sha256']==r['archive_sha256'] for row,r in zip(rows,index,strict=True)),'Archive index changed during review')
    require(all(summary[k]==receipt[k]==v for k,v in BINDING.items()),'Final binding mismatch')
    require(summary==json.loads(paths['progress.json'].read_bytes()),'Final progress copy mismatch')
    require(summary['status']==receipt['status'] and receipt['exit_code']==0,'Final receipt mismatch')
    unresolved = sum(r['unresolved'] for r in rows)
    if unresolved:
        require(rows[-1]['unresolved']==unresolved and summary['status']=='STOPPED_ON_UNRESOLVED_CANDIDATE','Run continued beyond first unresolved chunk')
    elif len(rows)==REQUESTED:
        require(summary['status']=='ALL_REQUESTED_CHUNKS_EXACTLY_REJECTED','Incorrect final success status')
    else:
        require(summary['status']=='STORAGE_LIMIT_BEFORE_ARCHIVE_WRITE','Unexplained partial stop')
    total = len(rows)*N
    rules = sum(r['rules'] for r in rows)
    congruences = sum(r['congruence_including_fixed'] for r in rows)
    rejects = sum(r['explicit_rejections'] for r in rows)
    require(total==summary['completed_candidate_count'] and REQUESTED*N==summary['requested_candidate_count'],'Wrong final range cardinality')
    require(summary['t_start']==str(first) and summary['t_end_inclusive']==(rows[-1]['t_end_inclusive'] if rows else None),'Wrong final archived endpoints')
    require(congruences==summary['congruence_rejections_including_fixed'] and rejects==summary['explicit_divisor_rejections'] and unresolved==summary['unresolved_survivors'],'Wrong aggregate counts')
    require(congruences+rejects+unresolved==total,'Final partition has gap/overlap')
    require(summary['archive_bytes']==sum(r['archive_bytes'] for r in rows),'Wrong archive bytes total')
    require(summary['formal_lean_verified'] is False and summary['full_root_proved'] is False,'Wrong formal status')
    report = {'status':'PASS_INDEPENDENT_V3_ARCHIVE_AND_INTEGER_COVERAGE_REPLAY','run_status':summary['status'],'reviewer':'/root/local_toolchain','binding':BINDING,'review_script_sha256':sha(Path(__file__).read_bytes()),'archive_checker_sha256':sha(v2_review_src),'affine_form_checker_sha256':sha(v1_review_src),'completed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'elapsed_seconds':time.monotonic()-started,'python_version':platform.python_version(),'argv':[sys.executable,str(Path(__file__).resolve())],'manifest_sha256':sha(top),'summary_sha256':sha(paths['run_summary.json'].read_bytes()),'receipt_sha256':sha(paths['run_receipt.json'].read_bytes()),'completed_chunks':len(rows),'completed_multipliers':total,'t_start':str(first),'t_end_inclusive':summary['t_end_inclusive'],'independently_replayed_modular_rules':rules,'congruence_rejections_including_fixed':congruences,'verified_explicit_rejections':rejects,'verified_divisor_entries':sum(r['verified_divisor_entries'] for r in rows),'unresolved':unresolved,'archive_bytes':summary['archive_bytes'],'total_output_bytes':total_bytes,'cofactor_primality_or_factorization_calls':0,'formal_lean_verified':False,'full_root_proved':False,'chunks':rows}
    (BASE/'WITNESS_CONTINUATION_V3_REVIEW.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ('status','run_status','completed_chunks','completed_multipliers','verified_explicit_rejections','unresolved','elapsed_seconds')}),flush=True)


if __name__=='__main__':
    run()

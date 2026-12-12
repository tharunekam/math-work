#!/usr/bin/env python3
"""Independent, non-executing review of the exact three-file E107 repair."""
from pathlib import Path
import collections
import datetime
import difflib
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/68e06c5b6da3')
WORK = ROOT / 'math-work'
INPUT = WORK / 'verification/e107-reduced-9538/session-n2xr/canonical-interface'
OUT = Path(__file__).resolve().parent
SESSION = 'sess-20261211-2304-n2xr'
PIN = {
    'Root': {'original': (330542, 'd66558e71296fd77431bedc7f1b2b0fe530d6e45db8ff477762757181360444d', 'a13c79cf56aed9c464a11be9ea8681c129902d58'), 'candidate': (330552, 'b3f11c1beb3f2f7b0fd15175474352308709280d3eb08fa1e9f16cbda751ec4b', '66aa13f11663587681fd3c25617f647523512aea')},
    'Child': {'original': (98762, '09271e20a35a25b673f43b5654db0f264a9dc360d642fdc267ef21eea5c2a143', '2bfbe76496c645ad6b5f33191d0770516944891b'), 'candidate': (98762, '09271e20a35a25b673f43b5654db0f264a9dc360d642fdc267ef21eea5c2a143', '2bfbe76496c645ad6b5f33191d0770516944891b')},
    'Leaf': {'original': (2862, '4cdca27ecef91eb0f668ad27cd520078255b5d0772e4acec1fe81abd2c5d2111', '076297824632374a679ecee50391e5d28d252c3c'), 'candidate': (2862, '4cdca27ecef91eb0f668ad27cd520078255b5d0772e4acec1fe81abd2c5d2111', '076297824632374a679ecee50391e5d28d252c3c')},
}

def describe(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def check_pin(data, pin):
    result = describe(data)
    assert tuple(result.values()) == pin, (result, pin)
    return result

def read_json(rel):
    return json.loads((INPUT / rel).read_text())

def sha_inputs(paths):
    return {str(p.relative_to(ROOT)): describe(p.read_bytes()) for p in sorted(paths)}

def lean_code(text):
    # Remove nested comments and strings, preserving offsets/newlines for token checks.
    result = list(text)
    i = 0
    depth = 0
    string = False
    line_comment = False
    while i < len(text):
        two = text[i:i+2]
        if line_comment:
            if text[i] == '\n': line_comment = False
            else: result[i] = ' '
        elif depth:
            if two == '/-':
                result[i:i+2] = '  '; depth += 1; i += 1
            elif two == '-/':
                result[i:i+2] = '  '; depth -= 1; i += 1
            elif text[i] != '\n': result[i] = ' '
        elif string:
            if text[i] == '\\' and i + 1 < len(text):
                result[i:i+2] = '  '; i += 1
            else:
                if text[i] == '"': string = False
                if text[i] != '\n': result[i] = ' '
        elif two == '--':
            result[i:i+2] = '  '; line_comment = True; i += 1
        elif two == '/-':
            result[i:i+2] = '  '; depth = 1; i += 1
        elif text[i] == '"':
            result[i] = ' '; string = True
        i += 1
    assert depth == 0 and not string
    return ''.join(result)

def main():
    tracked = list((INPUT / 'original').glob('*.lean'))
    tracked += list((WORK / 'lemmas/E107CanonicalN2xr').glob('*.lean'))
    tracked += [INPUT / p for p in ['claim.json', 'source-freeze/source-audit.json',
        'source-freeze/source.patch', 'source-freeze/claim-git-readback.json',
        'source-freeze/failure-48918473359/_temp__result__stock__root__verdict.json',
        'source-freeze/failure-48918473359/_temp__result__raw__stock-root.json',
        'source-freeze/failure-48918473359/artifact-metadata.json']]
    before = sha_inputs(tracked)
    claim = read_json('claim.json')
    claim_readback = read_json('source-freeze/claim-git-readback.json')
    assert claim['session_id'] == SESSION
    assert claim_readback['claim_commit'] == 'd5634281e109681bac2c341ca4b1e37b86064e0e'
    assert claim_readback['immediate_ref_readback']['object']['sha'] == claim_readback['claim_commit']
    claim_blob = next(p['sha'] for p in claim_readback['claim_files'] if p['path'].endswith('/claim.json'))
    assert describe((INPUT/'claim.json').read_bytes())['git_blob'] == claim_blob
    originals = {}; candidates = {}; rows = []
    for name, pins in PIN.items():
        original = (INPUT/'original'/f'{name}.lean').read_bytes()
        candidate = (WORK/'lemmas/E107CanonicalN2xr'/f'{name}.lean').read_bytes()
        originals[name] = original; candidates[name] = candidate
        claimed = next(x for x in claim['exact_packet'] if x['role'] == name.lower())
        assert pins['original'] == (claimed['original_bytes'], claimed['original_sha256'], claimed['original_source_blob'])
        left = check_pin(original, pins['original']); right = check_pin(candidate, pins['candidate'])
        old_text = original.decode(); new_text = candidate.decode()
        old_options = re.findall(r'^set_option .+$', old_text, re.M)
        new_options = re.findall(r'^set_option .+$', new_text, re.M)
        assert old_options == new_options
        old_imports = re.findall(r'^import .+$', old_text, re.M)
        new_imports = re.findall(r'^import .+$', new_text, re.M)
        assert old_imports == new_imports
        comments = re.findall(r'/\-[\s\S]*?\-/', old_text)
        assert comments == re.findall(r'/\-[\s\S]*?\-/', new_text)
        code = lean_code(new_text)
        banned = {token: len(re.findall(r'\b'+token+r'\b',code)) for token in ['sorry','admit','axiom','unsafe','native_decide']}
        assert not any(banned.values()), banned
        final_name = 'OMA.solution' if name == 'Leaf' else 'main'
        pattern = r'^theorem ' + re.escape(final_name) + r'\s*:[\s\S]*?:= by'
        old_signatures = re.findall(pattern, old_text, re.M)
        new_signatures = re.findall(pattern, new_text, re.M)
        assert old_signatures == new_signatures and len(new_signatures) == 1
        hypotheses = re.findall(r'^def H[1-4] : Prop := .+$',new_text,re.M)
        assert hypotheses == re.findall(r'^def H[1-4] : Prop := .+$',old_text,re.M)
        rows.append({'name':name,'target_path':claimed['target_path'],'original':left,'candidate':right,
            'byte_identical': original==candidate,'line_count':len(new_text.splitlines()),
            'imports':new_imports,'options_count':len(new_options),'options_histogram':dict(collections.Counter(new_options)),
            'options_byte_identical':True,'all_comments_byte_identical':True,'comment_blocks':len(comments),
            'public_hypotheses':hypotheses,'final_exact_signature':new_signatures[0],
            'forbidden_token_counts_excluding_comments_strings':banned})
    old = b'(simp_all [Row.lits, Satisfied, Atom.value]; grind)'
    new = b'(simp_all [Row.lits, Satisfied, Atom.value]; all_goals grind)'
    assert originals['Root'].count(old) == 1
    assert candidates['Root'] == originals['Root'].replace(old,new,1)
    assert candidates['Root'].count(new) == 1
    assert candidates['Root'].replace(new,old,1) == originals['Root']
    assert all(originals[n] == candidates[n] for n in ['Child','Leaf'])
    original_lines = originals['Root'].decode().splitlines(keepends=True)
    candidate_lines = candidates['Root'].decode().splitlines(keepends=True)
    assert len(original_lines) == len(candidate_lines)
    changed_lines = [i for i,(a,b) in enumerate(zip(original_lines,candidate_lines),1) if a!=b]
    assert changed_lines == [2817]
    diff = ''.join(difflib.unified_diff(original_lines,candidate_lines,fromfile='original/Root.lean',tofile='lemmas/E107CanonicalN2xr/Root.lean'))
    assert diff.encode() == (INPUT/'source-freeze/source.patch').read_bytes()
    (OUT/'independent-source.patch').write_text(diff)
    verdict = read_json('source-freeze/failure-48918473359/_temp__result__stock__root__verdict.json')
    raw = read_json('source-freeze/failure-48918473359/_temp__result__raw__stock-root.json')
    assert verdict['verdict'] == 'rejected' and raw['exit_code'] == 1
    errors = re.findall(r'^(.+\.lean):(\d+):(\d+): error: (.+)$',verdict['log'],re.M)
    assert len(errors) == 3 and all(e[1:]==('2817','84','No goals to be solved') for e in errors)
    assert 'sorryAx' in verdict['log']
    exact_hypotheses = ['∀ i : Nat, i < 256 → E107Copy91.Refuted i',
        '∀ i : Nat, 256 ≤ i → i < 512 → E107Copy91.Refuted i',
        '∀ i : Nat, 512 ≤ i → i < 768 → E107Copy91.Refuted i',
        '∀ i : Nat, 768 ≤ i → i < 990 → E107Copy91.Refuted i']
    assert verdict['hypotheses'] == exact_hypotheses
    assert rows[0]['public_hypotheses'] == [f'def H{i} : Prop := {h}' for i,h in enumerate(exact_hypotheses,1)]
    assert raw['argv'][2] == verdict['file'] == rows[0]['target_path']
    after = sha_inputs(tracked)
    assert before == after
    report = {'schema':'independent-e107-three-file-source-review-v1','session_id':SESSION,
        'reviewer':'/root/submission_review','reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status':'PASS_EXACT_SOURCE_REPAIR_REVIEW_STOCK_PENDING',
        'claim_commit':claim_readback['claim_commit'],'inputs':before,'sources':rows,
        'exact_edit':{'line':2817,'old':old.decode(),'new':new.decode(),'inserted_bytes':10,
            'root_changed_lines':changed_lines,'inverse_restores_original_full_bytes':True,
            'only_one_changed_file':True,'independent_patch_equals_producer_patch':True},
        'mechanism':'The prior stock errors locate the unconditional grind after simp_all at the sole edited line. all_goals applies grind to remaining goals and permits the empty-goal case. This source review does not establish elaboration or kernel acceptance.',
        'original_failure':{'run':48918473359,'job':150451383835,'worker':'c5ebfd9ef12852631f1f28a64358ab20240c2762',
            'official_verdict':verdict['verdict'],'raw_exit_code':raw['exit_code'],'error_count':len(errors),
            'errors':[{'file':e[0],'line':int(e[1]),'column':int(e[2]),'message':e[3]} for e in errors],
            'sorryAx_present_in_original_failed_log':True,
            'evidence_scope':'Independently parsed locally preserved selected raw artifact members; the complete historical 18.9 MB ZIP was not downloaded or independently reauthenticated in this review.'},
        'attribution':'All original source comments and attribution bytes preserved, including registered parent, geometric obstruction, W9061580/W9061629, b95b, 92ea, a639, 3823, 7759 and l8f5 where originally present.',
        'bounded_scope':{'root':'Conditional reduction retaining the four original ranges [0,256), [256,512), [512,768), [768,990).',
            'child':'Partition of the first range into singleton index 21 and the remaining 255 cases.',
            'leaf':'Sample index 21 only.','all_990_canonical_leaves_proved':False,
            'full_erdos_107_proved':False,'new_lean_execution':False,'stock_acceptance':False},
        'limitations':['A passing source review is not an accepted stock result. Sequential root/child/leaf stock checks and the already required compiler, kernel, type and ordered axiom gates remain mandatory.',
            'This local source comparison does not refresh remote filing priority or ownership beyond the preserved claim readback.',
            'The preserved selection record reports HTTP429 for its prerequisite source read; exact prerequisite bytes must be verified during fresh canonical staging. No new prerequisite byte read is claimed.'],
        'peer_input_hashes_unchanged':True}
    (OUT/'independent-source-review.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
    print(json.dumps({'status':report['status'],'changed_lines':changed_lines,'source_files':len(rows),
        'source_sizes':[r['candidate']['bytes'] for r in rows],'report':str(OUT/'independent-source-review.json')},indent=2))

if __name__ == '__main__': main()

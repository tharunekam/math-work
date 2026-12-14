#!/usr/bin/env python3
"""Authenticate frozen completed local work; read active work without editing it."""
import datetime
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
WS = WORK.parent
FRONTIER = WORK / 'frontier-block-b3e8'
FILTERED = WORK / 'region-rows-b3e8'
PROJECT = FRONTIER / 'project'
SESSION = 'sess-20261214-0606-b3e8'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
NS = 'E1052SessionB3e8.Row841Compact'
PREFIX = 'lemmas.E1052SessionB3e8.Row841Compact'

def meta(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def bound(b, r):
    a = meta(b)
    for k in ['bytes', 'sha256', 'git_blob']:
        if k in r:
            assert a[k] == r[k], (k, a[k], r[k])

def js(obj):
    return (json.dumps(obj, indent=2, sort_keys=True) + '\n').encode()

def load(path):
    return json.loads(path.read_bytes())

def authenticate_commands(directory, commands, project):
    texts, parsed, objects = {}, [], []
    for index, cmd in enumerate(commands):
        assert cmd['index'] == index and cmd['status'] == 'passed' and cmd['exit_code'] == 0
        assert cmd['failure_reason'] is None and 0 < cmd['elapsed_seconds'] < cmd['timeout_seconds'] + 5
        assert cmd['rss_limit_mib'] == 3500 and cmd['rss_sampling_seconds'] == 0.2
        assert cmd['peak_sampled_group_rss_bytes'] <= 3500 * 2 ** 20
        assert cmd['cwd'] == str(project)
        assert cmd['environment'] == {'PATH': str(WS / 'toolchain/lean-4.33.1-linux/bin') + ':/usr/bin:/bin',
                                     'LEAN_PATH': str(project) + ':' + str(WS / 'h3-inputs'), 'LANG': 'C.UTF-8'}
        for kind in ['stdout', 'stderr', 'resources']:
            r = cmd[kind]
            b = (directory / r['path']).read_bytes()
            bound(b, r)
            texts[r['path']] = b
        assert texts[cmd['stderr']['path']] == b''
        samples = [json.loads(x) for x in texts[cmd['resources']['path']].decode().splitlines()]
        assert samples and max(s['rss_bytes'] for s in samples) == cmd['peak_sampled_group_rss_bytes']
        assert all(0 <= s['elapsed_seconds'] <= cmd['elapsed_seconds'] and s['rss_bytes'] >= 0 for s in samples)
        if index == 0:
            assert cmd['label'] == 'lean-version' and cmd['argv'] == ['lean', '--version'] and cmd['timeout_seconds'] == 30
            assert b'4.33.1' in texts[cmd['stdout']['path']] and b'819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in texts[cmd['stdout']['path']]
            continue
        label = cmd['label']
        assert cmd['timeout_seconds'] == 300
        if label.startswith('compile-'):
            module = label.removeprefix('compile-')
            path = module.replace('.', '/')
            assert cmd['argv'] == ['lean', '--trust=0', '-M3500', '-j1', '-DElab.async=false',
                                    '-DwarningAsError=true', '--json', '-o', path + '.olean', path + '.lean']
            source = (project / (path + '.lean')).read_bytes().decode()
            events = [json.loads(x) for x in texts[cmd['stdout']['path']].decode().splitlines()]
            for event in events:
                assert event['severity'] == 'information'
                match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", event['data'], re.S)
                assert match
                name = match.group(1)
                axioms = [a.strip() for a in (match.group(2) or '').split(',') if a.strip()]
                assert set(axioms) <= ALLOWED
                leaf = name.rsplit('.', 1)[-1]
                assert source.splitlines()[event['pos']['line'] - 1].strip() in ['#print axioms ' + leaf, '#print axioms ' + name]
                parsed.append({'declaration': name, 'axioms': axioms})
            objects.append({'module': module, 'path': path + '.olean', **meta((project / (path + '.olean')).read_bytes())})
        else:
            assert label.startswith('kernel-')
            module = label.removeprefix('kernel-')
            assert cmd['argv'] == ['leanchecker', '-v', module]
            assert 'replaying ' + module in texts[cmd['stdout']['path']].decode().splitlines()
            assert commands[index - 1]['label'] == 'compile-' + module
    return texts, parsed, objects

verifier = WS / 'math-work/verification/erdos1052/session-b3e8/row688/verify.py'
verifier_b = verifier.read_bytes()
assert meta(verifier_b)['git_blob'] == 'c9f4217694fffe739d449530ba513a704cc8c6be'
runtime = [
    {'path': str(WS / 'toolchain/lean-4.33.1-linux/bin/lean'), 'bytes': 9024, 'sha256': 'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'},
    {'path': str(WS / 'toolchain/lean-4.33.1-linux/bin/leanchecker'), 'bytes': 50896, 'sha256': '84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0'},
    {'path': str(WS / 'h3-inputs/PureNumericDefault.olean'), 'bytes': 9561520, 'sha256': '17d6165e17493bfb30a5eff642ed152c886213d6f3b9c8b9f805c6779833f9b9'},
]
for r in runtime:
    bound(Path(r['path']).read_bytes(), r)
core_b = (WS / 'h3-inputs/PureNumericDefault.lean').read_bytes()
assert meta(core_b)['git_blob'] == '900aa63f3c5c4f730f6bd0cf57e7bcab624fd965'

# Exact new filtered-list helper: actual strict compile and separate kernel.
fd = FILTERED / 'attempt-01'
source = (fd / 'FilteredRowsB3e8.lean').read_bytes()
assert source == (FILTERED / 'project/FilteredRowsB3e8.lean').read_bytes()
bound(source, load(fd / 'source-binding.json'))
assert meta(source)['git_blob'] == 'fe1fd8a594d99c9f415fca189eb80fcd1e618b14'
fcommands, fresult = load(fd / 'commands.json'), load(fd / 'result.json')
ftexts, faudits, fobjects = authenticate_commands(fd, fcommands, FILTERED / 'project')
assert len(fcommands) == 3 and len(ftexts) == 9 and len(faudits) == 6
assert faudits == fresult['axiom_reports']
names = ['allClosed_each','closed_in_of_filter','ordinary_filter_10321','holes_filter_10321','ordinary_at_10321','holes_at_10321']
assert [a['declaration'] for a in faudits] == ['E1052SessionB3e8.FilteredRows.' + n for n in names]
assert faudits[2]['axioms'] == faudits[3]['axioms'] == []
assert fresult['status'] == 'GENERIC_FILTER_TRANSPORT_AND_EXACT_10321_FILTERS_KERNEL_VERIFIED'
assert fresult['ordinary_filter_empty'] and fresult['six_hole_filter_exactly10321'] and fresult['six_hole_closure_still_explicit_premise']
core = core_b.decode()
ordinary = [int(x) for x in re.search(r'def ordinaryRows : List Nat := \[([^\]]*)\]', core)[1].replace('\n','').split(',')]
holes = [int(x) for x in re.search(r'def sixHoleRows : List Nat := \[([^\]]*)\]', core)[1].replace('\n','').split(',')]
assert len(ordinary) == 849 and len(holes) == 73
assert [w for w in ordinary if w == 10321] == [] and [w for w in holes if w == 10321] == [10321]
text = source.decode()
assert 'def AllClosed (mode : Mode) : List Nat → Prop\n  | [] => True\n  | w :: rows => (searchMode w 53 mode).unresolved = 0 ∧ AllClosed mode rows' in text
assert '(h : AllClosed mode (rows.filter fun w => decide (region w))) :' in text
assert '∀ w, region w → w ∈ rows → (searchMode w 53 mode).unresolved = 0 := by' in text
assert '(closed : (searchMode 10321 53 .sixHoles).unresolved = 0) :' in text
assert 'exact ⟨closed, True.intro⟩' in text
filtered_report = {'schema':'e1052-filtered-rows-independent-actual-review-v1','session_id':SESSION,
    'reviewer':'/root/audit_prs','status':'ACTUAL_GENERIC_TRANSPORT_AND_TWO_EXACT_FILTERS_AUTHENTICATED',
    'source':meta(source),'driver':meta((FILTERED/'run.py').read_bytes()),'recorder':meta(verifier_b),
    'commands':3,'raw_streams':9,'strict_compiles':1,'independent_kernel_replays':1,
    'exact_source_position_axiom_reports':6,'empty_axiom_filter_equalities':2,'native_objects':fobjects,
    'original_row_counts':{'ordinary':849,'six_holes':73},'ordinary_filter_10321':[],'holes_filter_10321':[10321],
    'generic_AllClosed_induction_retains_depth_53_and_explicit_closures':True,
    'six_hole_semantic_closure_remains_explicit_premise':True,'runtime_rehashed_at_review':runtime,
    'new_Lean_jobs':0,'ref_writes':0,'concrete_row_closures_supplied':0,'full_H3_proof':False,'stock_verdict':None}
(HERE/'filtered-rows-review.json').write_bytes(js(filtered_report))
filtered_packet = {p.relative_to(FILTERED).as_posix():p.read_bytes().decode() for p in sorted(FILTERED.rglob('*')) if p.is_file() and p.suffix != '.olean'}
filtered_packet['independent-review.json'] = js(filtered_report).decode()
filtered_packet['independent-reviewer.py'] = Path(__file__).read_bytes().decode()
filtered_packet['unchanged-recorder.py'] = verifier_b.decode()
filtered_packet['runtime-and-core-rechecked.json'] = js(runtime).decode()
(HERE/'filtered-packet-files.json').write_text(json.dumps(filtered_packet,ensure_ascii=True,sort_keys=True,separators=(',',':'))+'\n')

# Freeze ONLY the completed Block00--06 records; never copy a running entry or
# pretend that the unfinished blocks stage has produced a final result.
manifest = load(FRONTIER/'source-manifest.json')
source_review = load(HERE/'review.json')
bound((FRONTIER/'source-manifest.json').read_bytes(),source_review['manifest'])
source_map = {r['path']:(PROJECT/r['path']).read_bytes() for r in manifest['sources']}
for r in manifest['sources']:bound(source_map[r['path']],r)
init = FRONTIER/'init-01'
ir = load(init/'result.json'); ic = load(init/'commands.json')
itexts, iaudits, iobjects = authenticate_commands(init,ic,PROJECT)
assert len(ic)==13 and len(itexts)==39 and len(iaudits)==243 and iaudits==ir['axiom_reports']
assert ir['stage']=='init' and ir['status']=='ALL_REQUESTED_MODULES_STRICTLY_COMPILED_AND_KERNEL_REPLAYED'
assert ir['modules']==['lemmas.H3ResidualF2f3.Composition','lemmas.H3SegmentedF2f3.Adapter','lemmas.E1052Session9a73.Frontier','PackedPathB3e8',PREFIX+'.Defs',PREFIX+'.InputGuard']
assert load(init/'runtime-and-core-before.json')==load(init/'runtime-and-core-after.json')==runtime
for r in load(init/'native-object-bindings.json'):bound((PROJECT/r['path']).read_bytes(),r)
blocks = FRONTIER/'blocks-01'
live = load(blocks/'commands.json')
bc = live[:15]
expected_labels=['lean-version']
for i in range(7):expected_labels += ['compile-'+PREFIX+f'.Block{i:02d}','kernel-'+PREFIX+f'.Block{i:02d}']
assert len(bc)==15 and [c['label'] for c in bc]==expected_labels
btexts, baudits, bobjects = authenticate_commands(blocks,bc,PROJECT)
assert len(btexts)==45 and len(baudits)==7
assert [a['declaration'] for a in baudits]==[NS+f'.block{i:02d}' for i in range(7)]
assert load(blocks/'runtime-and-core-before.json')==runtime
for folder in [init,blocks]:
    assert load(folder/'source-manifest.json')==manifest
    for path,b in source_map.items():assert (folder/'source-snapshot'/path).read_bytes()==b
checkpoint={'schema':'e1052-row841-completed-block-checkpoint-v1','session_id':SESSION,
    'reviewer':'/root/audit_prs','status':'COMPLETED_BLOCKS_00_TO_06_AUTHENTICATED_PARTIAL_ROW',
    'captured_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_manifest':meta((FRONTIER/'source-manifest.json').read_bytes()),
    'source_review_git_blob':'cc66ccb24cd7680f07c7ad465236cc76d2476b3b',
    'all_source_files_bound':len(source_map),'initialization_commands':13,'initialization_streams':39,
    'initialization_compile_kernel_pairs':6,'initialization_axiom_reports':243,
    'completed_block_indices':list(range(7)),'completed_original_check_indices':list(range(56)),
    'block_commands_including_version':15,'block_streams':45,'block_compile_kernel_pairs':7,'block_axiom_reports':baudits,
    'total_commands':28,'total_raw_streams':84,'total_compile_kernel_pairs':13,'total_axiom_reports':250,
    'remaining_block_indices':list(range(7,15)),'remaining_original_check_indices':list(range(56,120)),
    'block_source_and_object_bindings':bobjects,'all_init_native_objects':iobjects,
    'runtime_rehashed_at_review':runtime,'no_unfinished_command_entry_or_stream_copied':True,
    'native_binding_timing':'Completed block objects were hashed at checkpoint review; init objects also match its completed-stage receipt. Later blocks use other module paths.',
    'full_row841_compaction_verified':False,'final_guard_verified':False,
    'new_Lean_jobs':0,'ref_writes':0,'new_row_closures_supplied':0,'full_H3_proof':False,'stock_verdict':None}
(HERE/'checkpoint-00-06-review.json').write_bytes(js(checkpoint))
packet={'source-manifest.json':(FRONTIER/'source-manifest.json').read_bytes().decode(),
        'generate.py':(FRONTIER/'generate.py').read_bytes().decode(),'run.py':(FRONTIER/'run.py').read_bytes().decode(),
        'unchanged-recorder.py':verifier_b.decode(),'independent-checkpoint-reviewer.py':Path(__file__).read_bytes().decode(),
        'independent-source-review.json':(HERE/'review.json').read_bytes().decode(),
        'independent-source-reviewer.py':(HERE/'review.py').read_bytes().decode(),
        'checkpoint-00-06/commands.json':js(bc).decode(),'checkpoint-00-06/checkpoint.json':js(checkpoint).decode(),
        'checkpoint-00-06/native-object-bindings-at-review.json':js(bobjects).decode(),
        'checkpoint-00-06/runtime-and-core-rechecked.json':js(runtime).decode(),
        'checkpoint-00-06/runtime-and-core-before.json':(blocks/'runtime-and-core-before.json').read_bytes().decode(),
        'checkpoint-00-06/source-manifest.json':(blocks/'source-manifest.json').read_bytes().decode()}
for path,b in source_map.items():packet['sources/'+path]=b.decode()
for p in sorted(init.rglob('*')):
    if p.is_file():packet['init-01/'+p.relative_to(init).as_posix()]=p.read_bytes().decode()
for path,b in btexts.items():packet['checkpoint-00-06/'+path]=b.decode()
for path,b in source_map.items():packet['checkpoint-00-06/source-snapshot/'+path]=b.decode()
# Re-read selected completed ledger prefix and every selected stream after the
# snapshot. Concurrent append-only progress must not change these exact bytes.
assert load(blocks/'commands.json')[:15]==bc
for path,b in btexts.items():assert (blocks/path).read_bytes()==b
for path,b in source_map.items():assert (PROJECT/path).read_bytes()==b
(HERE/'checkpoint-00-06-packet-files.json').write_text(json.dumps(packet,ensure_ascii=True,sort_keys=True,separators=(',',':'))+'\n')
index={p:meta(t.encode()) for p,t in packet.items()}
(HERE/'checkpoint-00-06-file-index.json').write_bytes(js(index))
print(json.dumps({'filtered':filtered_report,'checkpoint':{k:v for k,v in checkpoint.items() if k not in ['block_source_and_object_bindings','all_init_native_objects','runtime_rehashed_at_review','block_axiom_reports','completed_original_check_indices','remaining_original_check_indices']},'packet_files':len(packet),'unique_blobs':len({r['git_blob'] for r in index.values()})},indent=2))

"""Independent row accounting and grouped-receipt audit for session ced9."""
from pathlib import Path
import collections
import datetime
import hashlib
import json
import re
import subprocess
import sys
import tarfile

ROOT = Path('/workspace/scratch/ad4b91591725/math-work')
HERE = Path(__file__).resolve().parent
PACKET = ROOT / 'lemmas/E1052H3Ced9/remaining'
GROUP = ROOT / 'verification/erdos1052/session-ced9/grouped'
PILOT = ROOT / 'verification/erdos1052/session-ced9/hosted/pilot-48894936373/collected.json'
FROZEN = 'a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c'
def sha(b): return hashlib.sha256(b).hexdigest()
def read(p): return json.loads(p.read_text())
def authenticate(meta):
    for name, identity in meta['files'].items():
        data = (ROOT / name).read_bytes()
        assert len(data) == identity['bytes'] and sha(data) == identity['sha256'], name

pure = (PACKET / 'PureNumericDefault.lean').read_bytes()
assert sha(pure) == FROZEN
text = pure.decode()
# Independently recover each literal table, using bracket boundaries rather than
# trusting any manifest or the generator's row enumeration.
def table(name):
    needle = 'def ' + name + ' : List Nat :='
    assert text.count(needle) == 1, name
    start = text.index('[', text.index(needle))
    end = text.index(']', start)
    body = text[start+1:end]
    assert re.fullmatch(r'[\s,0-9a-fx]*', body), name
    return [int(x.strip(), 0) for x in body.split(',') if x.strip()]
original = {}
for mode, rows_name, count, blocks in [('ordinary','ordinaryRows',849,22),('sixHoles','sixHoleRows',73,2)]:
    ws = table(rows_name)
    cs = [c for i in range(blocks) for c in table(mode + str(i))]
    assert len(ws) == len(cs) == len(set(ws)) == count
    for index in range(count):
        original[(mode, ws[index])] = (index, cs[index])

history_path = ROOT / 'verification/erdos1052/session-ced9/strategy/semantic-inventory-206.json'
history = read(history_path)
inherited = {(r['mode'],r['w']) for r in history['rows'] if r['exact']}
assert len(inherited) == 65
assert all(mode == 'ordinary' for mode, _ in inherited)
group_bases = [12097,12721,16229,18401,19289,20021,23173,23669]
new = {('ordinary',4297)} | {('ordinary',w) for w in group_bases}
pilot_keys = {('ordinary',12329),('ordinary',13649),('sixHoles',16361),('sixHoles',21269)}
old_two = {('ordinary',11621),('sixHoles',14449)}
excluded_keys = inherited | old_two | new | pilot_keys
assert len(excluded_keys) == 80

group = read(GROUP/'coverage.json')
authenticate(group)
assert group['original_source_sha256'] == FROZEN
assert [r['w'] for r in group['rows']] == group_bases
for row in group['rows']:
    assert row['mode'] == 'ordinary'
    assert original[(row['mode'],row['w'])] == (row['index'],int(row['cell'],16))
    assert row['theorem'] == f"E1052H3Ced9.Grouped.row{row['w']}"
compile8 = read(GROUP/'ChunkEightCed9.receipt.json')
kernel8 = read(GROUP/'ChunkEightCed9.kernel.json')
extract8 = read(GROUP/'ExtractEightCed9.receipt.json')
assert compile8['exit_code'] == kernel8['exit_code'] == 0
assert all(c['exit_code'] == 0 for c in extract8['commands'])
with tarfile.open(GROUP/'grouped-native.tar.gz') as archive:
    assert {m.name for m in archive.getmembers()} == {'ChunkEightCed9.lean','ChunkEightCed9.olean','ExtractEightCed9.lean','ExtractEightCed9.olean'}
    archive_bytes = {m.name:archive.extractfile(m).read() for m in archive.getmembers()}
for module, receipt in [('ChunkEightCed9',kernel8),('ExtractEightCed9',extract8)]:
    source = (ROOT/f'lemmas/E1052H3Ced9/Grouped/{module}.lean').read_bytes()
    assert source == archive_bytes[module+'.lean']
    assert sha(source) == receipt['source_sha256']
    assert sha(archive_bytes[module+'.olean']) == receipt['object_sha256']
    assert (GROUP/(module+'.kernel.stdout')).read_text() == 'replaying '+module+'\n'
    assert not (GROUP/(module+'.kernel.stderr')).read_bytes()
axiom_lines = (GROUP/'ChunkEightCed9.stdout').read_text().splitlines() + (GROUP/'ExtractEightCed9.compile.stdout').read_text().splitlines()
assert len(axiom_lines) == 9
assert all(line.endswith('depends on axioms: [propext, Classical.choice, Quot.sound]') for line in axiom_lines)
assert not re.search(r'\b(sorry|admit|axiom|native_decide|implemented_by)\b', ''.join(archive_bytes[n].decode() for n in archive_bytes if n.endswith('.lean')))

manifest = read(PACKET/'manifest.json')
exclusions = read(PACKET/'exclusions.json')
assert sha((PACKET/'exclusions.json').read_bytes()) == manifest['exclusions_sha256']
assert len(exclusions['excluded']) == len({(r['mode'],r['base']) for r in exclusions['excluded']}) == 80
assert {(r['mode'],r['base']) for r in exclusions['excluded']} == excluded_keys
for row in exclusions['excluded']:
    assert original[row['mode'],row['base']] == (row['original_index'],int(row['certificate'],16))
for binding, digest in exclusions['bindings'].items():
    path = PILOT if binding == 'pilot_collection' else ROOT / binding
    assert sha(path.read_bytes()) == digest
one = read(ROOT/'verification/erdos1052/session-ced9/computation/row4297-complete.json')
authenticate(one)

rows = manifest['rows']
assert len(rows) == len({(r['mode'],r['base']) for r in rows}) == 842
assert {(r['mode'],r['base']) for r in rows} == set(original) - excluded_keys
assert collections.Counter(r['mode'] for r in rows) == {'ordinary':772,'sixHoles':70}
assert rows == sorted(rows,key=lambda r:(int(r['certificate'],16).bit_length(),r['mode'],r['base']))
modules = {m['module']:m for m in manifest['modules']}
assert len(modules) == len(manifest['modules']) == 843
for module in modules.values():
    data = (PACKET/module['path']).read_bytes()
    assert sha(data) == module['sha256']
    assert re.findall(r'^import ([A-Za-z0-9_.]+)$',data.decode(),re.M) == module['imports']
for row in rows:
    mode,w,index,cell = row['mode'],row['base'],row['original_index'],row['certificate']
    assert original[mode,w] == (index,int(cell,16))
    suffix = ('Ordinary' if mode == 'ordinary' else 'SixHoles')+str(w)
    ns = 'E1052H3Ced9.Remaining.'+suffix
    assert row['module'] == 'Cell'+suffix and row['theorem'] == ns+'.accepted'
    assert row['semantic_theorem'] == ns+'.closed' and row['position_theorem'] == ns+'.position'
    source = (PACKET/modules[row['module']]['path']).read_text()
    ws,cs = ('ordinaryRows','ordinaryCells') if mode == 'ordinary' else ('sixHoleRows','sixHolesCells')
    assert f'namespace {ns}\n' in source and f'end {ns}\n' in source
    assert f'theorem position : {ws}[{index}]? = some {w} ∧\n    {cs}[{index}]? = some {cell} := by decide +kernel' in source
    assert f'theorem accepted : test .{mode} {w} {cell} = true := by decide +kernel' in source
    assert f'theorem closed : (searchMode {w} 53 .{mode}).unresolved = 0 :=\n  single _ _ _ accepted' in source
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|implemented_by)\b',source)

# Re-run the public generator after independently checking its result.
regenerated = HERE / 'regenerated'
command = [sys.executable,str(ROOT/'verification/erdos1052/session-ced9/full-grid/build.py'),'--root',str(ROOT),'--pilot-collection',str(PILOT),'--output-dir',str(regenerated)]
result = subprocess.run(command,capture_output=True,text=True)
assert result.returncode == 0, result.stderr
names = [m['path'] for m in manifest['modules']] + ['manifest.json','exclusions.json']
assert all((PACKET/name).read_bytes() == (regenerated/name).read_bytes() for name in names)
review = {
  'session_id':'sess-20261211-2240-ced9',
  'reviewer':'h3_computation',
  'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
  'status':'PASS',
  'scope':'Independent table identity, exact residual coverage, generated statements, grouped compiler/kernel artifact authentication; no additional full H3 proof is asserted.',
  'original_source_sha256':FROZEN,
  'generator_sha256':sha((ROOT/'verification/erdos1052/session-ced9/full-grid/build.py').read_bytes()),
  'manifest_sha256':sha((PACKET/'manifest.json').read_bytes()),
  'exclusions_sha256':sha((PACKET/'exclusions.json').read_bytes()),
  'original_count':922,'excluded_count':80,'remaining_count':842,
  'remaining_modes':{'ordinary':772,'sixHoles':70},
  'excluded_groups':{'inherited_exact':65,'inherited_e6b4':2,'new_4297':1,'grouped_eight':8,'hosted_pilot':4},
  'short_rows_kept_open':[5849,9209,23689],
  'grouped_rows':group_bases,
  'grouped_receipts_authenticated':True,
  'grouped_objects_sha256':{'ChunkEightCed9':kernel8['object_sha256'],'ExtractEightCed9':extract8['object_sha256']},
  'grouped_axioms':['propext','Classical.choice','Quot.sound'],
  'generator_regeneration_exit_code':result.returncode,
  'regenerated_files_compared':len(names),
  'whole_H3_proved':False,'stock_verdict':None,
}
(HERE/'review.json').write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps(review,indent=2))

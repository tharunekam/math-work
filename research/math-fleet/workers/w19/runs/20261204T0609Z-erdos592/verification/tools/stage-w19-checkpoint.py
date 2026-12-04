"""Prepare an exact-content Git tree payload for this worker's namespace.

This script only reads local receipts and writes a transient staging file.
GitHub's expected-head, non-force ref update remains a separate operation.
"""
import hashlib
import json
from pathlib import Path
import sys

v = Path(__file__).resolve().parent
root = v.parent
run = 'research/math-fleet/workers/w19/runs/20261204T0609Z-erdos592/'
cfg = json.loads(Path(sys.argv[1]).read_text())
paths = {}

def add(source, target):
    text = Path(source).read_text()
    if target in paths and paths[target]['content'] != text:
        raise ValueError('Conflicting target: ' + target)
    paths[target] = dict(path=target, mode='100644', type='blob', content=text)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

for module, count in cfg.get('verified', {}).items():
    summary = json.loads((v/'results'/module/'audit-summary.json').read_text())
    assert summary['declaration_count'] == count
    assert summary['compile_exit_status'] == summary['audit_exit_status'] == 0
    assert summary['compile_output_empty'] and not summary['forbidden_code_tokens']
    assert not summary['official_root_check'] and not summary['whole_erdos592_solved']
    assert all(set(k) <= {'propext', 'Classical.choice', 'Quot.sound'}
               for k in summary['axiom_reports'].values())
    for name, key in [(module, 'source_sha256'), (module+'Audit', 'audit_source_sha256')]:
        src = v/'scratch-modules'/(name+'.lean')
        receipt = json.loads((v/'results'/name/'receipt.json').read_text())
        assert receipt['exit_status'] == 0 and receipt['source_unchanged']
        assert sha(src) == receipt['source_sha256'] == summary[key]
        assert (v/'results'/name/'compile.log').read_text() == receipt['stdout']
        add(src, run+'lean/'+src.name)
        for f in ['receipt.json','compile.log']:
            add(v/'results'/name/f, run+'verification/'+name+'/'+f)
    add(v/'results'/module/'audit-summary.json', run+'verification/'+module+'/audit-summary.json')

drafts = []
for module in cfg.get('drafts', []):
    for name in [module, module+'Audit']:
        src = v/'scratch-modules'/(name+'.lean')
        add(src, run+'drafts/'+src.name)
        drafts.append(dict(module=name, source_sha256=sha(src), bytes=src.stat().st_size,
                           status='FRESH_VERIFICATION_PENDING'))
if drafts:
    dest = run+'drafts/'+cfg['draft_manifest']
    data = dict(recorded_at_utc=cfg['at'], sources=drafts, whole_erdos592_solved=False,
                research_target_sorry_count=2, official_root_check=False)
    paths[dest] = dict(path=dest, mode='100644', type='blob', content=json.dumps(data, indent=2)+'\n')

for local, relative in cfg.get('files', []):
    add(root/local, run+relative)
add(root/'research592/CONTINUATION.md', run+'CONTINUATION.md')
add(root/'research592/STATE.json', 'research/math-fleet/workers/w19/STATE.json')

out = root/'w19-current-tree-payload.json'
out.write_text(json.dumps(list(paths.values()), ensure_ascii=False))
print(json.dumps(dict(path=str(out), characters=len(out.read_text()), files=len(paths),
                      content_bytes=sum(len(e['content'].encode()) for e in paths.values()),
                      verified=cfg.get('verified', {}), drafts=cfg.get('drafts', []))))

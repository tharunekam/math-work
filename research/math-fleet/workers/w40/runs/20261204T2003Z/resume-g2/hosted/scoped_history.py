"""Summarize completed one-file runs from authenticated GitHub archives and the kernel's cgroup evidence."""
from pathlib import Path
import json
from audit_scoped_result import audit

root=Path(__file__).resolve().parent.parent
rows=[]
for f in sorted(root.glob('**/official/batch-result.json')):
    a=audit(f.parent)
    meta=json.loads((f.parent/'github-artifact.json').read_bytes())
    rows.append({
        'source_sha256':a['source_sha256'],
        'source_bytes':a['source_bytes'],
        'base':a['upstream_base'],
        'run':a['run'],
        'job':a['job'],
        'url':f"https://github.com/tharunekam/math-work/actions/runs/{a['run']}",
        'record':str(f.parent.relative_to(root)),
        'verdict':a['official_verdict'],
        'classification':a['classification'],
        'elapsed_seconds':a['elapsed_seconds'],
        'cgroup_peak_bytes':a['charged_peak_bytes'],
        'confirmed_guarded_oom_pids':a['confirmed_guarded_oom_pids'],
        'artifact_id':meta['artifact_id'],
        'artifact_sha256':a['artifact_sha256'],
    })
rows.sort(key=lambda x:x['run'])
(root/'hosted/scoped-history.json').write_text(json.dumps(rows,indent=2)+'\n')
print(f'{len(rows)} completed official batches')

"""Create or revise a standalone research lane using the unchanged pinned checker.
The source file is retained separately and the canonical import is substituted.
This program never modifies coordination, upstream statements, or Git refs.
"""
import argparse,hashlib,json,re,shutil
from pathlib import Path

def prepare(repo,lane,source,theorems,purpose,timeout=900):
    assert re.fullmatch(r'[a-z][a-z0-9-]+',lane)
    worker=repo/'research/math-fleet/workers/w29'
    state=json.loads((worker/'STATE.json').read_text())
    assert state['active_target']=='mo-361229'
    run=repo/state['current_run_path']
    packet=worker/('verification-'+lane)
    checks=run/'checks'/lane
    if not packet.exists():
        shutil.copytree(worker/'verification-normalization-cover',packet)
    checks.mkdir(parents=True,exist_ok=True)
    body=source.read_text()
    assert body.startswith(('import Mathlib\n','import OMAStatements.S_mo_361229\n'))
    assert not re.search(r'\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe)\b',body)
    body=body.replace('import Mathlib\n','import OMAStatements.S_mo_361229\n',1)
    for name in theorems:
        assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',name)
        if '#print axioms '+name not in body:body+='\n#print axioms '+name+'\n'
    request=json.loads((packet/'probe_request.json').read_text())
    request.update(source_sha256=hashlib.sha256(body.encode()).hexdigest(),
        purpose=purpose,timeout_seconds=timeout,requested_helper_axiom_reports=theorems)
    for path in [packet/'probe.lean',checks/'probe.lean']:path.write_text(body)
    for path in [packet/'probe_request.json',checks/'request.json']:path.write_text(json.dumps(request,indent=2)+'\n')
    specification=dict(source_file=str(source.relative_to(repo)),theorems=theorems,purpose=purpose,timeout_seconds=timeout,preparer='prepare_standalone_probe.py')
    (checks/'probe-spec.json').write_text(json.dumps(specification,indent=2)+'\n')
    wf=repo/'.github/workflows'/('w29-'+lane+'.yml')
    wf.write_text((repo/'.github/workflows/w29-normalization-cover.yml').read_text().replace('normalization-cover',lane))
    return request

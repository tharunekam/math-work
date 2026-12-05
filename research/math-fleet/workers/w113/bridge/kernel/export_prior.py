"""Retain the authenticated C04 object export from its original kernel replay."""
import importlib.util
import json
import os
from pathlib import Path

here=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('regional_kernel',here/'kernel.py')
kernel=importlib.util.module_from_spec(spec)
spec.loader.exec_module(kernel)
root=Path.cwd()
request=kernel.read(here/'export-c04.json')
manifest=kernel.read(kernel.STAGE/'manifest.json')
parameters=kernel.read(kernel.SH/'request.json')
verdict=kernel.read(root/'previous/receipts/verdict.json')
assert request['repository']==os.environ['GITHUB_REPOSITORY']
assert request['source_commit']==verdict['runtime']['github_sha']
assert request['archive_sha256']==verdict['archive']==parameters['archive_sha256']
assert request['namespace']==manifest['namespace']
assert verdict['verified'] and verdict['source']==manifest['original_sha256']
assert verdict['runtime']==kernel.read(kernel.SH/'runtime.json')
assert sorted(verdict['axioms'])==verdict['axioms'] and set(verdict['axioms'])<={'propext','Classical.choice','Quot.sound'}
for lane,modules in enumerate(kernel.division(manifest)):
    ack=kernel.read(kernel.RECEIPTS/f'lane{lane}.json')
    assert ack['github_sha']==request['source_commit'] and ack['modules']==modules
for name in ['H1Bridge',manifest['context'],*manifest['modules']]:
    transferred=kernel.read(kernel.RECEIPTS/(name+'.json'))
    original=kernel.read(root/'previous/receipts'/(name+'.json'))
    assert transferred==original
name=manifest['entry']
original=kernel.read(root/'previous/receipts'/(name+'.json'))
actual=kernel.compile_one(name)
assert original['source_sha256']==actual['source_sha256'] and original['outputs']==actual['outputs']
export=kernel.export_region(manifest,parameters,verdict)
kernel.write(kernel.RECEIPTS/'export-origin.json',{'run_id':request['run_id'],'source_commit':request['source_commit'],'previous_verdict':verdict,'export':export})
print(json.dumps(export),flush=True)

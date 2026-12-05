"""Compile the worker's research modules in dependency order within the pinned Lake environment."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def check(worker, results):
    sources = sorted([*worker.joinpath('mo-511399').rglob('*.lean'), *worker.joinpath('runs/mo511399').rglob('*.lean')])
    sources = [s for s in sources if 'proofs' not in s.relative_to(worker).parts]
    if not sources:
        raise RuntimeError('The checkout contains no research modules')
    by_name = {}
    for source in sources:
        by_name.setdefault(source.stem, []).append(source)
    dependencies = {}
    signatures = {}
    resolving = set()

    def packet(source):
        parts = source.relative_to(worker).parts
        return parts[:3] if parts[0] == 'runs' else parts[:1]

    def resolve(source):
        if source in signatures:
            return signatures[source]
        if source in resolving:
            raise ValueError(f'Circular local import at {source}')
        resolving.add(source)
        data = source.read_bytes()
        digest = hashlib.sha256(data)
        imports = re.findall(r'^\s*(?:(?:public|private|meta|all)\s+)*import\s+([\w.]+)', data.decode(), re.MULTILINE)
        dependencies[source] = []
        for name in imports:
            if name not in by_name:
                continue
            matches = by_name[name]
            siblings = [p for p in matches if p.parent == source.parent]
            in_packet = [p for p in matches if packet(p) == packet(source)]
            choices = siblings or in_packet or matches
            fingerprints = {resolve(p) for p in choices}
            if len(fingerprints) != 1:
                raise ValueError(f'Ambiguous local import {name} in {source}: {choices}')
            dependency = choices[0]
            dependencies[source].append(dependency)
            digest.update(b'\0' + name.encode() + b'\0' + signatures[dependency])
        signatures[source] = digest.digest()
        resolving.remove(source)
        return signatures[source]

    for source in sources:
        resolve(source)
    compiled = set()
    visiting = set()
    receipt = []
    results.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='w122-lean-') as temp:
        scratch = Path(temp)
        def build(source):
            if source in compiled: return
            if source in visiting: raise ValueError(f'Circular local import at {source}')
            visiting.add(source)
            for dep in dependencies[source]: build(dep)
            relative = source.relative_to(worker)
            build_dir = scratch / relative.parent
            build_dir.mkdir(parents=True,exist_ok=True)
            artifact = build_dir/(source.stem+'.olean')
            lookup = dict.fromkeys(dependencies[source])
            frontier = list(lookup)
            for dependency in frontier:
                for child in dependencies[dependency]:
                    if child not in lookup:
                        lookup[child] = None
                        frontier.append(child)
            dep_dirs = [str(scratch / dep.relative_to(worker).parent) for dep in lookup]
            search = list(dict.fromkeys([*dep_dirs,os.environ.get('LEAN_PATH','')]))
            command=['lean','-R',str(source.parent),'-o',str(artifact),str(source)]
            run=subprocess.run(command,env={**os.environ,'LEAN_PATH':os.pathsep.join(search)},capture_output=True,text=True,timeout=1200)
            record={'path':str(relative),'sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'exit':run.returncode,'output':run.stdout+run.stderr}
            print(str(relative),record['exit'],record['output'],flush=True)
            receipt.append(record)
            (results/'helpers.json').write_text(json.dumps(receipt,indent=2)+'\n')
            if run.returncode:raise SystemExit(run.returncode)
            compiled.add(source);visiting.remove(source)
        for source in sources:build(source)

if __name__=='__main__':check(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())

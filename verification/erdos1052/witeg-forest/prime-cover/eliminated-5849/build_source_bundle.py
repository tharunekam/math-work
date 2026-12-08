"""Package the complete transitive source closure of the chosen Lean module.

Pass source lookup directories in Lean's search order. This deliberately stores
raw source bytes only; the replay constructs every olean from zero.
"""
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import tarfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target')
    parser.add_argument('output', type=Path)
    parser.add_argument('source_dirs', nargs='+', type=Path)
    parser.add_argument('--scope', default='Genuine 5849 search-root exclusion at the registered multiplier exponents. The public Lean theorem is stated for Realized root states; transferring a registered natural-number example to Realized is separate.')
    parser.add_argument('--audit', action='append', help='Fully qualified theorem to audit after the independent kernel replay.')
    args = parser.parse_args()
    ordered, visited, stack = [], set(), set()
    entries = {}
    def visit(module):
        if module in visited: return
        if module in stack: raise ValueError('cyclic dependency: '+module)
        stack.add(module)
        candidates = [p/(module+'.lean') for p in args.source_dirs if (p/(module+'.lean')).is_file()]
        path = next((p for p in candidates if p.with_suffix('.olean').is_file()), None)
        if path is None: path = next(iter(candidates), None)
        if path is None: raise ValueError('missing module '+module)
        source = path.read_bytes()
        imports = re.findall(rb'^(?:public\s+)?import\s+([a-zA-Z0-9_.]+)', source, re.M)
        dependencies = [d.decode('ascii') for d in imports if d.split(b'.')[0] not in (b'Init',b'Lean',b'Std',b'Lake')]
        for dep in dependencies: visit(dep)
        ordered.append(dict(module=module, sha256=hashlib.sha256(source).hexdigest(), dependencies=dependencies))
        entries[module+'.lean'] = source
        stack.remove(module); visited.add(module)
    visit(args.target)
    manifest = dict(target=args.target, lean_version='4.33.1', lean_commit='819816b2e0a3bf405af45ae5c7af2491d8f5bee6',
                    scope=args.scope, modules=ordered)
    if args.audit: manifest['audit_declarations'] = args.audit
    entries['manifest.json'] = (json.dumps(manifest,indent=2)+'\n').encode()
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open('wb') as raw, gzip.GzipFile(fileobj=raw, mode='wb', filename='', mtime=0) as gz, tarfile.open(fileobj=gz, mode='w|', format=tarfile.USTAR_FORMAT) as tf:
        for name, data in sorted(entries.items()):
            info=tarfile.TarInfo(name); info.mtime=0; info.mode=0o644; info.size=len(data)
            tf.addfile(info, io.BytesIO(data))
    print(len(ordered),sum(len(v) for k,v in entries.items() if k.endswith('.lean')),args.output.stat().st_size,hashlib.sha256(args.output.read_bytes()).hexdigest())

if __name__=='__main__':main()

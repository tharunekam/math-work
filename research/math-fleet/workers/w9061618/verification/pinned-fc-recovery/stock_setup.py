"""Describe paths to unchanged pinned artifacts for Lean's --setup. No import overrides."""
import argparse
import json
import re
from collections import deque, Counter
from functools import cache
from pathlib import Path

stock = Path('/workspace/scratch/6283deca97d0/stock-toolchain')
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--source', required=True, type=Path)
parser.add_argument('--name', required=True)
parser.add_argument('--output', required=True, type=Path)
parser.add_argument('--package')
parser.add_argument('--source-root', type=Path, action='append', default=[])
parser.add_argument('--artifact-root', type=Path, action='append', default=[])
args = parser.parse_args()
packages = sorted((stock/'formal/.lake/packages').iterdir())
source_roots = args.source_root + [stock/'formal', *packages, stock/'lean4/src']
artifact_roots = args.artifact_root + [stock/'formal/.lake/build/lib/lean', *[p/'.lake/build/lib/lean' for p in packages], stock/'official/lib/lean']

def strip_comments(line, depth):
    out = []
    i = 0
    while i < len(line):
        if line.startswith('/-',i): depth += 1; i += 2
        elif depth and line.startswith('-/', i): depth -= 1; i += 2
        elif not depth and line.startswith('--', i): break
        else:
            if not depth: out.append(line[i])
            i += 1
    return ''.join(out).strip(), depth

@cache
def read_header(path):
    is_module = False
    prelude = False
    imports = []
    depth = 0
    with path.open() as source:
        for raw in source:
            line, depth = strip_comments(raw, depth)
            if not line: continue
            if line == 'module': is_module = True; continue
            if line == 'prelude': prelude = True; continue
            words = line.split()
            if 'import' not in words[:4]: break
            idx = words.index('import')
            rest = words[idx+1:]
            if not rest: break
            all_imp = rest[0] == 'all'
            name = rest[1] if all_imp else rest[0]
            imports.append((name, 'public' in words[:idx] or not is_module, all_imp, 'meta' in words[:idx]))
    if not prelude: imports.insert(0, ('Init',True,False,False))
    return is_module, imports

def resolve(name, roots, suffix):
    rel = Path(*name.split('.')).with_suffix(suffix)
    return next((r/rel for r in roots if (r/rel).is_file()),None)

# The root has access to its own private declarations. All imports of a legacy
# root use the full artifact, as in Lake.Build.Module.fetchTransImportArts.
modern, first = read_header(args.source)
q = deque((n, not modern or a, m) for n,e,a,m in first)
visited = {}
arts = {}
unknown = set()
while q:
    name, full, meta = q.popleft()
    old = visited.get(name)
    if old and (not full or old[0]) and (not meta or old[1]): continue
    if old: full, meta = full or old[0], meta or old[1]
    visited[name] = (full,meta)
    src = resolve(name,source_roots,'.lean')
    if src:
        _, deps = read_header(src)
        for child,pub,all_imp,meta_imp in deps:
            reachable = full or pub
            need_meta = meta or (reachable and meta_imp)
            if reachable or need_meta:
                q.append((child,not modern or (full and all_imp),need_meta))
    else: unknown.add(name)
    obj = resolve(name,artifact_roots,'.olean')
    if not obj: continue
    priv = obj.with_suffix('.olean.private'); srv = obj.with_suffix('.olean.server')
    sig = obj.with_suffix('.ir.sig'); ir = obj.with_suffix('.ir')
    ol = [str(obj)]
    if srv.is_file(): ol.append(str(srv))
    if full and priv.is_file() and srv.is_file(): ol.append(str(priv))
    ri = [str(sig), str(ir)] if sig.is_file() and ir.is_file() else ([str(sig)] if sig.is_file() else [])
    arts[name] = [ol,ri]
setup = dict(name=args.name, isModule=modern, plugins=[], dynlibs=[], options={}, importArts=arts)
if args.package: setup['package'] = args.package
args.output.parent.mkdir(parents=True,exist_ok=True)
args.output.write_text(json.dumps(setup,separators=(',',':'))+'\n')
print(json.dumps(dict(module=args.name,modern=modern,artifacts=len(arts),full=sum(len(z[0])==3 for z in arts.values()),unresolved_headers=sorted(unknown),source_imports=[z[0] for z in first],setup_bytes=args.output.stat().st_size)))

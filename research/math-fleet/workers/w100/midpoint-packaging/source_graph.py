"""Conservative source-level reachability for the Jones proof pending kernel replay."""
import argparse
import gzip
import hashlib
import collections
from dataclasses import dataclass, field
import importlib.util
from pathlib import Path
import re
import json
import flatten as flat
COMMAND = re.compile('^(?:namespace\\b|end\\b|(?:noncomputable )?section\\b|open\\b|variable\\b|universe\\b|omit\\b|include\\b|set_option\\b|attribute\\b|local\\b|(?:@\\[[^\\]]*\\]\\s*)*(?:(?:private|public|protected|noncomputable)\\s+)*(?:def|theorem|lemma|structure|class|instance|inductive|abbrev|opaque)\\b)')
DECL = re.compile("^(?:@\\[[^\\]]*\\]\\s*)*(?:(?:private|public|protected|noncomputable)\\s+)*(def|theorem|lemma|structure|class|instance|inductive|abbrev|opaque)\\s+([\\w.\\'!?]+)")
TOKEN = re.compile("(?<![\\w\\'])\\.?[^\\W\\d][\\w\\'!?]*(?:\\.[^\\W\\d][\\w\\'!?]*)*")
STRUCTURAL = {'structure', 'class', 'instance', 'inductive'}
IMPLICIT = {'continuous_approxDisplacementScaled', 'continuous_approxVelocityScaled', 'continuous_K_family', 'continuous_approxResidualTail'}

@dataclass
class Node:
    unit: str
    name: str
    short: str
    kind: str
    namespace: str
    start: int
    end: int
    text: str
    private: bool
    implicit: bool
    opens: tuple = ()
    deps: set = field(default_factory=set)

def command_nodes(unit, text):
    lines = text.splitlines(keepends=True)
    starts = [i for i, line in enumerate(lines) if COMMAND.match(line)]
    starts.append(len(lines))
    scope = []
    open_scope = [[]]
    nodes = []
    for k, start in enumerate(starts[:-1]):
        line = lines[start].strip()
        if line.startswith('namespace '):
            scope.append(line.split(maxsplit=1)[1])
            open_scope.append([])
            continue
        if line.startswith(('section', 'noncomputable section')):
            scope.append('')
            open_scope.append([])
            continue
        if line == 'end' or line.startswith('end '):
            if scope:
                scope.pop()
                open_scope.pop()
            continue
        # Namespace and local open directives affect bare-name resolution.
        if line.startswith('open ') and (not line.startswith('open scoped ')):
            for opened in line[5:].partition('(')[0].split():
                if re.fullmatch('[\\w.]+', opened):
                    open_scope[-1].append(opened)
            continue
        match = DECL.match(line)
        if not match:
            if line.startswith(('variable ', 'instance ', 'example ')):
                kind, short = ('scope', 'scope_at_' + str(start))
            else:
                continue
        else:
            kind, short = match.groups()
        ns = '.'.join(filter(None, scope))
        name = '.'.join(filter(None, [ns, short]))
        first = start
        while first > 0:
            prev = lines[first - 1].strip()
            if prev.endswith(' in') and prev.startswith(('set_option ', 'omit ', 'include ', 'open ')):
                first -= 1
            else:
                break
        end = starts[k + 1]
        body = ''.join(lines[start:end])
        implicit = kind == 'scope' or kind in STRUCTURAL or '@[simp]' in line or ('@[local simp]' in line) or (short in IMPLICIT)
        nodes.append(Node(unit, name, short.split('.')[-1], kind, ns, first, end, body, 'private ' in line[:match.end()] if match else False, implicit, tuple((x for level in open_scope for x in level))))
    return (lines, nodes)

def work(source, packet, out, mode, exact_kernel=None):
    out.mkdir(parents=True, exist_ok=True)
    unit_order = []
    imports = {}
    texts = {}

    def read(u):
        if u in imports:
            return
        path = source / (u.replace('.', '/') + '.lean') if u.startswith('EuclideanMidpointRigidity.') else packet / (u + '.lean')
        raw = path.read_text()
        deps = [v for v in flat.IMPORT.findall(raw) if v.startswith('EuclideanMidpointRigidity.') or (packet / (v + '.lean')).is_file()]
        imports[u] = set()
        for v in deps:
            read(v)
            imports[u].add(v)
            imports[u].update(imports[v])
        unit_order.append(u)
        texts[u] = flat.module_text(u, raw)
    read('JonesConclusion')
    nodes = {}
    units = {}
    textlines = {}
    by_short = collections.defaultdict(list)
    by_fq = collections.defaultdict(list)
    for u in unit_order:
        lines, ns = command_nodes(u, texts[u])
        units[u] = []
        textlines[u] = lines
        for node in ns:
            key = u + ':' + node.name
            if key in nodes:
                raise ValueError(('duplicate source identifier', key))
            nodes[key] = node
            units[u].append(key)
            by_short[node.short].append(key)
            by_fq[node.name].append(key)
    # Resolve ordinary identifiers in their lexical namespaces. For field calls,
    # broad mode retains every compatible spelling in the transitive import cone.
    for key, node in nodes.items():
        reachable_units = imports[node.unit] | {node.unit}
        ns = node.namespace.split('.') if node.namespace else []
        parents = ['.'.join(ns[:i]) for i in range(len(ns), -1, -1)]
        scopes = parents + [prefix + '.' + opened if prefix else opened for opened in node.opens for prefix in parents]

        def visible(k):
            other = nodes[k]
            return k != key and other.unit in reachable_units and (not other.private or other.unit == node.unit) and (other.unit != node.unit or other.start <= node.start)

        def named(token):
            result = []
            for scope_name in scopes:
                fq = scope_name + '.' + token if scope_name else token
                result.extend((k for k in by_fq.get(fq, []) if visible(k)))
            return result
        for tok in set(TOKEN.findall(node.text)):
            raw = tok.lstrip('.')
            parts = raw.split('.')
            if not tok.startswith('.'):
                for i in range(1, len(parts) + 1):
                    if parts[i - 1] in by_short:
                        node.deps.update(named('.'.join(parts[:i])))
            if tok.startswith('.') or len(parts) > 1:
                for j, part in enumerate(parts):
                    if (j or tok.startswith('.')) and part in by_short:
                        literal = named('.'.join(parts[:j + 1])) if not tok.startswith('.') else []
                        possible = [k for k in by_short[part] if visible(k)]
                        if literal:
                            node.deps.update(literal)
                        elif mode == 'broad' or (mode == 'unique' and len(possible) == 1):
                            node.deps.update(possible)
    rootkey = 'JonesConclusion:MidpointCatalogBridge.exact_rigidity'
    assert rootkey in nodes
    # Preserve implicit proof mechanisms and all declarations they reference
    # whenever a module becomes relevant to the closing theorem.
    native_names = set()
    native_stems = set()
    if exact_kernel is not None:
        raw = gzip.decompress(Path(exact_kernel).read_bytes())
        if hashlib.sha256(raw).hexdigest() != '5b5f3e5e53f0bd55bedb33c5e6c5aaf7080a16990309da8f88071a39ef082e0a':
            raise ValueError('Unexpected exact native kernel dependency graph')
        native_rows = [json.loads(line) for line in raw.splitlines()]
        native_names = {row['name'] for row in native_rows}
        native_stems = {(row['module'], row['name'].rsplit('.', 1)[-1]) for row in native_rows}
        if len(native_names) != 4593:
            raise ValueError('Incomplete native kernel dependency graph')
    native_keys = {key for key, node in nodes.items() if node.name in native_names or (node.unit, node.short) in native_stems}
    keep = native_keys | {rootkey}
    active_units = set()
    todo = list(keep)
    while todo:
        k = todo.pop()
        unit = nodes[k].unit
        deps = set(nodes[k].deps)
        if unit not in active_units:
            active_units.add(unit)
            deps.update((j for j in units[unit] if nodes[j].implicit))
        for dep in deps:
            if dep not in keep:
                keep.add(dep)
                todo.append(dep)
    newtext = {}
    removed = []
    for u in unit_order:
        lines = textlines[u][:]
        for k in units[u]:
            if k not in keep:
                n = nodes[k]
                for i in range(n.start, n.end):
                    lines[i] = ''
                removed.append({'module': u, 'name': n.name, 'kind': n.kind, 'bytes': len(n.text.encode())})
        newtext[u] = ''.join(lines) if u in active_units else ''
    full, _ = flat.flatten(source, packet, 'JonesConclusion')
    marker = '\n-/\n\n'
    intro = full[:full.index(marker) + len(marker)]
    joined = '\n\n'.join((newtext[u] for u in unit_order)).replace('theorem MidpointCatalogBridge.exact_rigidity :', 'theorem OMA.solution :')
    artifact = out / 'arxiv-2609.07551.lean'
    artifact.write_text(intro + joined + '\n')
    record = {'total_declarations': len(nodes), 'retained': len(keep), 'removed': len(removed), 'unpruned_bytes': len(full.encode()), 'candidate_bytes': artifact.stat().st_size, 'mode': mode, 'active_modules': len(active_units), 'forced_implicit_count': sum((n.implicit for n in nodes.values())), 'unique_source_names': sum((len(ks) == 1 for ks in by_short.values())), 'removed_declarations': removed}
    removed_names = {row['name'] for row in removed}
    removed_stems = {(r['module'], r['name'].rsplit('.',1)[-1]) for r in removed}
    if removed_names & native_names or removed_stems & native_stems:
        raise ValueError('An exact native kernel dependency would be removed')
    record['native_root_declarations_kept'] = len(native_keys)
    record['native_root_declarations_removed'] = len(removed_names & native_names)
    (out / 'source-reachability.json').write_text(json.dumps(record, indent=2) + '\n')
    (out / 'source-graph.json').write_text(json.dumps({k: sorted(v.deps) for k, v in nodes.items()}, ensure_ascii=False) + '\n')
    print({k: v for k, v in record.items() if k != 'removed_declarations'})
if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source', type=Path)
    ap.add_argument('packet', type=Path)
    ap.add_argument('out', type=Path)
    ap.add_argument('mode', choices=['broad', 'unique', 'named'])
    ap.add_argument('--exact-kernel', type=Path)
    a = ap.parse_args()
    work(a.source, a.packet, a.out, a.mode, a.exact_kernel)

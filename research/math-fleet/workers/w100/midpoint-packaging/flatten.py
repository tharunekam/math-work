"""Prepare an ordinary Lean proof source from a pinned, optionally pruned source tree.

This development utility does not certify the result. A successful kernel check
and the unmodified site's check are required before using the result for filing.
"""
from pathlib import Path
import argparse
import re
IMPORT = re.compile('^\\s*(?:(?:public|private|meta|all)\\s+)*import\\s+([\\w.]+)', re.M)
ALIAS = re.compile('^local notation "([^"]+)"\\s*=>\\s*(.*)\\s*$')
OPTION = re.compile('^set_option ([\\w.]+) (\\S+?)( in)?$')
ALLOW_OPTIONS = {'maxHeartbeats', 'maxRecDepth', 'synthInstance.maxHeartbeats', 'synthInstance.maxSize'}
DECL = re.compile('^(?:@\\[[^\\]]+\\]\\s*)*(?:(?:private|public|noncomputable|protected)\\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\\b')

def strip_comments(s):
    parts = []
    i = 0
    depth = 0
    while i < len(s):
        if s.startswith('/-', i):
            depth += 1
            i += 2
            parts.append(' ')
        elif depth and s.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            if s[i] == '\n':
                parts.append('\n')
            i += 1
        elif s.startswith('--', i):
            end = s.find('\n', i)
            i = len(s) if end < 0 else end
        elif s[i] == '"':
            end = i + 1
            while end < len(s):
                if s[end] == '\\':
                    end += 2
                    continue
                if s[end] == '"':
                    end += 1
                    break
                end += 1
            parts.append(s[i:end])
            i = end
        else:
            parts.append(s[i])
            i += 1
    if depth:
        raise ValueError('Unterminated Lean comment')
    return ''.join(parts)

def expand(s, aliases):
    return re.sub('«[^»]*»|"(?:[^"\\\\]|\\\\.)*"|(?<![.\\w])[^\\W\\d][\\w\\\'!?]*', lambda m: aliases.get(m[0], m[0]), s)

def module_text(module, source):
    source = strip_comments(source)
    # Expand the two pinned, proof-only shortcuts into their ordinary Lean tactics.
    if module.endswith('.FirstTiltSeparation'):
        macro = re.search('local macro "compute_tilt_jet" : tactic => `\\(tactic\\|\\n\\s*\\((.+?)\\)\\)\\n', source, re.S)
        if macro:
            tactic = ' '.join(macro[1].split())
            source = source[:macro.start()] + source[macro.end():]
            source = source.replace('by compute_tilt_jet', 'by ' + tactic)
    if module.endswith('.SpectralIntervals'):
        macro = re.search('local macro "verify_interval" h:term : tactic => `\\(tactic\\|\\n\\s*\\((.+?)\\)\\)\\n', source, re.S)
        if macro:
            body = macro[1].splitlines()
            tactic = '\n'.join(('  ' + line.strip() for line in body))
            source = source[:macro.start()] + source[macro.end():]
            source = re.sub('by verify_interval (\\w+)', lambda m: 'by\n' + tactic.replace('$h', m[1]), source)
    source = source.replace('opaque forceIndexEnumeration', 'def forceIndexEnumeration')
    source = source.replace('attribute [instance] AnalyticLineFamily.group AnalyticLineFamily.space', 'instance catalog_parameter_group {W : Set Y} {f : Y → ℝ → V} (L : AnalyticLineFamily W f) :\n    NormedAddCommGroup L.Parameter := L.group\ninstance catalog_parameter_space {W : Set Y} {f : Y → ℝ → V} (L : AnalyticLineFamily W f) :\n    NormedSpace ℝ L.Parameter := L.space')
    # Each formerly separate module needs its own lexical scope in the combined file.
    result = ['section']
    stack = [({}, {})]
    for line in source.splitlines():
        stripped = line.strip()
        if not stripped:
            if result[-1]:
                result.append('')
            continue
        # An indented 'module' is an algebra tactic and must be preserved.
        if line == 'module' or IMPORT.fullmatch(line) or stripped in ('public section', '@[expose] public section'):
            continue
        if stripped.startswith('attribute [local irreducible]'):
            continue
        if stripped.startswith('@[fun_prop] '):
            line = line.replace('@[fun_prop] ', '', 1)
            stripped = line.strip()
        alias = ALIAS.fullmatch(stripped)
        if alias:
            stack[-1][0][alias[1]] = '(' + expand(alias[2], stack[-1][0]) + ')'
            continue
        option = OPTION.fullmatch(stripped)
        if option:
            if option[1] in ALLOW_OPTIONS and option[2].isdigit():
                if option[3]:
                    result.append(line)
                else:
                    stack[-1][1][option[1]] = option[2]
            continue
        if line == stripped and re.fullmatch('(?:(?:noncomputable )?section|namespace)(?: [\\w.]+)?', stripped):
            result.append(expand(line, stack[-1][0]))
            stack.append((dict(stack[-1][0]), dict(stack[-1][1])))
            continue
        if line == stripped and re.fullmatch('end(?: [\\w.]+)?', stripped):
            if len(stack) <= 1:
                raise ValueError((module, stripped))
            stack.pop()
            result.append(line)
            continue
        if DECL.match(stripped) and line == line.lstrip():
            result.extend(('set_option ' + n + ' ' + v + ' in' for n, v in stack[-1][1].items()))
        result.append(expand(line, stack[-1][0]))
    result.extend(('end' for _ in stack))
    return '\n'.join(result)

def flatten(root, packet, goal):
    modules = {}
    visiting = set()

    def visit(m):
        if m in modules:
            return
        if m in visiting:
            raise ValueError(m)
        visiting.add(m)
        if m.startswith('EuclideanMidpointRigidity.'):
            p = root / (m.replace('.', '/') + '.lean')
        else:
            p = packet / (m + '.lean')
        src = p.read_text()
        for c in IMPORT.findall(src):
            if c.startswith('EuclideanMidpointRigidity.') or (packet / (c + '.lean')).is_file():
                visit(c)
        modules[m] = module_text(m, src)
        visiting.remove(m)
    visit(goal)
    block = '\n\n'.join(modules.values()).replace('theorem MidpointCatalogBridge.exact_rigidity :', 'theorem OMA.solution :')
    return ('import OMAStatements.S_arxiv_2609_07551\nimport Mathlib\n\n/-\nJD Jones proved Euclidean midpoint rigidity. Source commit 4929a3c843e8b8c2905581575d9d5644694e0c79.\nThe catalog tensor/closed-endpoint interface was added in the W100 research branch.\n' + (packet / 'Jones-LICENSE.txt').read_text() + '-/\n\n' + block + '\n', len(modules))
if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('root', type=Path)
    ap.add_argument('packet', type=Path)
    ap.add_argument('goal')
    ap.add_argument('destination', type=Path)
    a = ap.parse_args()
    data, n = flatten(a.root, a.packet, a.goal)
    a.destination.write_text(data)
    print(n, 'modules;', len(data.encode()), 'bytes')

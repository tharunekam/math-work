"""Assemble the matching-two proof from certified finite arithmetic and orbit lemmas."""
import argparse
from pathlib import Path
import re

PARENT = 'OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H2_R1'
IMPORT = re.compile(r'^(?:public )?import (.+)$', re.M)
DECL = re.compile(r'^(?:(?:private|noncomputable|protected) )*(?:def|theorem|lemma|abbrev|structure|instance|inductive)\b')
OPTION = re.compile(r'set_option ([\w.]+) (\d+)')


def module_body(text):
    result = []
    options = {}
    for line in text.splitlines():
        if line.startswith(('import ', 'public import ', '#print ', '#check ', '#eval ')):
            continue
        if line in ('module','@[expose] public section'):
            continue
        opt = OPTION.fullmatch(line)
        if opt:
            options[opt[1]] = opt[2]
            continue
        if DECL.match(line) and options:
            before = len(result)
            if before and result[-1].rstrip().endswith('-/'):
                first = before-1
                while first >= 0 and '/-' not in result[first]:
                    first -= 1
                if first >= 0 and result[first].lstrip().startswith('/--'):
                    before = first
            result[before:before] = [f'set_option {k} {v} in' for k,v in options.items()]
        result.append(line)
    return '\n'.join(result).replace('/-!', '/-').strip()


def build(bundle, output):
    root = bundle.parent
    parts = [bundle/'parts', root/'low-src', root/'matching-two'/'lean']
    texts = {}
    for folder in reversed(parts):
        for p in folder.glob('*.lean'):
            texts[p.stem] = p.read_text()
    # Only the general hereditary-induction lemma and the row membership definition are used.
    tables = texts['TableCompletion']
    texts['TableCompletion'] = tables[:tables.index('/-- The witnesses')].replace('import RegisteredColoring','import OrbitInduction') + '\nend EFL11.CodeBridge\n'
    old = texts['IntersectCompletion']
    texts['IntersectCompletion'] = 'import TableCompletion\nnamespace EFL11.Intersecting\nopen E19Enum EFL11.Cyclic EFL11.CodeBridge EFL11.PaletteCheck\n' + old[old.index('private theorem relabel_identity'):old.index('def inTable')] + '\nend EFL11.Intersecting\n'
    # The stock checker uses its default recursion budget and elaborates the
    # flattened numeral identities directly. Preserve each needed fact explicitly.
    for name in ('private theorem member_bit', 'theorem disjoint_of_apart'):
        texts['M2Semantics'] = texts['M2Semantics'].replace(name, 'set_option maxRecDepth 200000 in\nset_option maxHeartbeats 3000000 in\n'+name)
    for width, word, mask in [(11,'base',2047),(121,'edge',2**121-1)]:
        source = f'have eqn := E19Limb.expand_get {width} {word} i (List.mem_range.mp hi)\n  simpa only [eqn]'
        target = f'have eqn := E19Limb.expand_get {width} {word} i (List.mem_range.mp hi)\n  have maskEq : (2:Nat)^{width} - 1 = {mask} := by decide +kernel\n  simpa only [eqn,maskEq]'
        assert source in texts['E19LimbBridge']
        texts['E19LimbBridge'] = texts['E19LimbBridge'].replace(source,target)
    texts['M2PaletteCompact'] = (bundle/'M2PaletteCompact.lean').read_text()
    geo = root/'matching-two'/'movable'
    texts['GeoNumerical'] = 'import M2Core\n' + (geo/'GeoNumerical.lean.inc').read_text()
    texts['RankedNumerical'] = 'import M2PaletteCompact\nimport GeoNumerical\n' + (root/'matching-two-direct'/'ranked'/'RankedDirectWithStates.inc').read_text()
    texts['GeoConditional'] = 'import M2Semantics\nimport GeoNumerical\nimport M2PaletteCompact\n' + IMPORT.sub('',(geo/'GeoConditional.lean').read_text())
    texts['Solution'] = 'import GeoConditional\nimport RankedNumerical\nimport '+PARENT+'\n' + IMPORT.sub('',(geo/'GeoH2Adapter.lean').read_text())
    order, done, imports = [], set(), set()
    def visit(mod):
        if mod in done: return
        done.add(mod)
        for dep in IMPORT.findall(texts[mod]):
            for name in dep.split('--')[0].split():
                if name in texts: visit(name)
                elif name in ('Init','Mathlib') or name.startswith(('OMAReductions.','Mathlib.')): imports.add(name)
                else: raise ValueError(f'Unresolved dependency {name} of {mod}')
        order.append(mod)
    visit('Solution')
    prefix = ['import '+PARENT]+['import '+m for m in sorted(imports) if m.startswith('Mathlib')]
    result = prefix + ['', '/-!', '# Eleven-coloring linear families whose triples have matching number at most two',
    '', 'An orbit induction uses the 1,624 representatives of partial Steiner triple systems',
    'on eleven vertices with no three mutually disjoint blocks. A triangle may be',
    'adjoined exactly when it respects linearity and creates no disjoint triple of blocks.',
    'The finite witnesses give an explicit vertex permutation for each of the 19,501',
    'admissible extensions. Each representative admits a cyclic coloring of the uncovered',
    'pairs and compatible colors for its triple blocks.', '-/']
    for mod in order:
        result += ['','/- '+mod+' -/','section',module_body(texts[mod]),'end']
    output.write_text('\n'.join(result)+'\n')
    print(len(order), 'modules;', output.stat().st_size, 'bytes')
    print(', '.join(order))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sources',type=Path)
    p.add_argument('output',type=Path)
    a=p.parse_args()
    build(a.sources,a.output)

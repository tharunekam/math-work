"""Split geometric facts from numeric root checking, with an explicit exact discharge.

The generated class has one field per concrete normalized group used by this
root. Its sole generated inhabitant is built from the corresponding checked
global pages. This lets arithmetic and geometry compile independently.
"""
import argparse
from pathlib import Path
import re
from emit_projection_cells import conjunction,emit_group,read_groups
from emit_bulk_projected import group_pages


def explicit_first(rows, slots, groups):
    """Erase proof-only slot indices before computing the concrete first-profile test."""
    result = []
    for line in rows.splitlines():
        decl = re.match(r'@\[expose\] def (row\d+) : List .* := \[(.*)\]', line)
        if decl:
            row, values = decl.groups()
            references = [int(v) for v in re.findall(r'ref(\d+)', values)]
        if line.startswith('theorem singles') or line.startswith('theorem pairs'):
            pair = re.match(r'theorem pairs(\d+)_(\d+)', line)
            x, c = map(int, pair.groups()) if pair else (0, 0)
            result.append(f'theorem elig_{row} : {row}.all (ready {x} {c}) = true := by')
            terms = []
            for j in references:
                g, k, order, palette = slots[j]
                _, stage, code, first, shade = groups[g][0]
                key = f'(⟨{k},{str(stage).lower()},{code},{first},{shade}⟩ : Key)'
                result.extend([f'  have h{j} : ready {x} {c} ref{j} = true := by',
                               '    apply decide_eq_true',
                               f'    change ProjectionPrefix.First {key} (decoded {k} {order} {palette}) {x} {c}',
                               '    unfold ProjectionPrefix.First; decide'])
                terms.append(f'h{j}')
            result.append('  exact ' + conjunction(terms))
        if 'apply pairRow ' in line or 'apply single ' in line:
            line = line.replace('(by decide) profiles', f'elig_{row} profiles')
        result.append(line)
    return '\n'.join(result) + '\n'


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('root',type=int);p.add_argument('input',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--shared-pages',action='store_true',help='reuse common canonical group data across all numerical roots')
    args=p.parse_args();r=args.root;stem=f'ProjectionR{r}'
    dest=args.output;dest.mkdir(parents=True,exist_ok=True)
    src=args.input
    groups=read_groups(Path(__file__).with_name('canonical-projection-cells.tsv.xz'))
    homes=group_pages(groups)
    names=[x for x in (src/(stem+'.order')).read_text().splitlines()]
    used=sorted({int(x) for m in names for x in re.findall(r'⟨g(\d+),decoded',(src/(m+'.lean')).read_text())})
    if not used:raise ValueError('root has no geometric slots')
    mod=f'ProjectionLight{r}'
    lns=f'Erdos132.Coverage.ProjectionLight.R{r}'
    rootns=f'Erdos132.Coverage.ProjectionRoot.R{r}'
    lines=['module','public import ProjectionGroup','public section',f'namespace {lns}',
           'open Erdos132.Coverage.ProjectionCell Erdos132.Coverage.ProjectionGroup',
           'set_option maxRecDepth 16384','set_option exponentiation.threshold 4096']
    if args.shared_pages:
        dependencies = [f'public import ProjectionDataPage{p}' for p in sorted({homes[g] for g in used})]
        lines[1:1] = dependencies
        for g in used:
            lines.append(f'abbrev g{g} := Erdos132.Coverage.ProjectionData.P{homes[g]}.g{g}')
    else:
        for g in used:
            lines.extend(s for s in emit_group(*groups[g],g) if s.startswith('@[expose] def'))
    lines+=['class Cert : Prop where']+[f'  good{g} : good g{g}=true' for g in used]+[f'end {lns}']
    (dest/(mod+'.lean')).write_text('\n'.join(lines)+'\n')
    slots = {}
    for name in names:
        body=(src/(name+'.lean')).read_text()
        body=body.replace('module\n',f'module\npublic import {mod}\n',1)
        body=re.sub(r'^public import ProjectionPage\d+\n','',body,flags=re.M)
        body=re.sub(r'^open Erdos132.Coverage.ProjectionPages.P\d+\n','',body,flags=re.M)
        if name!=stem+'Data':
            body=body.replace(f'namespace {rootns}\n',f'namespace {rootns}\nopen {lns}\nvariable [hc : Cert]\ninclude hc\n')
        body=re.sub(r'rfl,good(\d+),by ',r'rfl,hc.good\1,by ',body)
        if 'Masks' in name:
            for i,g,k,o,pal in re.findall(r'def ref(\d+).*?⟨g(\d+),decoded (\d+) (\d+) (\d+),', body, flags=re.S):
                slots[int(i)] = (int(g), k, o, pal)
        if 'Rows' in name:
            body = explicit_first(body, slots, groups)
        (dest/(name+'.lean')).write_text(body)
    parent_match = re.search(r'Slot (?:true|false) (\d+)', '\n'.join((dest/(m+'.lean')).read_text() for m in names if 'Masks' in m))
    if parent_match is None:
        raise ValueError('missing concrete six-site parent')
    parent = parent_match.group(1)
    num = f'ProjectionNumeric{r}'
    nns = f'Erdos132.Coverage.ProjectionNumeric.R{r}'
    numerical = ['module', f'public import {stem}Data', f'import {stem}', 'public section', f'namespace {nns}',
            f'open {lns}', 'open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell Erdos132.Coverage.TriangleJoin',
            'variable [hc : Cert]', 'include hc',
            f'theorem singles (y : Profile) : y∈{rootns}.profiles ∨ Forbidden (graph (extensions false {parent} 0 y.val 0)) :=',
            f'  {rootns}.singles y',
            f'theorem pairs (x y : Profile) (c : Fin 4) (hx : x∈{rootns}.profiles) (hy : y∈{rootns}.profiles) :',
            f'    ⟨y,c⟩∈{rootns}.adjacency x ∨ Forbidden (graph (extensions true {parent} x.val y.val c)) :=',
            f'  {rootns}.pairs x y c hx hy', f'end {nns}', f'#print axioms {nns}.singles', f'#print axioms {nns}.pairs']
    (dest/(num+'.lean')).write_text('\n'.join(numerical)+'\n')
    full=f'ProjectionLightDischarge{r}'
    lines=['module',f'public import {num}']+[f'public import ProjectionPage{p}' for p in sorted({homes[g] for g in used})]
    lines += ['public section',f'namespace {lns}',f'theorem verified : Cert :=',
              '  ⟨'+', '.join(f'Erdos132.Coverage.ProjectionPages.P{homes[g]}.good{g}' for g in used)+'⟩',
              f'end {lns}',f'#print axioms {lns}.verified']
    (dest/(full+'.lean')).write_text('\n'.join(lines)+'\n')
    (dest/(stem+'.order')).write_text('\n'.join([mod]+names+[num])+'\n')
    canonical = src / f'ProjectionComplete{r}.lean'
    if canonical.is_file():
        bound = canonical.read_text().replace(f'import {stem}', f'import {full}')
        bound = bound.replace(f'Erdos132.Coverage.ProjectionComplete.R{r}',f'Erdos132.Coverage.ProjectionAudited{r}')
        bound = bound.replace(f'ProjectionRoot.R{r}.singles',f'ProjectionNumeric.R{r}.singles').replace(f'ProjectionRoot.R{r}.pairs',f'ProjectionNumeric.R{r}.pairs')
        bound = bound.replace(' := by\n  constructor', f' := by\n  letI : ProjectionLight.R{r}.Cert := ProjectionLight.R{r}.verified\n  constructor', 1)
        (dest/f'ProjectionAudited{r}.lean').write_text(bound)
        conditional = canonical.read_text().replace(f'import {stem}', f'public import {mod}\nimport {stem}')
        conditional = conditional.replace(f'Erdos132.Coverage.ProjectionComplete.R{r}',
                                          f'Erdos132.Coverage.ProjectionConditionalComplete{r}')
        conditional = conditional.replace('set_option maxHeartbeats 0',
                f'set_option maxHeartbeats 0\nvariable [hc : {lns}.Cert]\ninclude hc')
        (dest/f'ProjectionConditionalComplete{r}.lean').write_text(conditional)
    print(len(used),'concrete group premises, all paired with their certified global discharge')


if __name__=='__main__':main()

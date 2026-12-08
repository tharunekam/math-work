"""Generate independent, kernel-reducible Lean tables for the 263 successor routes."""
import argparse
import json
from pathlib import Path


def natural_list(numbers):
    return '[' + ', '.join(map(str, numbers)) + ']'


def header(imports, doc, namespace):
    return ['prelude', *('import ' + module for module in imports), '', '/-! '+doc+' -/',
            'namespace '+namespace, 'open Level18RouteCriterion', '', 'set_option maxRecDepth 16000', '']


def render(table, dest):
    data = json.loads(table.read_text())
    assert (data['base'], data['level'], len(data['rows'])) == (53, 18, 263)
    forms, vertices, counts = [], set(), [0, 0]
    for row in data['rows']:
        paths = row['paths']
        assert len(paths) in (1, 2) and all(p and p[0] == paths[0][0] for p in paths)
        counts[len(paths)-1] += 1
        vertices.add(row['r'])
        vertices.update(v for path in paths for v in path)
        second = 'none' if len(paths)==1 else '(some ' + natural_list(paths[1][1:]) + ')'
        forms.append('⟨' + ', '.join([str(row['d']), str(paths[0][0]), str(row['r']),
                                    natural_list(paths[0][1:]), second]) + '⟩')
    assert counts == [198, 65] and len(vertices) == 462
    blocks = []
    def write(module, lines):
        (dest/(module+'.lean')).write_text('\n'.join(lines)+'\n')
    for i in range(0, len(forms), 12):
        g = i//12
        module = f'Level18RouteBlock{g:02}'
        name = f'group{g}'
        lines = header(['Level18RouteCriterion'], 'Successor routes and finite terminal obstruction checks.', 'Level18RouteRows')
        lines += [f'def {name} : List Row := [', '  '+',\n  '.join(forms[i:i+12])+']','',
                  f'theorem valid_{name} : {name}.all valid = true := by decide +kernel',
                  '', 'end Level18RouteRows']
        write(module,lines)
        blocks.append((module,name))
    sections = []
    def combine(group,name):
        return ['def '+name+' : List Row := '+' ++ '.join(n for _,n in group), '',
                'theorem valid_'+name+' : '+name+'.all valid = true := by',
                '  simp only ['+name+', List.all_append, '+', '.join('valid_'+n for _,n in group)+', Bool.and_self]', '']
    for i in range(0,len(blocks),6):
        group=blocks[i:i+6]
        n=f'section{i//6}'
        mod=f'Level18RouteSection{i//6}'
        write(mod, header([m for m,_ in group], 'Concatenate verified successor routes.', 'Level18RouteRows')
              + combine(group,n) + ['end Level18RouteRows'])
        sections.append((mod,n))
    lines = header([m for m,_ in sections], 'All 263 original successor routes and their terminal obstructions.', 'Extended53Routes')
    lines += ['open Level18RouteRows',''] + combine(sections,'rows')
    lines += ['theorem certified : rows.all valid = true := valid_rows','',
              '/-- Every listed seed contradicts presence under the ordinary-prime supplier rules. -/',
              'theorem excludes {E P : Nat → Prop} (rules : Rules E P)',
              '    (ordinary : ∀ w ∈ rows, ∀ p ∈ localVertices w, E p)',
              '    (w : Row) (hw : w ∈ rows) : ¬ P w.seed :=',
              '  forbids_seed rules w (ordinary w hw) (List.all_eq_true.mp certified w hw)',
              '', 'end Extended53Routes']
    write('Extended53Routes',lines)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table',type=Path)
    parser.add_argument('directory',type=Path)
    args=parser.parse_args()
    args.directory.mkdir(parents=True,exist_ok=True)
    render(args.table,args.directory)

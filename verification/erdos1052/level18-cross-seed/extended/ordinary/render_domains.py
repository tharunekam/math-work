"""Render certificates that each route vertex is prime and distinct from 2 and 53."""
import json
from pathlib import Path
import re


def nat_list(values):
    return '[' + ', '.join(map(str, values)) + ']'


def row_proof(row):
    left = row['paths'][0][1:]
    right = row['paths'][1][1:] if len(row['paths']) == 2 else []
    seed = row['paths'][0][0]
    common = row['r']
    option = 'none' if len(row['paths']) == 1 else f'some {nat_list(right)}'
    value = f'⟨{row["d"]}, {seed}, {common}, {nat_list(left)}, {option}⟩'
    proof = 'noVertices'
    for prime in reversed([seed, common, *left, *right]):
        proof = f'(consVertex prime{prime} rfl {proof})'
    return [f'  apply consRow (w := {value})', f'  · exact {proof}']


def append_proofs(proofs):
    result = proofs[0]
    for proof in proofs[1:]:
        result = f'(appendRows {result} {proof})'
    return result


def render(table, stage, route_dir):
    rows = json.loads(table.read_text())['rows']
    assert len(rows) == 263
    sections = []
    final = [
        'prelude', 'import Extended53RouteSeedBridge',
        *(f'import Extended53OrdinaryPart{i}' for i in range(4)), '',
        '/-! The 263 canonical seed exclusions using certified primality at each local vertex. -/',
        'namespace Extended53RoutePrimeDomain',
        'open Extended53Routes Level18RouteRows Extended53OrdinaryRows Extended53RoutePrimeSupport Level18RouteCriterion',
        '', 'set_option maxRecDepth 16000', '',
    ]
    for section in range(4):
        section_source = (route_dir/f'Level18RouteSection{section}.lean').read_text()
        groups_source = re.search(r'def section\d+ : List Row := (.*)', section_source)[1]
        groups = [int(term.removeprefix('group')) for term in groups_source.split(' ++ ')]
        lines = [
            'prelude', f'import Level18RouteSection{section}', 'import Extended53PrimeFacts17',
            'import Extended53RoutePrimeSupport', '',
            '/-! Ordinary primality of every vertex in this level-18 route section. -/',
            'namespace Extended53OrdinaryRows',
            'open Level18RouteRows Level18RouteCriterion Extended53PrimeFacts Extended53RoutePrimeSupport',
            '', 'set_option maxRecDepth 16000', '',
        ]
        for group in groups:
            lines.append(f'theorem ordinary{group} : Covered group{group} := by')
            for row in rows[12*group:12*(group+1)]:
                lines.extend(row_proof(row))
            lines.extend(['  exact noRows', ''])
        lines.extend(['end Extended53OrdinaryRows',''])
        text = '\n'.join(lines)
        if section == 3:
            def compact(match):
                group, body = match[1], match[2]
                pairs = re.findall(r'^  apply consRow \(w := (.*?)\)\n  · exact (.*)$', body, re.M)
                proof = [f'theorem ordinary{group} : Covered group{group} :=']
                proof.extend(f'  consRow (w := {value}) {term} (' for value, term in pairs)
                proof.append('  noRows' + ')' * len(pairs))
                return '\n'.join(proof)
            text = re.sub(r'theorem ordinary(\d+) : Covered group\d+ := by\n(.*?)  exact noRows', compact, text, flags=re.S)
        (stage/f'Extended53OrdinaryPart{section}.lean').write_text(text)
        name = f'ordinarySection{section}'
        final.extend([
            f'private theorem {name} : Covered section{section} :=',
            '  ' + append_proofs([f'ordinary{i}' for i in groups]), '',
        ])
        sections.append(name)
    final.extend([
        'theorem ordinary : Covered rows :=','  '+append_proofs(sections),'',
        '/-- Every canonical row is excluded using only its seed-forcing and successor-divisibility laws. -/',
        'theorem exclusions {P : Nat → Prop} (rules : Rules Ordinary P) (e : Nat)',
        '    (force : ∀ (d q : Nat), Ordinary q → q ∣ 53 ^ (262144 * d) + 1 →',
        '      e % (2 * (262144 * d)) = 262144 * d → P q) {d q : Nat}',
        '    (entry : (d, q) ∈ ExtendedSeed53.seeds) : e % (2 * (262144 * d)) ≠ 262144 * d :=',
        '  Extended53RouteSeedBridge.excludes rules ordinary e force entry','',
        'end Extended53RoutePrimeDomain','',
    ])
    (stage/'Extended53RoutePrimeDomain.lean').write_text('\n'.join(final))


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table', type=Path)
    parser.add_argument('directory', type=Path)
    parser.add_argument('route_directory', type=Path)
    args = parser.parse_args()
    render(args.table,args.directory,args.route_directory)

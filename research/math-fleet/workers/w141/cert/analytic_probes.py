"""Check the analytic graph lemmas with the pinned modules and canonical ring theorem."""
import argparse
from hashlib import sha256
from pathlib import Path
import re


IMPORTS = [
    'Mathlib.Combinatorics.SimpleGraph.Copy',
    'Mathlib.Combinatorics.SimpleGraph.CycleGraph',
    'Mathlib.Combinatorics.SimpleGraph.Finite',
    'Mathlib.Combinatorics.SimpleGraph.DegreeSum',
    'Mathlib.Combinatorics.SimpleGraph.Triangle.Basic',
    'Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected',
    'Mathlib.Combinatorics.Enumerative.DoubleCounting',
    'Mathlib.Data.Finset.Card',
    'Mathlib.Data.Finset.Powerset',
    'Mathlib.Data.Finset.SDiff',
    'Mathlib.Data.Fintype.Basic',
    'Mathlib.Data.List.Chain',
    'Mathlib.Data.List.Nodup',
    'Mathlib.Data.List.Perm.Basic',
    'Mathlib.Tactic.Push',
    'Mathlib.Tactic.FinCases',
    'Mathlib.Tactic.Tauto',
]
PREFIX = 'OMA.R_Erdos64_erdos_64_R4'


def render(canonical, helpers, project):
    src = canonical.read_text()
    begin = src.index('theorem cycle_of_ring ')
    end = src.index('/-- If every copy of a cycle', begin)
    piece = src[begin:end].rstrip()
    assert piece.count('theorem ') == 2 and 'theorem square_of_four ' in piece
    imports = '\n'.join('import ' + name for name in IMPORTS)
    base = (imports + '\n\nnamespace ' + PREFIX + '\nopen SimpleGraph\n\n' +
            piece + '\n\nend ' + PREFIX + '\n')
    (project/'W141CanonicalRing.lean').write_text(base)
    print('Canonical reduction SHA-256:', sha256(canonical.read_bytes()).hexdigest())
    print('Canonical ring and square theorem text SHA-256:', sha256(piece.encode()).hexdigest())
    statement = canonical.with_name('Erdos64.erdos_64.R4.H1.R1.H1.R1.lean')
    ancestry = statement.read_text()
    ns = re.search(r'^namespace (\S+)$', ancestry, re.M)[1]
    h1 = re.search(r'^def H1 : Prop :=\n.*?(?=\n\n)', ancestry, re.M | re.S)[0]
    assert ns == PREFIX + '_H1_R1_H1_R1'
    (project/'W141CanonicalStatement.lean').write_text(
        'import W141CanonicalRing\n\nnamespace '+ns+'\nopen SimpleGraph\n\n'+h1+'\n\nend '+ns+'\n')
    # Preserve the full generic proof exactly as assembled for the stock checker.
    proof, = (helpers.parent/'quotient'/'proofs').glob('*.lean')
    prefix, tail = proof.read_text().split('\nnamespace W141\n\n\nprivate def cardRow0', 1)
    assert 'theorem completeOfQuotient ' in prefix and 'theorem OMA.solution ' in tail
    lines = prefix.splitlines()
    assert lines[:2] == ['import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1','import Mathlib']
    (project/'W141Generic.lean').write_text(
        'import W141CanonicalStatement\n'+'\n'.join(lines[2:])+'\n\n#print axioms W141.completeOfQuotient\n')
    print('Canonical target definition file SHA-256:',sha256(statement.read_bytes()).hexdigest())
    print('Quotient proof source SHA-256:',sha256(proof.read_bytes()).hexdigest())
    modules = [('CertificateConsequences','W141','quartic_component_order_lower_bound'),
               ('TriangleDetour','Erdos64C8.TrianglePath','no_short_fan'),
               ('LeafPaths','W141.LeafPaths','exterior_path_closes'),
               ('LeafCore','W141.LeafPaths','no_propagating_leaf_degrees'),
               ('TriangleForestSizes','Erdos64C8','triangle_forest_excluded'),
               ('SecondLayer','W141.LeafPaths','closed_ball_card'),
               ('LeafCounting','W141.LeafPaths','sparse_of_no_branching_core'),
               ('LeafSparse','W141.LeafPaths','secondLayer_incidence'),
               ('ExteriorBalance','W141.LeafPaths','exterior_balance'),
               ('TriangleFreeCase','W141.LeafPaths','triangle_free_vertex_forces_eight'),
               ('TriangleCount','Erdos64C8','threeDvdEdgeCountOfUniqueCommonNeighbor'),
               ('TriangleIntersection','Erdos64C8','uncovered_edge_unique'),
               ('TriangleIncidences','Erdos64C8','private_triangle_count'),
               ('TriangleDegrees','Erdos64C8','sum_triangle_degrees_add_private'),
               ('TriangleParameters','Erdos64C8','triangle_graph_counts'),
               ('TriangleGirth','Erdos64C8','no_square_in_intersection_graph'),
               ('TriangleCovered','Erdos64C8','bounded_quartic_triangle_counts'),
               ('TriangleStrip','Erdos64C8.TriangleStrip','no_short_closure'),
               ('TriangleNine','W141','quotient_from_triangle'),
               ('TriangleHybrid','W141.Hybrid','finiteCase')]
    names = {name for name, _, _ in modules}
    for name, namespace, thm in modules:
        path = helpers/(name + '.lean')
        contents = path.read_text()
        lines = contents.splitlines(keepends=True)
        while lines and (lines[0].startswith('import ') or not lines[0].strip()):
            lines.pop(0)
        required = [line for line in contents.splitlines()
                    if line.startswith('import ') and line.removeprefix('import ') in names]
        if 'import QuotientCheck' in contents.splitlines():
            required.append('import W141Generic')
        imports = '\n'.join(['import W141CanonicalRing', *required])
        (project/(name+'.lean')).write_text(imports+'\n\n' + ''.join(lines) +
                                            '\n#print axioms '+namespace+'.'+thm+'\n')
        print(name, sha256(path.read_bytes()).hexdigest())
    (project/'w141-modules.txt').write_text(' '.join(IMPORTS) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ['canonical','helpers','project']:
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    render(args.canonical,args.helpers,args.project)

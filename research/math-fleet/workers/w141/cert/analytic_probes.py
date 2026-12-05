"""Check the two analytic modules with a small pinned cache and the canonical ring theorem."""
import argparse
from hashlib import sha256
from pathlib import Path


IMPORTS = [
    'Mathlib.Combinatorics.SimpleGraph.Copy',
    'Mathlib.Combinatorics.SimpleGraph.CycleGraph',
    'Mathlib.Combinatorics.SimpleGraph.Finite',
    'Mathlib.Data.Finset.Card',
    'Mathlib.Data.List.Chain',
    'Mathlib.Data.List.Nodup',
]
PREFIX = 'OMA.R_Erdos64_erdos_64_R4'
MODULE = 'OMAReductions.R_Erdos64_erdos_64_R4'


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
    for name, namespace, thm in [('TriangleDetour','Erdos64C8.TrianglePath','no_short_fan'),
                                 ('LeafPaths','W141.LeafPaths','exterior_path_closes'),
                                 ('LeafCore','W141.LeafPaths','no_propagating_leaf_degrees'),
                                 ('TriangleForestSizes','Erdos64C8','triangle_forest_excluded')]:
        path = helpers/(name + '.lean')
        contents = path.read_text()
        lines = contents.splitlines(keepends=True)
        while lines and (lines[0].startswith('import ') or not lines[0].strip()):
            lines.pop(0)
        if name not in ('TriangleForestSizes','LeafCore'):
            assert 'import ' + MODULE in contents.splitlines()
        dependencies = 'LeafPaths' if name == 'LeafCore' else 'W141CanonicalRing'
        (project/(name+'.lean')).write_text('import '+dependencies+'\n\n' + ''.join(lines) +
                                            '\n#print axioms '+namespace+'.'+thm+'\n')
        print(name, sha256(path.read_bytes()).hexdigest())
    (project/'w141-modules.txt').write_text(' '.join(IMPORTS) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ['canonical','helpers','project']:
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    render(args.canonical,args.helpers,args.project)

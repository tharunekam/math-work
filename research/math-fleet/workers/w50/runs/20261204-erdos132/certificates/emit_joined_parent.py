"""Emit an exact kernel replay of the compatibility join for one six-site root.

The independently checked table supplies candidate profiles and coloured edges.
Lean enumerates the join itself, checks the order against the displayed triples,
and then checks each input word on every edge of that triple's ambient graph.
"""
import argparse
import lzma
from collections import defaultdict
from pathlib import Path


def read_lines(path):
    return lzma.open(path, 'rt') if path.suffix == '.xz' else path.open()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table', type=Path)
    parser.add_argument('witnesses', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--root', required=True, type=int)
    parser.add_argument('--profile', type=int)
    args = parser.parse_args()
    singles = []
    adjacent = defaultdict(list)
    with read_lines(args.table) as lines:
        for line in lines:
            tag, root, *values = line.split()
            if int(root) != args.root:
                continue
            if tag == 'S':
                singles.append(int(values[0]))
            elif tag == 'P':
                x, y, colour = map(int, values)
                adjacent[x].append((y, colour))
            else:
                raise ValueError('invalid compatibility table tag')
    if args.profile is not None:
        if args.profile not in singles:
            raise ValueError('unlisted starting profile')
        singles = [args.profile]
    singles.sort()
    words = {}
    with read_lines(args.witnesses) as lines:
        for line in lines:
            root, x, y, z, xy, xz, yz, word = map(int, line.split())
            if root == args.root and x in singles:
                t = (x, y, z, xy, xz, yz)
                if t in words:
                    raise ValueError('duplicate triangle')
                words[t] = word
    folder = Path(__file__).resolve().parent
    encoded = (folder / 'models.tsv').read_text().splitlines()[args.root].split()
    lines = render_parent(args.root, encoded, singles, adjacent, words, args.profile)
    args.output.write_text('\n'.join(lines) + '\n')


def render_parent(root_id, encoded, singles, adjacent, words, profile=None):
    for row in adjacent.values():
        row.sort()
    triangles = [
        (x, y, z, xy, xz, yz)
        for x in singles for y, xy in adjacent[x] for z, xz in adjacent[x]
        for other, yz in adjacent[y] if other == z
    ]
    if len(triangles) != len(words) or set(triangles) != set(words):
        raise ValueError('triangle witness list differs from the join')
    if (int(encoded[0]), int(encoded[2])) != (root_id, 6):
        raise ValueError('invalid parent')
    code = sum(int(c) << (2 * i) for i, c in enumerate(encoded[3]))
    namespace = f'Erdos132.Coverage.JoinReplay.R{root_id}'
    if profile is not None:
        namespace += f'X{profile}'
    output = [
        'module', 'public import TriangleOutcomes', 'public import ReducedExcluded',
        'public section', f'namespace {namespace}',
        'open Erdos132.Coverage Erdos132.Coverage.Catalogue',
        'open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ReducedExcluded',
        'open Erdos132.Coverage.TriangleOutcomes',
        'set_option maxRecDepth 16384', 'set_option maxHeartbeats 0',
        f'abbrev Parent := {code}',
        f'theorem parent_code : codes ({root_id} : Id) = Parent := by decide',
        '@[expose] def profiles : List Profile := [' + ', '.join(map(str, singles)) + ']',
        '@[expose] def adjacency (p : Profile) : List Edge := match p.val with',
    ]
    for x, row in sorted(adjacent.items()):
        if row:
            entries = ', '.join(f'⟨{y}, {c}⟩' for y, c in row)
            output.append(f'  | {x} => [{entries}]')
    output.append('  | _ => []')
    for i, t in enumerate(triangles):
        row = ', '.join(map(str, t))
        output.extend([
            f'@[expose] def t{i} : Triple := ⟨{row}⟩',
            f'theorem word{i} : check Parent excluded t{i} {words[t]} = true := by decide',
        ])
    output.extend([
        '@[expose] def listed : List Triple := [' + ', '.join(f't{i}' for i in range(len(triangles))) + ']',
        '@[expose] def words : List Nat := [' + ', '.join(str(words[t]) for t in triangles) + ']',
        'theorem full_join : triangles profiles adjacency = listed := by rfl',
        'theorem checked : verifyList (check Parent excluded) (triangles profiles adjacency) words = true := by',
        '  rw [full_join]',
    ])
    proof = 'rfl'
    for i in reversed(range(len(triangles))):
        proof = f'Bool.and_eq_true_iff.mpr ⟨word{i}, {proof}⟩'
    output.extend([f'  exact {proof}', f'end {namespace}', f'#print axioms {namespace}.checked'])
    return output


if __name__ == '__main__':
    main()

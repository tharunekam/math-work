"""Emit each palette-normalized ordered representative of the 256 obstructions."""
import argparse
import lzma
from collections import Counter
from pathlib import Path

from reduced_geometry import SmallPatterns


def representatives(folder):
    oracle = SmallPatterns(folder)
    for n, patterns in sorted(oracle.patterns.items()):
        for key, (model, permutation, original) in sorted(patterns.items()):
            palette = dict(zip(original, key, strict=True))
            free = iter(sorted(set(range(4)) - set(palette.values())))
            for c in range(4):
                if c not in palette:
                    palette[c] = next(free)
            inverse = [permutation.index(i) for i in range(n)]
            word = model
            word += sum(site << (16+4*i) for i,site in enumerate(inverse))
            word += sum(palette[c] << (52+2*c) for c in range(4))
            if len(set(inverse)) != n or len(set(palette.values())) != 4:
                raise ValueError('noninjective representative')
            graph = oracle.models[model][3]
            for edge,(i,j) in enumerate(oracle.pairs[n]):
                if key[edge] != palette[graph[permutation[i]][permutation[j]]]:
                    raise ValueError('model edge disagrees with palette-normalized representative')
            code = sum(c << (2*i) for i,c in enumerate(key))
            yield n,code,word


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    counts = Counter()
    folder = Path(__file__).resolve().parent
    with lzma.open(args.output, 'wt', preset=4) as out:
        for row in representatives(folder):
            print(*row, file=out)
            counts[row[0]] += 1
    print(dict(counts), sum(counts.values()))


if __name__ == '__main__':
    main()

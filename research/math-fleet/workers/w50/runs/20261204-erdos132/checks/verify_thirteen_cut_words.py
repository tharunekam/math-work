"""Recheck every packed edge word through vertex covers of each distance class."""
import argparse
import csv
from collections import Counter
from itertools import combinations
from pathlib import Path

EDGES = [(1 << i, 1 << j) for i, j in combinations(range(13), 2)]
TRIPLES = [sum(1 << i for i in triple) for triple in combinations(range(13), 3)]


def short_covers(edges, selected=0):
    edge = next((e for e in edges if not selected & (e[0] | e[1])), None)
    if edge is None:
        return {selected}
    if selected.bit_count() == 3:
        return set()
    return short_covers(edges, selected | edge[0]) | short_covers(edges, selected | edge[1])


def verify(source):
    counts, histograms, words = Counter(), Counter(), set()
    n = total = 0
    with source.open() as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            word = int(row["word_base8_le"])
            if word in words:
                raise ValueError("repeated indexed edge word")
            words.add(word)
            colours = [[] for _ in range(7)]
            for edge in EDGES:
                word, tag = divmod(word, 8)
                colours[tag].append(edge)
            if word or not all(colours):
                raise ValueError("word has wrong palette or is too long")
            matching = colours[int(row["omitted_matching_colour"])]
            if len(matching) != 4 or len(set(x for edge in matching for x in edge)) != 8:
                raise ValueError("distinguished colour is not a four-edge matching")
            counts_by_mask = {}
            for tag, edges in enumerate(colours):
                covers = short_covers(edges)
                for triple in TRIPLES:
                    if any(triple & cover == cover for cover in covers):
                        counts_by_mask.setdefault(triple, set()).add(tag)
            witness = int(row["deleted_vertex_mask"])
            if int(row["missing_core_colour"]) not in counts_by_mask[witness]:
                raise ValueError("claimed missing colour survives")
            if len(counts_by_mask) != int(row["ten_cores"]):
                raise ValueError("the recorded number of ten-point cores is incorrect")
            n += 1
            total += len(counts_by_mask)
            counts[len(counts_by_mask)] += 1
            histograms[tuple(sorted(map(len,colours)))] += 1
    minimum = min(sum(c<=13 for c in profile) for profile in histograms)
    if (n,total,len(histograms),minimum) != (1129,35591,72,3):
        raise ValueError("global census mismatch")
    print(f"{n} indexed words, {total} ten-point cores, {len(histograms)} frequency profiles")
    print(f"{counts[1]} indexed words have exactly one qualifying cut; maximum {max(counts)}")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table",type=Path)
    verify(parser.parse_args().table)

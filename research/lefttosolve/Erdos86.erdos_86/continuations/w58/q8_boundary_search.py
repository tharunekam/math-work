"""Exact optimum within a Boolean boundary for each graph in a Q8 input list."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

from q7_axis_closure import maximum_independent
from q7_template_closure import FAMILIES, prepare, template_masks


def slot(x, i):
    return 128*i + (x & ((1 << i)-1)) + ((x >> (i+1)) << i)


def square_masks():
    return [sum(1 << e for e in (slot(x,i), slot(x,j), slot(x^(1<<i),j),
                                 slot(x^(1<<j),i)))
            for i,j in combinations(range(8),2) for x in range(256)
            if not x & ((1<<i)|(1<<j))]


def verify(g, weight, faces):
    assert g >= 0 and g.bit_length() <= 1024 and g.bit_count() == weight
    assert len(faces) == 1792 and all((g & face) != face for face in faces)


def seed_mask(path):
    data = json.loads(path.read_text())
    graph = 0
    for x,y in data["edges"]:
        delta = x ^ y
        assert 0 <= x < y < 256 and delta.bit_count() == 1
        graph |= 1 << slot(x,delta.bit_length()-1)
    verify(graph,682,square_masks())
    return graph


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("seeds", type=Path)
    p.add_argument("family", choices=["axis",*FAMILIES])
    p.add_argument("output", type=Path)
    a = p.parse_args()
    seeds = [int(line,16) for line in a.seeds.read_text().splitlines()]
    assert seeds and len(seeds)==len(set(seeds))
    faces = square_masks()
    for g in seeds:
        verify(g,682,faces)
    parameters = (1,2) if a.family=="axis" else FAMILIES[a.family]
    multiplicities = Counter()
    results = set()
    num_templates = 0
    for mask in template_masks(*parameters,8):
        num_templates += 1
        t = prepare(mask,faces)
        for g in seeds:
            frozen = g & ~mask
            adj = [[v for v,pair in row if g & pair == pair] for row in t.constraints]
            alpha, optima = maximum_independent(adj,t.left,t.right)
            best = frozen.bit_count()+alpha
            assert best >= 682
            if best > 682:
                h = frozen | next(optima)
                verify(h,best,faces)
                while h.bit_count()>683:
                    h &= h-1
                verify(h,683,faces)
                a.output.write_text(f"{h:0256x}\n")
                print("FOUND verified 683-edge graph", f"{h:0256x}", flush=True)
                return
            count = 0
            reproduces_input = False
            for sites in optima:
                h = frozen | sites
                count += 1
                reproduces_input |= h==g
                if h!=g:
                    verify(h,682,faces)
                    results.add(h)
            assert reproduces_input
            multiplicities[count] += 1
    a.output.write_text("".join(f"{h:0256x}\n" for h in sorted(results)))
    print("family",a.family,"seeds",len(seeds),"templates per seed",num_templates)
    print("optimum multiplicities",sorted(multiplicities.items()))
    print("distinct changed labelled outputs",len(results),
          "outside input",len(results.difference(seeds)),"maximum",682)


if __name__=="__main__":
    main()

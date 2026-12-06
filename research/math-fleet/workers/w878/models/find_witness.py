"""Find a model isomorphism for a completed relation and return an independently checked witness."""
from collections import Counter
import json
from pathlib import Path
import sys

from model_witness import ORDER, check_witness, graph, load_registered, model_rows


def extend(source, target, first, second):
    """Individualize and refine until all vertices are paired or an invariant fails."""
    while True:
        keys_a = [(first[v], *sorted(first[w] for w in source[v])) for v in range(len(source))]
        keys_b = [(second[v], *sorted(second[w] for w in target[v])) for v in range(len(target))]
        if Counter(keys_a) != Counter(keys_b):
            return None
        palette = {a: i for i, a in enumerate(sorted(set(keys_a)))}
        next_a, next_b = [palette[x] for x in keys_a], [palette[x] for x in keys_b]
        old_count = len(set(first))
        first, second = next_a, next_b
        if len(palette) == old_count:
            break
    if len(palette) == len(first):
        inverse = {color: v for v, color in enumerate(second)}
        return [inverse[color] for color in first]
    count = Counter(first)
    selected = min((color for color, size in count.items() if size > 1), key=lambda c: (count[c],c))
    source_vertex = first.index(selected)
    refined = first.copy()
    refined[source_vertex] = len(palette)
    for v, color in enumerate(second):
        if color != selected:
            continue
        trial = second.copy()
        trial[v] = len(palette)
        witness = extend(source, target, refined, trial)
        if witness is not None:
            return witness
    return None


def find_witness(R, models):
    """Return a valid registered witness for R, or None if it matches no model."""
    if not (isinstance(R,list) and len(R)==ORDER and
            all(isinstance(row,list) and len(row)==ORDER and all(type(a) is bool for a in row) for row in R)):
        raise ValueError("Expected a 35 by 35 Boolean matrix")
    target = graph([{y for y, yes in enumerate(row) if yes} for row in R])
    if any(len(ns)!=3 for ns in target):
        return None
    for model in models:
        source = graph(model_rows(model))
        first = [0]*ORDER + [1]*ORDER
        first[0], first[ORDER] = 2, 3
        for flip in (False, True):
            for x in range(ORDER):
                for y in sorted(target[x]):
                    second = [int(flip)]*ORDER + [int(not flip)]*ORDER
                    a,b = (y,x) if flip else (x,y)
                    second[a], second[b] = 2, 3
                    m = extend(source, target, first, second)
                    if m is None:
                        continue
                    rows, cols = m[ORDER:] if flip else m[:ORDER], m[:ORDER] if flip else m[ORDER:]
                    witness = {"t":model["t"],"flip":flip,"p":rows,"l":[c-ORDER for c in cols]}
                    if not check_witness(R, witness, models):
                        raise AssertionError("A refined mapping failed the registered witness check")
                    return witness
    return None


if __name__ == '__main__':
    models = load_registered(sys.argv[1])
    witness = find_witness(json.loads(Path(sys.argv[2]).read_text()), models)
    print(json.dumps(witness))
    raise SystemExit(0 if witness is not None else 1)

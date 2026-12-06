"""Generate elementary Lean certificates for the twelve low-cost boundary profiles."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path


def faces(quartet):
    return list(combinations(quartet, 3))


def prune(tree):
    if "conflict" in tree:
        conflict = tuple(tree["conflict"])
        body, needs = ("leaf", conflict), set(faces(conflict))
    else:
        branch = tuple(tree["branch"])
        (left, ln), (right, rn) = map(prune, tree["cases"])
        if branch not in ln:
            body, needs = left, ln
        elif branch not in rn:
            body, needs = right, rn
        else:
            body, needs = ("split", branch, left, right), (ln | rn) - {branch}
    for triple, value, quartet in reversed(tree["steps"]):
        triple, quartet = tuple(triple), tuple(quartet)
        if triple in needs:
            body = ("force", triple, value, quartet, body)
            needs = (needs - {triple}) | (set(faces(quartet)) - {triple})
    return body, needs


def numbers(t):
    return " ".join(map(str, t))


def hyp(t):
    return "h" + "".join(map(str, t))


def htype(t, val):
    return f"(e {numbers(t)} : ℕ) = {val}"


def reject(quartet, env):
    terms = faces(quartet)
    count = sum(env[t] for t in terms)
    if count not in {1, 4}:
        raise ValueError(f"Legal quartet {quartet} cannot close a branch")
    bad = "Or.inl rfl" if count == 1 else "Or.inr rfl"
    return f"reject law {numbers(quartet)} {' '.join(hyp(t) for t in terms)} ({bad})"


def emit(tree, env, indent, out, counts):
    kind, *args = tree
    counts[kind] += 1
    pre = " " * indent
    if kind == "leaf":
        out.append(pre + "exact " + reject(args[0], env))
    elif kind == "force":
        t, val, q, child = args
        if t in env:
            raise ValueError(f"Repeated edge assignment {t}")
        proof = reject(q, env | {t: 1 - val})
        out.append(pre + f"have {hyp(t)} : {htype(t, val)} := " +
                   f"{'zero_of_not_one' if val == 0 else 'one_of_not_zero'} " +
                   f"(fun {hyp(t)} => {proof})")
        emit(child, env | {t: val}, indent, out, counts)
    elif kind == "split":
        t, left, right = args
        if t in env:
            raise ValueError(f"Unnecessary branch {t}")
        out.append(pre + f"apply split_face (e {numbers(t)})")
        for val, child in enumerate((left, right)):
            out.append(pre + "· intro " + hyp(t))
            emit(child, env | {t: val}, indent + 2, out, counts)
    else:
        raise ValueError(kind)


PROFILES = (
    (420, 658, 914, 121), (492, 658, 438, 121), (492, 658, 822, 121), (492, 658, 914, 57),
    (492, 658, 914, 121), (492, 658, 914, 127), (492, 658, 950, 57), (492, 658, 950, 121),
    (492, 694, 914, 57), (492, 694, 914, 121), (840, 658, 914, 121), (932, 658, 914, 121),
)
HEAVY_PAIRS = tuple(combinations(range(4, 9), 2))
QUARTETS = tuple(q for q in combinations(range(9), 4) if q[1] < 4)
FACES = {q: faces(q) for q in QUARTETS}
VARIABLES = tuple(sorted({t for group in FACES.values() for t in group}))


def row_values(profile):
    return {(a, *pair): (mask >> j) & 1 for a, mask in enumerate(profile)
            for j, pair in enumerate(HEAVY_PAIRS)}


def get_proof(assignment):
    """Propagate forced bits to a fixed point, then split on the highest-scoring face."""
    env = dict(assignment)
    steps = []
    while True:
        changed = False
        for quartet, terms in FACES.items():
            holes = [t for t in terms if t not in env]
            count = sum(env.get(t, 0) for t in terms)
            if not holes and count in (1, 4):
                return dict(steps=steps, conflict=quartet)
            if len(holes) == 1 and count != 2:
                unknown = holes[0]
                env[unknown] = int(count == 1)
                steps.append((unknown, env[unknown], quartet))
                changed = True
        if not changed:
            break
    holes = [t for t in VARIABLES if t not in env]
    if not holes:
        raise ValueError(f'Found a legal completion: {env}')
    scores = dict.fromkeys(holes, 0)
    for terms in FACES.values():
        unknown = [t for t in terms if t not in env]
        for t in unknown:
            scores[t] += 2 ** (4 - len(unknown))
    branch = max(holes, key=scores.get)
    children = [get_proof(env | {branch: v}) for v in (0, 1)]
    return dict(steps=steps, branch=branch, cases=children)


HEADER = '''import W390BoundaryRows

/-! Each disallowed boundary profile yields a contradiction using only quartets
with at least two light vertices. The finite branches below invoke the four-face
law directly on the specified vertices. -/

namespace W390WeightedBoundary

open W390AnchoredWitness

private theorem reject {e : Signal} (law : W390LinkVC.CleanLaw e) (a b c d : Vertex)
    {w x y z : ℕ} (hw : (e a b c : ℕ) = w) (hx : (e a b d : ℕ) = x)
    (hy : (e a c d : ℕ) = y) (hz : (e b c d : ℕ) = z)
    (bad : w+x+y+z = 1 ∨ w+x+y+z = 4) : False := by
  have legal := law a b c d
  rw [hw, hx, hy, hz] at legal
  exact bad.elim legal.1 legal.2

private theorem zero_of_not_one {b : Fin 2} (h : (b : ℕ) = 1 → False) : (b : ℕ) = 0 := by
  fin_cases b
  · rfl
  · exact (h rfl).elim

private theorem one_of_not_zero {b : Fin 2} (h : (b : ℕ) = 0 → False) : (b : ℕ) = 1 := by
  fin_cases b
  · exact (h rfl).elim
  · rfl

private theorem split_face (b : Fin 2) (z : (b : ℕ) = 0 → False)
    (o : (b : ℕ) = 1 → False) : False := o (one_of_not_zero z)

private theorem extract_bit (e : Signal) (a : Fin 4) (j : Fin 10) {m : Fin 1024}
    (hm : rowMask e a = m) :
    (e (light a) (pairAt j).1 (pairAt j).2 : ℕ) = bit m.val j.val := by
  simpa only [hm] using (row_bit e a j).symm

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
'''


def generate(destination):
    rows = [HEADER]
    totals = Counter()
    for index, profile in enumerate(PROFILES):
        values = row_values(profile)
        core, used = prune(get_proof(values))
        if not used <= values.keys():
            raise ValueError(f'Certificate {index} used an unidentified initial bit')
        rows.append(f'theorem excluded_{index} (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))')
        rows.append('    (_fixed : HeavyFixed H)')
        used_rows = {t[0] for t in used}
        for a, m in enumerate(profile):
            name = f'r{a}' if a in used_rows else f'_r{a}'
            rows.append(f'    ({name} : rowMask (W390FaceLaw.bit H) {a} = {m})')
        rows[-1] += ' : False := by'
        rows.append('  let e : Signal := W390FaceLaw.bit H')
        for t in sorted(used):
            a, b, c = t
            j = HEAVY_PAIRS.index((b, c))
            rows.append(f'  have {hyp(t)} : {htype(t, values[t])} := extract_bit e {a} {j} r{a}')
        counts = Counter()
        emit(core, {t: values[t] for t in used}, 2, rows, counts)
        rows.append('')
        totals.update(counts)
        print(index, profile, len(used), dict(counts))
    rows.append('end W390WeightedBoundary\n')
    destination.write_bytes('\n'.join(rows).encode('utf-8'))
    print('TOTAL', dict(totals), 'bytes', destination.stat().st_size)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    generate(parser.parse_args().output)
